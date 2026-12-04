"""Independently evaluate every interval of the exact primal and lifted obstructions."""
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

OUT=Path("results/upper")


def capacity(m,parts):
    masses=[0]*m;den=0
    for w,p in parts:
        assert type(w)==int and w>0 and len(p)==m and all(type(x)==int and x>=0 for x in p)
        d=sum(p);assert d>0
        den+=w*d*d
        for i,x in enumerate(p):
            for j in range(m-i):masses[i+j]+=w*x*p[j]
    S=[0]
    for v in masses:S.append(S[-1]+v)
    return min((F(m*(S[b]-S[max(0,a-1)]),2*(b-a)*den),a,b) for b in range(1,m+1) for a in range(b))


def main():
    best={}
    seeds={}
    for filename in ("primal.jsonl","intermediate_primal.jsonl","finer_primal.jsonl"):
        path=OUT/filename
        if not path.exists():continue
        for line in path.read_text().splitlines():
            d=json.loads(line);m=d["M"];seeds.setdefault(m,set()).add(d["seed"])
            if m not in best or F(d["value"])>F(best[m]["value"]):best[m]=d
    for m,d in best.items():
        val,a,b=capacity(m,[(1,d["p"])]);assert str(val)==d["value"]
        d["worst_interval"]=[a,b];d["tested_starts"]=len(seeds[m])
    requested={8:"49/100",12:"19/40",16:"117/250",20:"229/500",28:"9/20",32:"89/200",40:"11/25"}
    cb={m:{"requested":v,"contradicted":F(best[m]["value"])>=F(v)} for m,v in requested.items()}
    mix=[]
    for p in sorted(OUT.glob("mixture_[0-9]*_*.json")):
        d=json.loads(p.read_text());m,D=d["M"],d["D"];c=F(d["threshold"]);L,U=d["L"],d["U"]
        assert len(L)==len(U)==m+1 and L[0]==U[0]==0 and L[-1]==U[-1]==D
        assert all(0<=L[i]<=U[i]<=D for i in range(m+1))
        assert all(L[i]<=L[i+1] and U[i]<=U[i+1] for i in range(m))
        for i in range(1,m):
            if d.get("inner"):
                assert m*L[i]**2>=2*c*i*D**2
                assert m*U[i]**2<=(m-2*c*(m-2*i))*D**2 if 2*i<m else U[i]==D
                continue
            assert m*L[i]**2<=2*c*i*D**2
            # The archived lower bound applies to the precise grid box used by the SDP.
            assert (m*U[i]**2>=(m-2*c*(m-2*i))*D**2 if 2*i<m else U[i]==D)
        assert sum(w for w,v in d["mixture"])==d["weight_den"]
        for w,vec in d["mixture"]:
            assert sum(vec)==D
            q=0
            for j,x in enumerate(vec,1):q+=x;assert L[j]<=q<=U[j]
        value,a,b=capacity(m,d["mixture"]);assert value==F(d["certified_relaxation_lower"])
        mix.append(dict(file=p.name,M=m,threshold=str(c),value=str(value),interval=[a,b],sha256=sha256(p.read_bytes()).hexdigest()))
    (OUT/"phase1_audit.json").write_text(json.dumps(dict(primal=best,cb1=cb,lifted=mix),indent=1)+"\n")
    print(cb,len(mix))


if __name__=="__main__":main()
