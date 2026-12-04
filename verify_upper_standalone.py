#!/usr/bin/env python3
"""Replay exact upper bounds on the finite-bin relaxation. All arithmetic is rational."""
import argparse
from fractions import Fraction as F
import gzip
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("verification requires Python assertions enabled")


def insist(value, message):
    if not value:
        raise ValueError(message)


def integer(x):
    insist(type(x) is int, "expected an integer")
    return x


def rat(x):
    insist(type(x) in (int,str), "expected an exact rational number")
    return F(x)


def pairs_object(items):
    ans={}
    for k,v in items:
        insist(k not in ans,"duplicate JSON key")
        ans[k]=v
    return ans


def parse(raw):
    return json.loads(raw,object_pairs_hook=pairs_object)


def box(L,U,M,D):
    insist(len(L)==len(U)==M+1 and D>0,"invalid box shape")
    assert L[0]==U[0]==0 and L[M]==U[M]==D, "invalid cumulative endpoints"
    assert all(L[i]<=L[i+1] and U[i]<=U[i+1] for i in range(M)), "nonmonotone box corner"
    insist(all(l<=u for l,u in zip(L,U)),"empty box")


def root_box(L,U,M,D,c):
    box(L,U,M,D)
    for s in range(1,M):
        insist(M*L[s]**2<=2*c*s*D**2,"invalid global lower bound")
        if 2*s<M:
            insist(M*U[s]**2>=(M-2*c*(M-2*s))*D**2,"invalid global upper bound")
        else:
            insist(U[s]==D,"unjustified global upper bound")


def interval(a,b,M):
    integer(a);integer(b)
    insist(0<=a<b<=M,"invalid target interval")


def S(Fs,s):
    return sum((Fs[k+1]-Fs[k])*Fs[s-k] for k in range(s))


def pivoted_psd(P):
    n=len(P)
    insist(all(len(r)==n for r in P),"matrix shape")
    insist(all(P[i][j]==P[j][i] for i in range(n) for j in range(i)),"asymmetric P")
    A=[list(map(F,r)) for r in P]
    for k in range(n):
        r=max(range(k,n),key=lambda i:A[i][i])
        pivot=A[r][r]
        insist(pivot>=0,"negative LDL pivot")
        if not pivot:
            insist(all(A[i][j]==0 for i in range(k,n) for j in range(k,n)),"nonzero zero-pivot remainder")
            return
        if r!=k:
            A[k],A[r]=A[r],A[k]
            for row in A:row[k],row[r]=row[r],row[k]
        for i in range(k+1,n):
            if not A[i][k]:continue
            coeff=A[i][k]/pivot
            for j in range(i,n):
                A[i][j]-=coeff*A[j][k]
                A[j][i]=A[i][j]


def factor(spec,L,U):
    # A nonnegative affine bracket in cumulative variables on the monotone box.
    kind,s,t=spec
    M=len(L)-1;interval(s,t,M)
    if kind=="lo":
        return {t:F(1),s:F(-1)},-max(F(0),L[t]-U[s])
    insist(kind=="hi","unknown interval factor")
    return {s:F(1),t:F(-1)},U[t]-L[s]


def homogeneous(spec,L,U):
    coeff,bias=factor(spec,L,U)
    return [bias+sum(w for s,w in coeff.items() if i<s) for i in range(len(L)-1)]


def sdp(proof,L,U,M,c):
    P=[[c for _ in range(M)] for _ in range(M)]
    lam=F(0)
    for a,b,v in proof["lambda"]:
        interval(a,b,M);w=rat(v);insist(w>=0,"negative interval price");lam+=w
        w*=F(M,2*(b-a))
        for i in range(M):
            for j in range(max(0,a-1-i),min(M,b-i)):P[i][j]-=w
    insist(lam==1,"interval price normalization")
    for name,bounds,sign in (("mu",L,1),("nu",U,-1)):
        for s,v in proof.get(name,[]):
            insist(0<integer(s)<M,"marginal index");w=rat(v);insist(w>=0,"negative marginal price")
            for i in range(M):
                for j in range(M):
                    P[i][j]-=sign*w*(F(int(i<s)+int(j<s),2)-bounds[s])
    for left,right,v in proof.get("products",[]):
        w=rat(v);insist(w>=0,"negative product price")
        u=homogeneous(left,L,U);v=homogeneous(right,L,U)
        for i in range(M):
            for j in range(M):P[i][j]-=w*(u[i]*v[j]+v[i]*u[j])/2
    N=proof["N"]
    if isinstance(N,dict):
        seen=set()
        for i,j,v in N["upper"]:
            insist(0<=integer(i)<=integer(j)<M and (i,j) not in seen,"invalid sparse N")
            seen.add((i,j));w=rat(v);insist(w>=0,"negative N");P[i][j]-=w
            if i!=j:P[j][i]-=w
    else:
        insist(len(N)==M and all(len(r)==M for r in N),"N shape")
        for i in range(M):
            for j in range(M):
                w=rat(N[i][j]);insist(w>=0 and w==rat(N[j][i]),"invalid N");P[i][j]-=w
    if "P" in proof:
        insist([[rat(v) for v in r] for r in proof["P"]]==P,"matrix identity residual")
    pivoted_psd(P)


def add(d,k,w):
    d[k]=d.get(k,0)+w


def quad(a,b,M):
    interval(a,b,M);poly={}
    for s,sign in ((b,1),(max(0,a-1),-1)):
        for k in range(1,s+1):add(poly,tuple(sorted((k,s+1-k))),sign)
        for k in range(1,s):add(poly,tuple(sorted((k,s-k))),-sign)
    return {k:v for k,v in poly.items() if v}


def interval_terms(weights,M,c):
    q={};rhs=F(0)
    for a,b,v in weights:
        w=integer(v);insist(w>=0,"negative Farkas price")
        for p,t in quad(a,b,M).items():add(q,p,w*t)
        rhs+=w*2*(b-a)*c/M
    return q,rhs


def taylor(q,L,U):
    G=[(a+b)/2 for a,b in zip(L,U)];r=[(b-a)/2 for a,b in zip(L,U)]
    v={};bias=F(0)
    for (i,j),w in q.items():
        add(v,i,w*G[j]);add(v,j,w*G[i])
        bias+=-w*G[i]*G[j]+(max(w,0) if i==j else abs(w))*r[i]*r[j]
    return v,bias


def lp_leaf(kind,proof,L,U,M,c):
    v={};bias=F(0);q={}
    weights=proof["intervals"];_,rhs=interval_terms(weights,M,c)
    if kind=="B":
        groups=[weights] if proof.get("aggregate",False) else [[entry] for entry in weights]
        for group in groups:
            poly,_=interval_terms(group,M,c);vv,bb=taylor(poly,L,U);bias+=bb
            for i,w in vv.items():add(v,i,w)
    else:q,_=interval_terms(weights,M,c)
    for spec,w in proof.get("linear",[]):
        w=integer(w);insist(w>=0,"negative linear price")
        vv,bb=factor(spec,L,U);bias+=w*bb
        for i,z in vv.items():add(v,i,w*z)
    if kind=="B2":
        for left,right,w in proof.get("products",[]):
            w=integer(w);insist(w>=0,"negative McCormick price")
            a,f=factor(left,L,U);b,g=factor(right,L,U)
            bias+=w*f*g
            for i,t in a.items():
                add(v,i,w*t*g)
                for j,z in b.items():add(q,tuple(sorted((i,j))),w*t*z)
            for j,z in b.items():add(v,j,w*z*f)
        for (i,j),w in q.items():bias+=w*(U[i]*U[j] if w>0 else L[i]*L[j])
    mx=bias+sum(w*(U[i] if w>0 else L[i]) for i,w in v.items())
    insist(mx<rhs,"Farkas refutation is not strict")


def safe_file(base,name):
    insist(type(name) is str and not Path(name).is_absolute(),"invalid shard path")
    p=(base/name).resolve();insist(base.resolve() in p.parents,"shard outside certificate directory")
    return p


def shards(items,base):
    for d in items:
        path=safe_file(base,d["file"]);digest=hashlib.sha256()
        with path.open("rb") as src:
            for data in iter(lambda:src.read(1048576),b""):digest.update(data)
        insist(digest.hexdigest()==d["sha256"],"shard hash mismatch")
        count=0
        with gzip.open(path,"rt",encoding="utf-8") as src:
            for line in src:
                count+=1;yield parse(line)
        insist(count==integer(d["count"]),"incorrect shard count")


def verify(doc,base):
    M=integer(doc["M"]);insist(M>=2,"invalid M")
    num=integer(doc["c_num"]);den=integer(doc["c_den"]);insist(num>0 and den>0,"invalid target")
    c=F(num,den)
    D=integer(doc["D"]);insist(D>0,"invalid grid")
    L=list(map(integer,doc["L"]));U=list(map(integer,doc["U"]));root_box(L,U,M,D,c)
    counts={};files=shards(doc.get("shards",[]),base)
    def walk(node,lo,hi):
        box(lo,hi,M,D)
        kind=node[0];counts[kind]=counts.get(kind,0)+1
        if kind=="S":
            _,k,m,left,right=node;insist(0<integer(k)<M and lo[k]<integer(m)<hi[k],"invalid split")
            walk(left,lo,[min(x,m) if j<=k else x for j,x in enumerate(hi)])
            walk(right,[max(x,m) if j>=k else x for j,x in enumerate(lo)],hi)
        elif kind=="R":
            _,idx=node;row=next(files,None)
            insist(row is not None and integer(idx)==integer(row[0]) and len(row)==2,"missing subtree")
            walk(row[1],lo,hi)
        elif kind=="A":
            _,a,b=node;interval(a,b,M)
            insist(M*den*(S(hi,b)-S(lo,max(0,a-1)))<2*(b-a)*num*D*D,"interval leaf failed")
        elif kind in ("B","B2","C"):
            _,proof=node
            lf=[F(x,D) for x in lo];uf=[F(x,D) for x in hi]
            if kind=="C":sdp(proof,lf,uf,M,c)
            else:lp_leaf(kind,proof,lf,uf,M,c)
        else:raise ValueError("unknown tree node")
    if doc["mode"]=="GLOBAL_DNN_SDP":
        sdp(doc["proof"],[F(x,D) for x in L],[F(x,D) for x in U],M,c);counts["C"]=1
    else:
        insist(doc["mode"]=="HYBRID_BNB","unknown mode");walk(doc["proof"],L,U)
    insist(next(files,None) is None,"surplus subtree")
    return c,counts


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("certificate",type=Path)
    path=p.parse_args().certificate
    raw=gzip.open(path,"rb").read() if path.suffix==".gz" else path.read_bytes()
    doc=parse(raw)
    if "verifier_blob" in doc:
        code=Path(__file__).read_bytes()
        blob=hashlib.sha1(b"blob "+str(len(code)).encode()+b"\0"+code).hexdigest()
        insist(doc["verifier_blob"]==blob,"verifier fingerprint mismatch")
    c,counts=verify(doc,path.parent)
    print(json.dumps(dict(verified=True,upper=str(c),decimal_display=f"{float(c):.12f}",
                          yu_minus_bound=str(F(4585,10000)-c),alzahrani_benchmark_minus_bound=str(F(45504,100000)-c),
                          nodes=counts,certificate_content_sha256=hashlib.sha256(raw).hexdigest()),sort_keys=True))


if __name__=="__main__":main()
