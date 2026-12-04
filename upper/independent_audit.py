"""Independent mass-pair expansion and fraction-free matrix audit of published proofs."""
import argparse
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import lru_cache
import gzip
import hashlib
import json
from math import lcm
from pathlib import Path
import time

def require(v):
    if not v:raise ValueError("independent proof check failed")
def integer(x):
    require(type(x) is int);return x
def rational(x):
    require(type(x) in (str,int));return F(x)
def price(w):
    require(type(w) is int and w>=0);return w
def rect(spec,L,U):
    kind,s,t=spec;require(kind in ("lo","hi") and 0<=integer(s)<integer(t)<len(L))
    return (1,s,t,-max(0,L[t]-U[s])) if kind=="lo" else (-1,s,t,U[t]-L[s])
def psd_integer(P):
    n=len(P);scale=1
    for row in P:
        for v in row:scale=lcm(scale,v.denominator)
    A=[[int(v*scale) for v in r] for r in P];prev=1
    for k in range(n):
        r=max(range(k,n),key=lambda i:A[i][i]);pivot=A[r][r]
        require(pivot>=0)
        if pivot==0:
            require(not any(A[i][j] for i in range(k,n) for j in range(k,n)));return
        if r!=k:
            A[k],A[r]=A[r],A[k]
            for row in A:row[k],row[r]=row[r],row[k]
        for i in range(k+1,n):
            for j in range(i,n):
                z,rem=divmod(pivot*A[i][j]-A[i][k]*A[j][k],prev);require(rem==0);A[i][j]=A[j][i]=z
        prev=pivot

def matrix(proof,L,U,m,c):
    # Assemble the mass-coordinate identity by range updates instead of a
    # dense outer product per bracket. No search-time eigenvector is read.
    ha=[F(0)]*(2*m);ma=[F(0)]*(m+1);R=[[F(0)]*(m+1) for _ in range(m+1)]
    total=F(0);offset=F(0)
    for a,b,w in proof["lambda"]:
        require(0<=integer(a)<integer(b)<=m);w=rational(w);require(w>=0);total+=w
        for k in range(max(0,a-1),b):ha[k]+=w*F(m,2*(b-a))
    require(total==1)
    def span(s,t,z):ma[s]+=z;ma[t]-=z
    def block(a,b,s,t,z):R[a][s]+=z;R[b][s]-=z;R[a][t]-=z;R[b][t]+=z
    for sign,k,base in ((1,"mu",L),(-1,"nu",U)):
        for i,v in proof.get(k,[]):
            require(0<integer(i)<m);w=rational(v);require(w>=0);span(0,i,sign*w/2);offset-=sign*w*base[i]
    for b1,b2,w in proof.get("products",[]):
        w=rational(w);require(w>=0);p,a,b,f=rect(b1,L,U);q,s,t,g=rect(b2,L,U)
        offset+=w*f*g;span(a,b,w*p*g/2);span(s,t,w*q*f/2)
        block(a,b,s,t,w*p*q/2);block(s,t,a,b,w*p*q/2)
    for i in range(1,m):ma[i]+=ma[i-1]
    for i in range(m):
        for j in range(1,m):R[i][j]+=R[i][j-1]
    for i in range(1,m):
        for j in range(m):R[i][j]+=R[i-1][j]
    P=[[c-offset-ha[i+j]-ma[i]-ma[j]-R[i][j] for j in range(m)] for i in range(m)]
    N=proof["N"]
    if isinstance(N,dict):
        seen=set()
        for i,j,z in N["upper"]:
            require(0<=integer(i)<=integer(j)<m and (i,j) not in seen);seen.add((i,j));v=rational(z);require(v>=0)
            P[i][j]-=v
            if i!=j:P[j][i]-=v
    else:
        require(len(N)==m and all(len(r)==m for r in N))
        for i in range(m):
            for j in range(m):
                w=rational(N[i][j]);require(w>=0 and w==rational(N[j][i]));P[i][j]-=w
    require(all(P[i][j]==P[j][i] for i in range(m) for j in range(i)))
    if "P" in proof:require(P==[[rational(v) for v in r] for r in proof["P"]])
    psd_integer(P)

@lru_cache(maxsize=32768)
def ordered_pairs(m,a,b):
    require(0<=integer(a)<integer(b)<=m);q=defaultdict(int);stride=m+1
    for i in range(m):
        for j in range(m):
            if max(0,a-1)<=i+j<b:
                for u,s in ((i+1,1),(i,-1)):
                    for v,t in ((j+1,1),(j,-1)):
                        x,y=sorted((u,v));q[x*stride+y]+=s*t
    return [(k,w) for k,w in q.items() if w]

def linear_leaf(kind,p,l,u,m,c,D):
    sums=defaultdict(int);width=0;n=m+1
    def index(i,j):return min(i,j)*n+max(i,j)
    groups=[]
    for a,b,w in p["intervals"]:
        w=price(w);terms=ordered_pairs(m,a,b);width+=w*(b-a)
        for k,z in terms:sums[k]+=w*z
        if kind=="B" and not p.get("aggregate"):groups.append([(k,z*w) for k,z in terms])
    if kind=="B":
        if p.get("aggregate"):groups=[sums.items()]
        G=[a+b for a,b in zip(l,u)];h=[b-a for a,b in zip(l,u)]
        value=0;grad=[0]*n
        for g in groups:
            for k,w in g:
                i,j=divmod(k,n);value+=w*G[i]*G[j]+(max(w,0) if i==j else abs(w))*h[i]*h[j]
                grad[i]+=w*G[j];grad[j]+=w*G[i]
        for spec,w in p.get("linear",[]):
            price(w);s,i,j,g=rect(spec,l,u);value+=2*D*w*(s*(G[j]-G[i])+2*g)
            grad[j]+=2*D*w*s;grad[i]-=2*D*w*s
        bound=value+sum(abs(a)*b for a,b in zip(grad,h));scale=4
    else:
        grad=[0]*n;bound=0;scale=1
        for spec,w in p.get("linear",[]):
            price(w);s,i,j,g=rect(spec,l,u);bound+=w*g*D;grad[j]+=s*w*D;grad[i]-=s*w*D
        for a,b,w in p.get("products",[]):
            price(w);s,i,j,g=rect(a,l,u);t,v,k,h=rect(b,l,u);bound+=w*g*h
            grad[j]+=w*s*h;grad[i]-=w*s*h;grad[k]+=w*t*g;grad[v]-=w*t*g
            for x,xx in ((j,s),(i,-s)):
                for y,yy in ((k,t),(v,-t)):sums[index(x,y)]+=w*xx*yy
        for k,w in sums.items():
            i,j=divmod(k,n);corner=u if w>0 else l;bound+=w*corner[i]*corner[j]
        bound+=sum(w*(u[i] if w>0 else l[i]) for i,w in enumerate(grad))
    require(m*c.denominator*bound<2*scale*c.numerator*width*D*D)
    return m*bound,2*scale*width*D*D

def load_file(path):
    with (gzip.open(path,"rb") if path.suffix==".gz" else path.open("rb")) as f:return json.load(f)
def audit(path):
    doc=load_file(path);m=integer(doc["M"]);D=integer(doc["D"]);c=F(integer(doc["c_num"]),integer(doc["c_den"]))
    require(D>0 and m>=2 and c>0);L=doc["L"];U=doc["U"];counts=Counter()
    for s in range(1,m):
        require(0<=integer(L[s]) and L[s]**2*m<=2*c*s*D**2)
        require((U[s]**2*m>=(m-2*c*(m-2*s))*D**2) if 2*s<m else U[s]==D)
    def records():
        for item in doc.get("shards",[]):
            src=(path.parent/item["file"]).resolve();require(path.parent.resolve() in src.parents)
            h=hashlib.sha256()
            with src.open("rb") as f:
                for chunk in iter(lambda:f.read(1<<20),b""):h.update(chunk)
            require(h.hexdigest()==item["sha256"]);n=0
            with gzip.open(src,"rt") as f:
                for line in f:n+=1;yield json.loads(line)
            require(n==item["count"])
    rows=records()
    def visit(t,l,u):
        require(len(l)==len(u)==m+1 and l[0]==u[0]==0 and l[-1]==u[-1]==D)
        require(all(l[i]<=u[i] for i in range(m+1)) and all(l[i]<=l[i+1] and u[i]<=u[i+1] for i in range(m)))
        k=t[0];counts[k]+=1
        if k=="S":
            i,z=t[1:3];require(0<integer(i)<m and l[i]<integer(z)<u[i])
            left=[min(z,x) for x in u[:i+1]]+u[i+1:]
            right=l[:i]+[max(z,x) for x in l[i:]]
            visit(t[3],l,left);visit(t[4],right,u)
        elif k=="R":
            j,sub=next(rows);require(j==t[1]);visit(sub,l,u)
        elif k=="A":
            a,b=t[1:];require(0<=integer(a)<integer(b)<=m)
            def prefix(x,t):
                p=[x[j+1]-x[j] for j in range(t)];return sum(p[i]*p[j] for i in range(t) for j in range(t-i))
            require(m*(prefix(u,b)-prefix(l,max(0,a-1)))<2*c*(b-a)*D**2)
        elif k in ("B","B2"):linear_leaf(k,t[1],l,u,m,c,D)
        else:require(k=="C");matrix(t[1],[F(x,D) for x in l],[F(x,D) for x in u],m,c)
    if doc["mode"]=="HYBRID_BNB":visit(doc["proof"],L,U)
    else:require(doc["mode"]=="GLOBAL_DNN_SDP");visit(["C",doc["proof"]],L,U)
    require(next(rows,None) is None);return c,counts
if __name__=="__main__":
    cli=argparse.ArgumentParser();cli.add_argument("path",type=Path);cli.add_argument("--output",type=Path);a=cli.parse_args()
    st=time.monotonic();c,counts=audit(a.path)
    d=dict(verified=True,upper=str(c),nodes=counts,seconds=time.monotonic()-st,file=str(a.path),sha256=hashlib.sha256(a.path.read_bytes()).hexdigest())
    if a.output:a.output.write_text(json.dumps(d,indent=1)+"\n")
    print(json.dumps(d),flush=True)
