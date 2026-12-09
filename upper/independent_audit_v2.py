"""Independent integer audit from ordered pairs of bin masses."""
import argparse
from collections import Counter
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def integer(v, minimum=None):
    ensure(type(v) is int and (minimum is None or v >= minimum), "invalid integer")
    return v


def decode(raw):
    def unique(pairs):
        out = dict(pairs)
        ensure(len(out) == len(pairs), "duplicate field")
        return out

    def invalid(token):
        raise ValueError("unexpected number " + token)

    return json.loads(raw, object_pairs_hook=unique, parse_float=invalid, parse_constant=invalid)


def rows(value):
    ensure(isinstance(value, list), "expected rows")
    return value


def span(i, j, m):
    ensure(0 <= integer(i) < integer(j) <= m, "bad span")


@lru_cache(maxsize=8192)
def mass_terms(m, a, b):
    span(a,b,m)
    poly = Counter()
    for i in range(m):
        for j in range(max(0,a-1-i), b-i):
            for s,sign in ((i+1,1),(i,-1)):
                for t,other in ((j+1,1),(j,-1)):
                    poly[tuple(sorted((s,t)))] += sign*other
    return tuple((key,z) for key,z in poly.items() if z)


def affine(spec, l, u):
    tag,i,j = rows(spec)
    span(i,j,len(l)-1)
    if tag == "hi":
        return {(): u[j]-l[i], (i,): 1, (j,): -1}
    ensure(tag == "lo", "unknown bracket")
    return {(): min(0,u[i]-l[j]), (j,): 1, (i,): -1}


def product(poly, f, g, price):
    for a,x in f.items():
        for b,y in g.items():
            poly[tuple(sorted(a+b))] += price*x*y


def audit_leaf(t, l, u, m, d, num, den):
    if t[0] == "A":
        _,a,b = t
        span(a,b,m)
        def pairs(v,s):
            mass = [y-x for x,y in zip(v,v[1:])]
            return sum(mass[i]*mass[j] for i in range(s) for j in range(s-i))
        return m*den*(pairs(u,b)-pairs(l,max(0,a-1))) < 2*num*(b-a)*d*d
    tag,p = t
    ensure(tag == "B2" and isinstance(p,dict) and
           not set(p).difference(("intervals","linear","products","squares","scale")), "unknown proof")
    scale = integer(p.get("scale",1),1)
    poly = Counter()
    width = 0
    for a,b,w in rows(p["intervals"]):
        integer(w,0)
        for key,z in mass_terms(m,a,b):
            poly[key] += w*z
        width += w*(b-a)
    for f,w in rows(p.get("linear",[])):
        product(poly, affine(f,l,u), {():d}, integer(w,0))
    for f,g,w in rows(p.get("products",[])):
        product(poly, affine(f,l,u), affine(g,l,u), integer(w,0))
    for term in poly:
        poly[term] *= scale
    for w,v in rows(p.get("squares",[])):
        ensure(len(rows(v)) == m+1, "wrong square length")
        f = {(i,): c for i,c in enumerate(v) if integer(c)}
        product(poly,f,f,integer(w,0))
    upper = 0
    for monomial,z in poly.items():
        for i in monomial:
            z *= u[i] if z > 0 else l[i]
        upper += z
    return m*den*upper < 2*num*width*d*d*scale


def stream(base, shards):
    for item in rows(shards):
        name = Path(item["file"])
        path = (base/name).resolve()
        ensure(not name.is_absolute() and base.resolve() in path.parents, "unconfined shard")
        n = 0
        with path.open("rb") as f:
            sha = hashlib.sha256()
            for block in iter(lambda: f.read(65536),b""):
                sha.update(block)
            ensure(sha.hexdigest() == item["sha256"], "incorrect SHA-256")
            f.seek(0)
            with gzip.GzipFile(fileobj=f) as src:
                for line in src:
                    n += 1
                    ident,tree = rows(decode(line))
                    yield integer(ident,0),tree
        ensure(n == integer(item["count"],0), "wrong row count")


def audit(doc, base):
    m,d,n,e = (integer(doc[key],1) for key in ("M","D","c_num","c_den"))
    ensure(m >= 2 and doc["mode"] == "EXTREMAL_BNB" and integer(doc["version"]) == 2, "wrong format")
    p,q = integer(doc["gamma_num"]),integer(doc["gamma_den"])
    ensure((p,q) == (999,1000), "wrong gamma")
    l,u = doc["L"],doc["U"]
    for v in (l,u):
        ensure(len(rows(v)) == m+1 and v[0] == 0 and v[m] == d, "bad corner")
        ensure(all(integer(x,0) <= integer(y) for x,y in zip(v,v[1:])), "nonmonotone")
    for i in range(1,m):
        ensure(l[i] <= u[i] and q*m*l[i]*l[i] <= p*i*d*d, "bad floor")
        ensure(e*m*(d*d-u[i]*u[i]) <= 2*n*(m-2*i)*d*d if i*2 < m else u[i] == d, "bad cap")
    records = stream(base,doc["shards"])
    counts = Counter()
    pending = [(doc["proof"],l,u)]
    while pending:
        tree,lo,hi = pending.pop()
        typ = rows(tree)[0]
        counts[typ] += 1
        if typ == "R":
            _,idx = tree
            rec = next(records,None)
            ensure(rec is not None and rec[0] == integer(idx,0), "missing record")
            pending.append((rec[1],lo,hi))
        elif typ == "S":
            _,axis,z,left,right = tree
            ensure(0 < integer(axis) < m and lo[axis] < integer(z) < hi[axis], "invalid split")
            lower = [max(z,x) if i >= axis else x for i,x in enumerate(lo)]
            upper = [min(z,x) if i <= axis else x for i,x in enumerate(hi)]
            pending.extend(((right,lower,hi),(left,lo,upper)))
        else:
            ensure(audit_leaf(tree,lo,hi,m,d,n,e), "non-strict leaf")
    ensure(next(records,None) is None, "extra records")
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest",type=Path)
    path = parser.parse_args().manifest
    raw = path.read_bytes()
    doc = decode(gzip.decompress(raw) if path.suffix == ".gz" else raw)
    print(json.dumps(dict(verified=True, target=[doc["c_num"],doc["c_den"]], nodes=audit(doc,path.parent),
                          manifest_sha256=hashlib.sha256(raw).hexdigest(),
                          shard_sha256=[s["sha256"] for s in doc["shards"]]), sort_keys=True))
