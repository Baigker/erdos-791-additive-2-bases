#!/usr/bin/env python3
"""Replay a complete V2 extremal-prefix proof using integer arithmetic."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import gzip
import hashlib
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("run the verifier with assertions enabled")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def integer(x):
    require(type(x) is int, "expected integer")
    return x


def nat(x):
    require(integer(x) >= 0, "negative weight or index")
    return x


def array(x):
    require(type(x) is list, "expected JSON array")
    return x


def parse(raw):
    def obj(items):
        result = dict(items)
        require(len(result) == len(items), "duplicate key")
        return result

    def invalid(token):
        raise ValueError("non-integer JSON number: " + token)

    return json.loads(raw, object_pairs_hook=obj, parse_float=invalid, parse_constant=invalid)


def root(doc):
    m, d, n, e, p, q = (integer(doc[k]) for k in
                         ("M", "D", "c_num", "c_den", "gamma_num", "gamma_den"))
    require(integer(doc["version"]) == 2 and doc["mode"] == "EXTREMAL_BNB", "wrong format")
    require(m >= 2 and min(d, n, e) > 0 and (p, q) == (999, 1000), "invalid parameters")
    l, u = doc["L"], doc["U"]
    for f in (l, u):
        require(len(array(f)) == m+1 and all(type(v) is int for v in f), "invalid corner")
        require(f[0] == 0 and f[-1] == d and all(a <= b for a,b in zip(f,f[1:])), "corner order")
    require(all(a <= b for a,b in zip(l,u)), "empty root")
    for s in range(1, m):
        require(q*m*l[s]**2 <= p*s*d*d, "invalid lower bound")
        if 2*s < m:
            require(e*m*u[s]**2 >= (e*m-2*n*(m-2*s))*d*d, "invalid upper bound")
        else:
            require(u[s] == d, "invalid tail bound")
    return m, d, n, e


def interval(a, b, m):
    require(0 <= integer(a) < integer(b) <= m, "invalid interval")


def prefix(f, s):
    return sum((f[i+1]-f[i])*f[s-i] for i in range(s))


@lru_cache(maxsize=8192)
def coefficients(s):
    terms = Counter()
    for i in range(1, s+1):
        terms[tuple(sorted((i,s+1-i)))] += 1
    for i in range(1, s):
        terms[tuple(sorted((i,s-i)))] -= 1
    return tuple(terms.items())


def bracket(row, l, u):
    kind, i, j = array(row)
    interval(i,j,len(l)-1)
    if kind == "lo":
        return ((i,-1),(j,1)), -max(0,l[j]-u[i])
    require(kind == "hi", "unknown bracket")
    return ((i,1),(j,-1)), u[j]-l[i]


def check_b2(payload, l, u, params):
    m,d,n,e = params
    require(type(payload) is dict and set(payload) <=
            {"intervals","linear","products","scale","squares"}, "invalid B2 payload")
    scale = integer(payload.get("scale",1))
    require(scale >= 1, "invalid scale")
    quad, lin = defaultdict(int), defaultdict(int)
    width = bias = 0
    for a,b,w in array(payload["intervals"]):
        interval(a,b,m)
        width += nat(w)*(b-a)
        for s,v in ((b,w),(max(0,a-1),-w)):
            for key,z in coefficients(s):
                quad[key] += v*z*scale
    for f,w in array(payload.get("linear",[])):
        terms,h = bracket(f,l,u)
        v = nat(w)*d*scale
        bias += v*h
        for i,x in terms:
            lin[i] += v*x
    for f,g,w in array(payload.get("products",[])):
        fs,h = bracket(f,l,u)
        gs,t = bracket(g,l,u)
        v = nat(w)*scale
        bias += v*h*t
        for i,x in fs:
            lin[i] += v*x*t
            for j,y in gs:
                quad[tuple(sorted((i,j)))] += v*x*y
        for j,y in gs:
            lin[j] += v*y*h
    for w,vec in array(payload.get("squares",[])):
        nat(w)
        require(len(array(vec)) == m+1, "wrong square dimension")
        terms = [(i,x) for i,x in enumerate(vec) if integer(x) != 0]
        for pos,(i,x) in enumerate(terms):
            quad[i,i] += w*x*x
            for j,y in terms[pos+1:]:
                quad[i,j] += 2*w*x*y
    total = bias + sum(v*(u if v > 0 else l)[i] for i,v in lin.items())
    for (i,j),v in quad.items():
        f = u if v > 0 else l
        total += v*f[i]*f[j]
    require(m*e*total < 2*n*d*d*width*scale, "B2 leaf fails strict bound")


def check_leaf(node, l, u, params):
    m,d,n,e = params
    if node[0] == "A":
        _,a,b = node
        interval(a,b,m)
        require(m*e*(prefix(u,b)-prefix(l,max(0,a-1))) < 2*n*(b-a)*d*d, "A leaf fails strict bound")
    else:
        kind,payload = node
        require(kind == "B2", "unknown leaf")
        check_b2(payload,l,u,params)


def records(items, base):
    for item in array(items):
        name = Path(item["file"])
        path = (base/name).resolve()
        require(not name.is_absolute() and base.resolve() in path.parents, "invalid shard path")
        with path.open("rb") as src:
            digest = hashlib.sha256()
            for chunk in iter(lambda: src.read(1 << 20), b""):
                digest.update(chunk)
            require(digest.hexdigest() == item["sha256"], "shard digest mismatch")
            count = nat(item["count"])
            src.seek(0)
            with gzip.GzipFile(fileobj=src) as gz:
                for line in gz:
                    require(count > 0, "surplus shard rows")
                    count -= 1
                    idx,node = array(parse(line))
                    yield nat(idx),node
            require(count == 0, "missing shard rows")


def verify(doc, base):
    params = root(doc)
    rows, counts = records(doc["shards"],base), Counter()
    stack = [(doc["proof"],doc["L"],doc["U"])]
    while stack:
        node,l,u = stack.pop()
        kind = array(node)[0]
        counts[kind] += 1
        if kind == "S":
            _,k,z,left,right = node
            require(0 < integer(k) < params[0] and l[k] < integer(z) < u[k], "invalid split")
            stack.append((right,l[:k]+[max(z,x) for x in l[k:]],u))
            stack.append((left,l,[min(z,x) for x in u[:k+1]]+u[k+1:]))
        elif kind == "R":
            _,idx = node
            row = next(rows,None)
            require(row is not None and row[0] == nat(idx), "missing or incorrect reference")
            stack.append((row[1],l,u))
        else:
            check_leaf(node,l,u,params)
    require(next(rows,None) is None, "unreferenced shard rows")
    return counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    path = parser.parse_args().manifest
    raw = path.read_bytes()
    doc = parse(gzip.decompress(raw) if path.suffix == ".gz" else raw)
    counts = verify(doc,path.parent)
    print(json.dumps(dict(verified=True, target=[doc["c_num"],doc["c_den"]], nodes=counts,
                          manifest_sha256=hashlib.sha256(raw).hexdigest(),
                          shard_sha256=[s["sha256"] for s in doc["shards"]]), sort_keys=True))
