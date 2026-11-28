from itertools import product,permutations

def run():
    vectors=list(product(range(2),repeat=3))
    for i in range(3):
        answer=lambda c,x:sum(c[g]*x[(i+g)%3] for g in range(3))%2
        signatures={tuple(answer(c,x) for x in vectors) for c in vectors}
        late=max(len({answer(c,x) for c in vectors}) for x in vectors)
        assert len(signatures)==8 and late==2
    group=list(permutations(range(3)))
    def mul(p,q):return tuple(p[k] for k in q)
    noncommuting=0
    for p,q,z in product(group,repeat=3):
        assert mul(mul(z,p),q)==mul(z,mul(p,q))
        noncommuting+=mul(z,mul(p,q))!=mul(z,mul(q,p))
    assert noncommuting>0
    print(3*8*8,"binary evaluations and",len(group)**3,"ordered products checked")
if __name__=="__main__":run()
