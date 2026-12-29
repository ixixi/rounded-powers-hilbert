if not __debug__:
    raise RuntimeError("Please enable assertions for the finite model tests")
from math import factorial
from sympy.combinatorics import Permutation, PermutationGroup
from collections import defaultdict
def swap(d,n,i,j,h):
    p=list(range(d*n))
    for x in range(n):
        a=i*n+x
        b=j*n+(x+h)%n
        p[a],p[b]=b,a
    return Permutation(p)
cnt=0
for d in range(2,8):
    for n in range(1,10):
        tree=[swap(d,n,i,i+1,0) for i in range(d-1)]
        G=PermutationGroup(*(tree+[swap(d,n,0,d-1,1)]))
        assert G.order()==factorial(d)*n**(d-1)
        cnt+=1
print("fixed-product examples",cnt)
def poly_mul(a,b):
    c=defaultdict(int)
    for (u,i),s in a.items():
        for (v,j),t in b.items():
            c[(u+v,i+j)]+=s*t
    return {ij:s for ij,s in c.items() if s}
def rank(vecs):
    piv={}
    p=101
    for v in vecs:
        v={x:y%p for x,y in v.items() if y%p}
        while v:
            z=max(v)
            if z not in piv:
                inv=pow(v[z],-1,p)
                piv[z]={x:y*inv%p for x,y in v.items()}
                break
            c=v[z]
            for x,y in piv[z].items():
                t=(v.get(x,0)-y*c)%p
                if not t: v.pop(x,None)
                else: v[x]=t
    return len(piv)
def shift(f,h):
    return {(u+h[0],i+h[1]):q for (u,i),q in f.items()}
cnt=0
for B in range(1,10):
    V={(u,i) for i in range(B+1) for u in range(i-B,B+1-i)}
    for a in range(1,5):
        W={(u-2*a,i) for i in range(B-a+1) for u in range(i-B+a,B-a+1-i)}
        assert len(W)==max(0,B-a+1)**2
        cost=0
        for val,F in [(1,{(2,1):1,(2,0):1}),(-1,{(2,1):1,(3,0):1,(1,0):1,(2,0):1}),(0,{(2,1):1,(3,0):1,(2,0):1})]:
            R={(0,0):1}
            for j in range(a): R=poly_mul(R,F)
            x,y=max(R,key=lambda h:(val*h[0],h))
            delset={(u+x,i+y) for u,i in W}
            assert delset<=V
            cost+=sum(val*u for u,i in delset)
            left=[shift(R,h) for h in V]
            right={h:shift({(2*a,0):1},h) for h in V}
            m=2*len(V)-len(W)
            assert rank(left+list(right.values()))==rank(left+[right[h] for h in V-delset])==m
            cnt+=1
        assert cost==a*len(W)
print("Laurent basis tests",cnt)
