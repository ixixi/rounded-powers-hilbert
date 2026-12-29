from math import isqrt

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def remainder(a,b,p):
    a=a[:]
    inv=pow(b[-1],-1,p)
    while len(a)>=len(b):
        h=len(a)-len(b)
        c=a[-1]*inv%p
        for i,x in enumerate(b):
            a[i+h]=(a[i+h]-c*x)%p
        trim(a)
    return a

def gd(a,b,p):
    while b:
        a,b=b,remainder(a,b,p)
    return len(a)-1

def witness(f,p):
    f=[a%p for a in f]
    def mul(a,b):
        c=[0]*9
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                c[i+j]+=x*y
        for i in range(8,4,-1):
            x=c[i]%p
            for j in range(5):
                c[i-5+j]-=x*f[j]
        return [x%p for x in c[:5]]
    t=[0,1]
    for b in bin(p)[3:]:
        t=mul(t,t)
        if b=='1':
            t=mul(t,[0,1])
    def diff(a):
        a=a[:]
        a[1]=(a[1]-1)%p
        return trim(a)
    if gd(f,diff(t),p):
        return 0
    z=[0]*5
    for c in reversed(t):
        z=mul(z,t)
        z[0]=(z[0]+c)%p
    d=gd(f,diff(z),p)
    return 1 if d==0 else (2 if d==2 else 0)

def rows(N):
    # Columns are the exponent, the first witnesses for 5 and 2+3,
    # and the nonnegative square root of D_m if it exists.
    primes=[p for p in range(2,300)
            if all(p%q for q in range(2,isqrt(p)+1))]
    q=1
    for m in range(1,N+1):
        q*=3
        a=[1]+[(q**j)>>(m*j) for j in range(1,6)]
        d=a[2]-a[1]**2
        r=isqrt(d)
        found={}
        for p in primes:
            code=witness(a[::-1],p)
            if code:
                found.setdefault(code,p)
            if len(found)==2:
                break
        if len(found)!=2:
            raise ValueError(f"missing a witness below 300 for m={m}")
        yield (m,found[1],found[2],r if r*r==d else "")


def main():
    from pathlib import Path
    import argparse,csv,sys
    parser=argparse.ArgumentParser(description="Verify the two modular certificates for each geometric quintic.")
    parser.add_argument("--emit",action="store_true",help="print independently regenerated CSV")
    parser.add_argument("--limit",type=int,default=10000)
    args=parser.parse_args()
    if not 1<=args.limit<=10000:
        parser.error("use 1..10000")
    header=["m","p5","p23","sqrt_D_if_square"]
    if args.emit:
        out=csv.writer(sys.stdout,lineterminator="\n")
        out.writerow(header)
        out.writerows(rows(args.limit))
        return
    with Path(__file__).with_name("certificates.csv").open(newline="",encoding="utf-8") as f:
        data=list(csv.reader(f))
    if len(data)!=10001 or data[0]!=header:
        raise ValueError("wrong certificate count or header")
    squares=[]
    maximum=(0,0)
    for row in rows(args.limit):
        m,p,q,r=row
        if list(map(str,row))!=data[m]:
            raise ValueError(f"certificate mismatch at m={m}")
        if r!="":
            squares.append((m,r))
        maximum=max(maximum,(p,m),(q,m))
    print("Verified rows:",args.limit)
    print("Largest witness and index:",maximum)
    print("Square cases (m, root):",squares)


if __name__=="__main__":
    main()
