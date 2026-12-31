"""Exhaustively test the explicit two-message decoder on cloned cycles."""
from itertools import combinations, product
import sys

n = int(sys.argv[1]) if len(sys.argv) > 1 else 5
m = int(sys.argv[2]) if len(sys.argv) > 2 else 2
assert n >= 5 and m >= 1
points = [(i,j) for i in range(n) for j in range(m)]
full = frozenset(range(n))
classes = [full] + [frozenset([i]) for i in range(n)] + [frozenset([i,(i+1)%n]) for i in range(n)]

def D1(z):
    (i,_), bit = z
    return frozenset((i,(i+1)%n)) if bit else frozenset(((i-1)%n,))

def decoder(pair):
    (x,a),(y,b) = pair
    if a and b:
        return full, None
    if a != b:
        p = (x,a) if a else (y,b)
        z = (y,b) if a else (x,a)
        key = z if z[0][0] == (p[0][0]+1)%n else p
        return D1(key), key
    if y[0] == (x[0]+1)%n:
        key = (x,a)
    elif x[0] == (y[0]+1)%n:
        key = (y,b)
    else:
        key = min((x,a),(y,b))
    return D1(key), key

def fits(pred, sample):
    return all((x[0] in pred) == bit for x,bit in sample)

def verify():
    checked = 0
    for states in product((-1,0,1),repeat=len(points)):
        sample = [(x,bool(v)) for x,v in zip(points,states) if v >= 0]
        if len(sample) < 3 or not any(fits(h,sample) for h in classes):
            continue
        for pair in combinations(sample,2):
            h,key = decoder(pair)
            if fits(h,sample):
                assert key is None or key in pair
                break
        else:
            raise AssertionError(sample)
        checked += 1
    print('n=',n,'m=',m,'checked realizable samples:',checked)

if __name__ == '__main__':
    verify()
