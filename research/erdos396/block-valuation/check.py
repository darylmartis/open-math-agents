from functools import cache
from math import comb
import json

@cache
def central(n):
    return comb(2*n, n)

def vp(p, n):
    assert n > 0
    result = 0
    while n % p == 0:
        result += 1
        n //= p
    return result

counts = [0, 0]
largest = 0
for p in (2, 3, 5, 7, 11):
    for e in range(4):
        block = p**e
        for u in range(9):
            for r in range(block):
                n = block*u+r
                if n > 4000:
                    continue
                carry = 2*r >= block
                predicted = vp(p, central(u)) + vp(p, central(r))
                if carry:
                    predicted += vp(p, 2*u+1)
                actual = vp(p, central(n))
                assert actual == predicted, (p, e, u, r, actual, predicted)
                counts[carry] += 1
                largest = max(largest, n)
print(json.dumps({"method": "exact central binomial integers and repeated prime division",
                  "no_block_carry": counts[0], "with_block_carry": counts[1],
                  "total": sum(counts), "largest_endpoint": largest, "result": "pass"}, indent=2))
