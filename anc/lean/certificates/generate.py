"""Propose relations by cubic shuffles. Lean checks every proposed
relation by actual evaluation on the six-letter layer."""
from itertools import permutations,product
from pathlib import Path
words=list(permutations('01234'))
index={w:i for i,w in enumerate(words)}
rows={}
out=[]
for length in range(3,6):
    terms=set()
    for f in product(range(3),repeat=length):
        if len(set(f))==3:
            terms ^= {tuple(sorted(range(length),key=f.__getitem__))}
    for start in range(6-length):
        for w in words:
            row=sorted(w[:start]+tuple(w[start+i] for i in p)+w[start+length:] for p in terms)
            mask=sum(1<<index[t] for t in row)
            while mask:
                bit=mask.bit_length()-1
                if bit not in rows:
                    rows[bit]=mask
                    out.append(" ".join("".join(t) for t in row))
                    break
                mask ^= rows[bit]
Path(__file__).with_name("T6.txt").write_text("\n".join(out)+"\n",encoding='ascii')
print(len(out),"proposed relations")
