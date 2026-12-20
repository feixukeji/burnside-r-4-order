#!/usr/bin/env python3
"""Join replay logs and write exact support and fixed-content span tables."""
import argparse
from collections import Counter
import csv
from itertools import product
from math import comb
from pathlib import Path
import re
import sys

from upper import engine

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "code/br4"))
from check import b, defect, check as check_br4
sys.path.insert(0, str(ROOT / "code/br4_exact"))
from final import layers as formula_support, ordinary as formula_ordinary


ORDERS = (2, 12, 69, 422, 2728, 18191)
CLASSES = (1, 5, 7, 10, 13, 16, 19)
FACTOR_LINE = "factor bounds (including final zero) "


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def read_upper(path, rank):
    factors = None
    types, sums = {}, {}
    for line in path.read_text().splitlines():
        if line.startswith(FACTOR_LINE):
            factors = tuple(map(int, line.removeprefix(FACTOR_LINE).split()))
        elif line.startswith("TYPE "):
            _, r, n, alpha, dim, multiplicity = line.split()
            kind = tuple(map(int, alpha.split(",")))
            require(int(r) == rank and sum(kind) == int(n) and kind not in types, line)
            slots = rank
            count = 1
            for amount in Counter(kind).values():
                count *= comb(slots, amount)
                slots -= amount
            require(count == int(multiplicity), line)
            types[kind] = int(dim), count
        elif line.startswith("TYPE_SUM "):
            _, r, n, dim, total, gap = map_fields(line)
            require(r == rank and n not in sums and total-dim == gap, line)
            sums[n] = dim, total
    require(factors is not None and factors[-1] == 0, f"incomplete upper replay {path}")
    factors = factors[:-1]
    # At small ranks the seed is still replayed through weight six.
    while factors[-1] == 0:
        factors = factors[:-1]
    require(len(factors) == CLASSES[rank-1], f"unexpected class in {path}")
    require(factors[:2] == (rank, rank+comb(rank, 2)), f"first factors in {path}")
    gamma = (2*rank, factors[1]-rank, *factors[2:])
    for n, (dim, total) in sums.items():
        want = gamma[n-1] if n <= len(gamma) else 0
        require(dim == (rank if n == 1 else want), f"span dimension at ({rank}, {n})")
        require(total == sum(a*c for k, (a, c) in types.items() if sum(k) == n),
                f"type sum at ({rank}, {n})")
    require(all(n in sums for n in range(1, len(gamma)+1)), f"missing type layer in {path}")
    return gamma, factors, types, sums


def map_fields(line):
    label, *fields = line.split()
    return label, *map(int, fields)


def old_gamma():
    rows = []
    for line in (ROOT / "runs/br4/results.txt").read_text().splitlines():
        if line.startswith("  F "):
            values = tuple(map(int, line.split()[1:]))
            while not values[-1]:
                values = values[:-1]
            rows.append(values)
    require(tuple(map(sum, rows)) == ORDERS, "br4 reference data")
    return rows


def lower_lines(path):
    lines = path.read_text().splitlines()
    for check in ("basis and filtration checked", "left and right maps commute",
                  "cube and sandwich identity checked", "cycle checked", "swap checked",
                  "inversion checked", "transvection checked", "star and trace checked"):
        require(check in lines, f"missing lower replay check: {check}")
    return lines


def read_lower(path):
    lines = lower_lines(path)
    blocks = {}
    start = 2
    for line in lines:
        if not line.startswith("weights "):
            continue
        match = re.fullmatch(r"weights (\d+) to (\d+) rank (\d+) support totals ([\d ]+)",line)
        require(match is not None,line)
        a,end,rank = map(int,match.groups()[:3])
        ranks = tuple(map(int,match[4].split()))
        require(a == start and a <= end <= 2*a-1 and len(ranks)==7,"lower replay intervals")
        require(rank == sum(ranks),"lower support sum")
        blocks[a,end] = ranks
        start = end+1
    total = 14+sum(map(sum,blocks.values()))
    require(f"lower bound for log2 of |B(7,4)| {total}" in lines,"lower bound not closed")
    return blocks,total


def interval_support(support,a,end):
    return tuple(comb(7,s)*sum(support[s][a-1:end]) for s in range(1,8))


def compare_lower(path, upper, support):
    blocks,total = read_lower(path)
    require(bool(blocks) and max(b for _,b in blocks)==len(upper),"incomplete lower intervals")
    diffs = {}
    for (a,b),observed in blocks.items():
        expected = interval_support(support,a,b)
        require(sum(expected)==sum(upper[a-1:b]),"upper support sum")
        diff = tuple(x-y for x,y in zip(expected,observed))
        require(min(diff)>=0,f"lower bound exceeds upper at {a}–{b}")
        if any(diff):
            diffs[a,b]=diff
    return blocks,total,diffs


def verify_lower(path, upper, support):
    _,total,diffs = compare_lower(path,upper,support)
    require(not diffs and total==sum(upper),f"lower support gaps: {diffs}")


def verify_gap(path, support, blocks):
    lines = lower_lines(path)
    ranks = {}
    for line in lines:
        if line.startswith("gap weights "):
            match=re.fullmatch(r"gap weights (\d+) to (\d+) full support rank (\d+)",line)
            require(match is not None,line)
            lo,hi,rank=map(int,match.groups())
            require((lo,hi) not in ranks and 2<=lo<=13<=hi<=2*lo-1,"gap intervals")
            require(all((n,n) in blocks for n in range(lo,hi+1)),"gap block boundaries")
            previous=sum(blocks[n,n][-1] for n in range(lo,hi+1))
            target=interval_support(support,lo,hi)[-1]
            require(previous<=rank<=target,f"gap rank at {lo}–{hi}")
            print("gap weights",lo,hi,"full support old",previous,"new",rank,"upper",target)
            ranks[lo,hi]=rank-previous
    require(bool(ranks),"no gap replay intervals")
    return max(ranks.values())


def verify_marked_gap():
    """Join three independent weight-thirteen evaluations, without the order formula."""
    directory=ROOT/"runs/b74"
    polar=(directory/"polar13.log").read_text().splitlines()
    polars={}
    for line in polar:
        match=re.fullmatch(r"ordinary names (\d+) special pair (\d+) rank (\d+)",line)
        require(match is not None,line)
        m,pair,rank=map(int,match.groups())
        require(m not in polars and pair==int(m%2==0),"polarization blocks")
        polars[m]=rank
    require(set(polars)=={4,5,6,7},"missing polarization blocks")
    fold=(directory/"fold13.log").read_text().strip()
    fold_match=re.fullmatch(r"weight 13 folded rank-six tests \d+ terms, rank (\d+) per two-triple set",fold)
    require(fold_match is not None,"missing rank-six fold certificate")
    folded=int(fold_match[1])
    marker=(directory/"weight13.log").read_text().splitlines()
    require("weight 13 word terms 1068 ordered mark read 1" in marker,
            "missing ordered mark certificate")
    parts=[]
    for k in range(4):
        m,d=7-k,6-2*k
        parts.append(comb(7,k)*(comb(m,d)*polars[m]+(folded if k==2 else 0)))
    full=sum(parts)+1
    print("weight 13 full-support lower certificate",*parts,"plus marked line",1,"=",full)
    return full


def counterexample():
    u = engine(2)
    low = u["Low"]()
    for weight in range(2, 6):
        low.extend(weight)

    def layer(word, degree):
        return u["vec"](i for i in word if low.w[i] == degree)

    def eval_word(word):
        y, x, *rest = word
        value = layer(low.head[(y, x)], 2)
        for degree, letter in enumerate(rest, 3):
            value = u["image"](value, [
                layer(low.head.get((j, letter), ()), degree) for j in range(len(low.w))
            ])
        return value

    require(low.w.count(5)==2 , "rank-two class-five seed")
    x, y = eval_word((1, 0, 0, 0, 0)), eval_word((1, 0, 0, 1, 1))
    require(x == y != 0, "cross-type relation")
    print("B(2,4) L5 cross-type equality: [1,0,0,0,0] = [1,0,0,1,1] != 0")


def padded(values, width):
    return tuple(values)+(0,)*(width-len(values))


def support_ranks(rows):
    return {
        s: tuple(sum((-1)**(s-i)*comb(s,i)*rows[i][n] for i in range(1,s+1))
                 for n in range(len(rows[s])))
        for s in sorted(rows)
    }


def partitions(weight, slots, maximum):
    if weight == 0:
        yield ()
    elif slots:
        for first in range(min(weight, maximum), 0, -1):
            for rest in partitions(weight-first, slots-1, first):
                yield (first, *rest)


def p_guess(a, d, k):
    """A fit from support at most six, to test on support seven."""
    m = a+d
    if a+d+k == 1:
        return int(k == 0)
    if k == 0:
        if d == 0 or m < 3:
            return b(m)+defect(m)
        if d == 1:
            return b(m)+m-1
        if d == 2:
            return b(m)+3
        return b(m)+max(defect(m),int(m >= 4 and (a > 0 or m%2 == 0)))
    if m == 0:
        return 0
    if m == 1:
        return int(a == 1)
    if k == 1 and d == 0:
        return b(m)+defect(m)+2
    return b(m)+defect(m)+int(m >= 3 and (a > 0 or m%2 == 0))


def write_tables(outdir, rows, kinds, gamma_support, p_support):
    max_rank = len(rows)
    max_weight = CLASSES[max_rank-1]
    outdir.mkdir(parents=True, exist_ok=True)
    with (outdir/"layers.tsv").open("w") as file:
        out=csv.writer(file,delimiter="\t",lineterminator="\n")
        out.writerow(("rank","weight","gamma_log2","P_dim","type_span_sum","type_span_excess"))
        for r,(gamma,p,_,sums) in rows.items():
            for n, (g, q) in enumerate(zip(padded(gamma,len(p)),p),1):
                _, total = sums.get(n,(0,0))
                gsum = 2*total if n == 1 else total
                out.writerow((r,n,g,q,gsum,gsum-g))
    with (outdir/"support.tsv").open("w") as file:
        out=csv.writer(file,delimiter="\t",lineterminator="\n")
        out.writerow(("support_size","weight","gamma_log2_per_subset","P_dim_per_subset"))
        for s in rows:
            for n,(g,p) in enumerate(zip(gamma_support[s],p_support[s]),1):
                out.writerow((s,n,g,p))

    headers=("weight","type","support_size","singles","doubles","triples",
             "gamma_span_log2","P_span_dim","pell_base","pell_defect","P_guess","P_minus_guess")
    with (outdir/"types.tsv").open("w") as file, (outdir/"exceptions.tsv").open("w") as bad:
        out=csv.writer(file,delimiter="\t",lineterminator="\n")
        exceptions=csv.writer(bad,delimiter="\t",lineterminator="\n")
        out.writerow(headers)
        exceptions.writerow(headers)
        for n in range(1,max_weight+1):
            for kind in partitions(n,max_rank,n):
                s=len(kind)
                a,d,k=(kind.count(j) for j in (1,2,3))
                value=kinds.get(kind,0)
                gamma,p=(2,1) if kind == (1,) else (value,value)
                if kind == (2,):
                    p=1
                guess=p_guess(a,d,k) if a+d+k==s else 0
                m=a+d
                line=(n,",".join(map(str,kind)),s,a,d,k,gamma,p,b(m),defect(m),guess,p-guess)
                out.writerow(line)
                if p != guess:
                    exceptions.writerow(line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upper-r7",type=Path)
    parser.add_argument("--lower-r7",type=Path)
    parser.add_argument("--gap-r7",type=Path)
    parser.add_argument("--out",type=Path,default=ROOT/"data/b74")
    args=parser.parse_args()
    require(bool(args.upper_r7)==bool(args.lower_r7),"give both rank-seven logs")
    require(not args.gap_r7 or args.upper_r7,"give both original logs with the gap replay")
    raw=old_gamma()
    rows={1: ((2,), (1,1), {(1,):(1,1)}, {1:(1,1)})}
    for r in range(2,7):
        rows[r]=read_upper(ROOT/"runs/b74"/f"types-r{r}.log",r)
    require([row[0] for row in rows.values()]==raw,"lower-rank factor mismatch")
    if args.upper_r7:
        upper,p,types,sums=read_upper(args.upper_r7,7)
        require(sum(upper)==123047,"rank-seven initial upper bound")
        # Group-law certificate in br4_final_audit/weight8.py. The rank of
        # the individual (2,1^6) span is preserved by its three witnesses.
        gamma=tuple(x-int(n==8) for n,x in enumerate(upper,1))
        p=tuple(x-int(n==8) for n,x in enumerate(p,1))
        sums[8]=(sums[8][0]-1,sums[8][1])
        rows[7]=gamma,p,types,sums
    width=CLASSES[len(rows)-1]
    gamma_support=support_ranks({r:padded(row[0],width) for r,row in rows.items()})
    p_support=support_ranks({r:padded(row[1],width) for r,row in rows.items()})
    require(all(v>=0 for row in gamma_support.values() for v in row),"negative support rank")
    require(all(v>=0 for row in p_support.values() for v in row),"negative P support rank")
    require(p_support[1][:2]==(1,1) and p_support[2][:2]==(0,1),"first P support ranks")
    kinds={}
    for r,(gamma,p,types,sums) in rows.items():
        for kind in set(kinds)|set(types):
            value=types.get(kind,(0,0))[0]
            if len(kind)<r:
                require(kinds.get(kind,0)==value,f"type changes under inclusion: {r}, {kind}")
            else:
                kinds[kind]=value
        if r>=2:
            kind=(1,)*r
            require(gamma_support[r][r-1]==b(r)+defect(r)==kinds[kind],
                    f"multilinear Pell dimension at {r}")
        check_br4(r,[0,*gamma])
        print("rank",r,"log2",sum(gamma),"class",len(gamma),
              "full support",*gamma_support[r])
    if args.upper_r7:
        blocks,total,diffs=compare_lower(args.lower_r7,rows[7][0],gamma_support)
        require(total==123045 and diffs=={(13,13):(0,0,0,0,0,0,1)},
                f"unexpected original lower differences {diffs}")
        full=verify_marked_gap()
        lower=total+full-blocks[13,13][-1]
        require(lower==sum(rows[7][0]),"marked gap certificate does not close the bounds")
        print("rank 7 matched computational bounds",lower,sum(rows[7][0]))
        require(rows[7][0]==tuple(formula_ordinary(7)),"rank-seven formula discrepancy")
        for s,row in gamma_support.items():
            require(row==padded(formula_support(s)[1:],width),f"support formula at {s}")
        print("all rank-seven layers and supports agree with br4_final")
        if args.gap_r7:
            gain=verify_gap(args.gap_r7,gamma_support,blocks)
            print("rank 7 affine-only lower bound",total+gain)
    else:
        proper=sum(comb(7,s)*sum(row) for s,row in gamma_support.items())
        floor=proper+sum(b(x.count(1)+x.count(2)) for x in product((1,2,3),repeat=7))+defect(7)
        print("rank 7 proper-support log2",proper,"Pell lower bound on total log2",floor)
        prefix_support={**gamma_support,7:(0,)*6+(b(7)+defect(7),)}
        prefix=tuple(sum(comb(7,s)*prefix_support[s][n] for s in range(1,8))
                     for n in range(7))
        verify_lower(ROOT/"runs/b74/lower-r7-prefix.log",prefix,prefix_support)
        print("rank 7 verified gamma prefix",*prefix,"log2 index",sum(prefix))
        print("rank 7 verified P prefix",7,prefix[1]+7,*prefix[2:])
    counterexample()
    write_tables(args.out,rows,kinds,gamma_support,p_support)


if __name__=="__main__":
    main()
