"""A short universal relation by true-group upper collection. Replay ranks 2..5."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
import re

assert __debug__
root = Path(__file__).resolve().parents[2]
source = root/'burnside-6-4'/'verification'/'upper.py'
def upper(r):
    # Functions from run_path share this namespace, even after run_path returns.
    g = run_path(str(source))['run'].__globals__
    g.update(D=r, X=range(r))
    return g

def small_laws():
    for r,word in ((3,(0,0,1,1,1,2)),(4,(1,0,2,3,3,3))):
        check_weight_six(r, word)

def check_weight_six(r,word):
    g = upper(r)
    lo = g['Low']()
    for c in range(2,7):
        lo.extend(c)
    # The initial two indices specify a square if equal, a bracket otherwise.
    def layer(word,d):
        assert all(lo.w[i]>=d for i in word)
        return g['vec'](i for i in word if lo.w[i]==d)
    w = layer(lo.head[word[:2]],2)
    print('word',word,'weight 2',list(g['ones'](w)))
    for d,i in enumerate(word[2:],3):
        v = 0
        for j in g['ones'](w):
            assert j>i
            v ^= layer(lo.head.get((j,i),()),d)
        w = v
        print('weight',d,'nonzero coordinates',list(g['ones'](w)))
    assert w==0
    print('[y^2,x,x,x,z] in P7' if r==3 else '[a,b,c,x,x,x] in P7')

def factors():
    raw = [[0],[0,2]]
    for r,total in zip(range(2,6),(12,69,422,2728)):
        output = StringIO()
        with redirect_stdout(output):
            upper(r)['run']()
        match = re.search(r'factor bounds \(including final zero\) ([0-9 ]+)',output.getvalue())
        dims = list(map(int, match[1].split()))
        assert dims[-1]==0 and dims[0]==r and sum(dims)==total
        raw.append([0,2*r,dims[1]-r]+dims[2:-1])
    # Parse just the two parts of the table in Theorem 1.
    tex = (root/'burnside-6-4'/'main.tex').read_text()
    theorem = tex.split(r'\begin{theorem}\label{thm:order}')[1].split(r'\end{theorem}')[0]
    rows = re.findall(r'^Rank &(.*?)\\\\',theorem,re.M)
    raw.append([0,12]+[int(num) for row in rows for num in row.split('&')])
    assert len(rows)==2 and sum(raw[6])==18191 and len(raw[6])==17
    for r in (4,5):
        series = [r,raw[r][2]+r]+raw[r][3:]
        log = (root / 'runs' / 'b74' / f'types-r{r}.log').read_text()
        line, = [v for v in log.splitlines() if v.startswith('factor bounds (including final zero) ')]
        assert list(map(int, line.split()[5:])) == series + [0]
    return raw

if __name__=='__main__':
    small_laws()
    for r,row in enumerate(factors()[1:],1):
        print('rank',r,'log2',sum(row),'layers',*row[1:])
