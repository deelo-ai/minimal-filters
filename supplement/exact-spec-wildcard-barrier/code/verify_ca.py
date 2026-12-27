"""Independent verifier: is the 0/1 array in FILE (rows of length k) a CA(N;t,k)?  usage: verify_ca.py FILE t"""
import itertools,re,sys
rows=[l.strip() for l in open(sys.argv[1]) if re.fullmatch(r'[01]+',l.strip())]
t=int(sys.argv[2]); k=len(rows[0])
bad=[S for S in itertools.combinations(range(k),t) if len({tuple(r[i] for i in S) for r in rows})<2**t]
print(f'N={len(rows)} k={k} t={t} uncovered t-sets={len(bad)} -> CA: {not bad}')
