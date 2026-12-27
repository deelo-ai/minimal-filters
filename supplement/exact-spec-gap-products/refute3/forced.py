# Which of the 26 "Conjecture M" data points are already forced by proved Theorem P?
# P(b): sep(D2) <= sep^2 ; P(c): sep(D2) >= chi_f^2 ; P(d): sep(D2) >= sep*chi_f
import re,sys,glob,math
rows=[]
for f in sys.argv[1:]:
    for l in open(f):
        m=re.search(r'sep (\d+) chi (\d+) chif ([\d.]+) sepDk (\d+)',l)
        if m: rows.append(tuple(float(x) for x in m.groups()))
        m=re.search(r'chi_f\(G\)=([\d.]+).*sep\(A_G\)=(\d+).*sep\(D_2 A_G\)=(\d+)',l)
        if m: cf,s,s2=map(float,m.groups()); rows.append((s,None,cf,s2))
forced=sum(1 for s,c,cf,s2 in rows if math.ceil(max(cf*cf,s*cf)-1e-9)>=s*s)
print('total',len(rows),'forced_by_P',forced,'informative',len(rows)-forced)
for r in rows:
    s,c,cf,s2=r
    if math.ceil(max(cf*cf,s*cf)-1e-9)<s*s: print('informative',r)
