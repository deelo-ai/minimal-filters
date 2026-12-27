import sys, json
sys.path.insert(0, '..')
import propA_check
from collections import Counter
c = Counter(); bad=[]
for line in open('../csv/e4.jsonl'):
    r = json.loads(line); s = r['spec']
    if s.get('sensing') != 'type': continue
    try: res = propA_check.check(s)
    except Exception as e: c['err']+=1; continue
    key = ('pair' if res['pair'] else 'nopair', r.get('union_lb'), r.get('union_ub'), s.get('task'))
    c[key]+=1
print(c)
