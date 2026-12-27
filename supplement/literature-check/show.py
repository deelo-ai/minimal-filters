import json,sys
for f in sys.argv[1:]:
    c=json.load(open(f)); print('=====',f, len(c) if isinstance(c,list) else '')
    if isinstance(c,dict) and 'data' in c: c=c['data']
    if isinstance(c,dict): print({k:c.get(k) for k in ('title','year','citationCount')}); continue
    for x in c:
        p=x.get('citingPaper') or x.get('citedPaper') or x
        print(p.get('year'),'|',p.get('title'),'|',', '.join(a['name'] for a in (p.get('authors') or [])[:3]),'|',(p.get('externalIds') or {}).get('ArXiv'),'|',(p.get('openAccessPdf') or {}).get('url'))
