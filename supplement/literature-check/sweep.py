import json,time,urllib.request,urllib.parse,os,sys
B="https://api.semanticscholar.org/graph/v1/"
def get(path):
    for i in range(30):
        try:
            return json.loads(urllib.request.urlopen(B+path,timeout=60).read().decode())
        except urllib.error.HTTPError as e:
            if e.code==429: time.sleep(min(10+5*i,60)); continue
            return {"error":e.code}
        except Exception as e: time.sleep(10)
    return {"error":"fail"}
F="title,year,venue,externalIds,openAccessPdf,authors"
jobs=[l.split('\t') for l in open(sys.argv[1]).read().strip().split('\n')]
os.makedirs('s2',exist_ok=True)
for name,path in jobs:
    out='s2/'+name+'.json'
    if os.path.exists(out): continue
    if path.startswith('CIT:') or path.startswith('REF:'):
        kind='citations' if path.startswith('CIT:') else 'references'
        pid=path[4:]; allr=[]; off=0
        while True:
            r=get(f"paper/{pid}/{kind}?fields={F}&limit=1000&offset={off}")
            if 'data' not in r: allr.append(r); break
            allr+=(r['data'] or [{'note':'data null (publisher elided)'}])
            if 'next' in r and off<4000: off=r['next']
            else: break
            time.sleep(5)
        res=allr
    elif path.startswith('SEARCH:'):
        res=get("paper/search?"+urllib.parse.urlencode({'query':path[7:],'limit':40,'fields':F}))
    else:
        res=get(path)
    json.dump(res,open(out,'w'),indent=1); print(name,'done',flush=True)
    time.sleep(6)
