import sys,json,time,urllib.request,urllib.parse
def get(path,tries=10):
    url="https://api.semanticscholar.org/graph/v1/"+path
    for i in range(tries):
        try:
            return json.loads(urllib.request.urlopen(url,timeout=40).read().decode())
        except urllib.error.HTTPError as e:
            if e.code==429: time.sleep(4+3*i); continue
            return {"error":e.code}
        except Exception as e: time.sleep(3)
    return {"error":"fail"}
if __name__=="__main__":
    mode=sys.argv[1]
    if mode=="search":
        r=get("paper/search?"+urllib.parse.urlencode({'query':sys.argv[2],'limit':sys.argv[3] if len(sys.argv)>3 else 20,'fields':'title,year,venue,externalIds,openAccessPdf,authors'}))
        for p in r.get('data',[]) if isinstance(r,dict) else []:
            print(p.get('paperId'),'|',p.get('year'),'|',p.get('title'),'|',', '.join(a['name'] for a in p.get('authors',[])[:4]),'|',(p.get('externalIds') or {}).get('ArXiv'),'|',(p.get('openAccessPdf') or {}).get('url'))
        if 'error' in r: print(r)
    else:
        print(json.dumps(get(sys.argv[2]),indent=1))
