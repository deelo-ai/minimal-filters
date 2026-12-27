import sys,urllib.request,urllib.parse,re,time
for q in sys.argv[1:]:
    u="https://export.arxiv.org/api/query?"+urllib.parse.urlencode({'search_query':q,'max_results':10})
    try: d=urllib.request.urlopen(u,timeout=40).read().decode()
    except Exception as e: print(q,'ERR',e); continue
    print('==',q)
    for t,i in zip(re.findall(r'<entry>.*?<title>(.*?)</title>',d,re.S), re.findall(r'<entry>\s*<id>(.*?)</id>',d,re.S)):
        print('  ',i.strip(),' '.join(t.split()))
    time.sleep(3)
