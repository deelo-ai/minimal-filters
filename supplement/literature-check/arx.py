import sys,re,urllib.request,urllib.parse,time
def q(s,n=25):
    url="https://export.arxiv.org/api/query?"+urllib.parse.urlencode({'search_query':s,'max_results':n})
    for i in range(4):
        try: t=urllib.request.urlopen(url,timeout=40).read().decode(); break
        except Exception as e: time.sleep(5)
    else: print("FAIL",s); return
    print("### ",s)
    for e in re.findall(r'<entry>(.*?)</entry>',t,re.S):
        i=re.search(r'<id>(.*?)</id>',e).group(1); ti=' '.join(re.search(r'<title>(.*?)</title>',e,re.S).group(1).split())
        au=re.findall(r'<name>(.*?)</name>',e); print(i.split('/abs/')[-1],'|',ti,'|',', '.join(au[:4]))
    time.sleep(3)
for s in sys.argv[1:]: q(s)
