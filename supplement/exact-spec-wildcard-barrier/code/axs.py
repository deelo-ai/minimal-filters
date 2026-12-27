import sys,re,urllib.request,urllib.parse,time
for q in sys.argv[1:]:
    url="https://export.arxiv.org/api/query?search_query="+urllib.parse.quote(q,safe=":+")+"&max_results=10"
    t=urllib.request.urlopen(url.replace(" ","+"),timeout=30).read().decode()
    print("===",q)
    for e in t.split('<entry>')[1:]:
        ti=' '.join(re.search(r'<title>(.*?)</title>',e,re.S).group(1).split())
        i=re.search(r'<id>(.*?)</id>',e).group(1)
        s=' '.join(re.search(r'<summary>(.*?)</summary>',e,re.S).group(1).split())
        print(i,'|',ti,'|',s[:300])
    time.sleep(3)
