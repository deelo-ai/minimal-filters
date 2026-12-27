import sys, time, urllib.request, urllib.parse, re
qs = sys.argv[1:]
for q in qs:
    url = 'https://export.arxiv.org/api/query?' + urllib.parse.urlencode({'search_query': q, 'max_results': 15})
    for a in range(3):
        try:
            x = urllib.request.urlopen(url, timeout=40).read().decode(); break
        except Exception as e: time.sleep(5); x = ''
    ents = re.findall(r'<entry>.*?<id>(.*?)</id>.*?<title>(.*?)</title>', x, re.S)
    print('==', q, len(ents))
    for i, t in ents: print('  ', i.split('/')[-1], ' '.join(t.split()))
    time.sleep(3)
