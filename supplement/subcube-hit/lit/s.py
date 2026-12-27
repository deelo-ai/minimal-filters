import re,sys,time,subprocess
qs=['all:NEXP AND all:"hitting set"','all:"covering array" AND all:constraints AND all:complexity','all:separating AND all:DFA AND all:NFA','all:"self-verifying" AND all:automata','all:subcube AND all:"chromatic number"','all:succinct AND all:"set cover"','all:"combinatorial filter" AND all:minimization','all:"partial assignments" AND all:cover AND all:"total assignments"']
out=open('arxiv_search2.txt','w')
for q in qs:
    for attempt in range(3):
        r=subprocess.run(['curl','-s','-m','60','-G','https://export.arxiv.org/api/query','--data-urlencode','search_query='+q,'--data-urlencode','max_results=10'],capture_output=True,text=True).stdout
        tot=re.search(r'totalResults>(\d+)',r)
        if tot: break
        time.sleep(15)
    out.write('### %s  total=%s\n'%(q,tot.group(1) if tot else 'FAILED'))
    for e in r.split('<entry>')[1:]:
        i=re.search(r'<id>(.*?)</id>',e).group(1); t=' '.join(re.search(r'<title>(.*?)</title>',e,re.S).group(1).split())
        out.write('%s %s\n'%(i,t))
    out.flush(); time.sleep(8)
