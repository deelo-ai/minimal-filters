import re,sys
t=open(sys.argv[1]).read()
for e in t.split('<entry>')[1:]:
  ti=' '.join(re.search(r'<title>(.*?)</title>',e,re.S).group(1).split())
  i=re.search(r'<id>(.*?)</id>',e).group(1).split('/')[-1]
  d=re.search(r'<published>(.*?)</published>',e).group(1)[:4]
  print(i,d,ti[:120])
