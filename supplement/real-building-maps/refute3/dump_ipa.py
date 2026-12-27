import sys, json
import os
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '../code'))
import regions
for name in sys.argv[1:]:
    g,_=regions.load_ipa(name)
    json.dump(g, open(name+'.graph.json','w'), default=str)
    print(name, len(g['rooms']), len(g['doors']), str(g['doors'][:2])[:300])
