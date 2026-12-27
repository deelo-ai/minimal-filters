"""Export a robot-case instance (built by their world builders) to plain JSON."""
import sys, json
import os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import analyse
def export(spec):
    F, w = analyse.build(spec)
    V = sorted(F.V, key=repr); Y = sorted(F.Y, key=repr)
    vi = {v: i for i, v in enumerate(V)}
    succ = {str(vi[v]): {repr(y): [vi[x] for x in F.succ(v, y)] for y in Y if F.succ(v, y)} for v in V}
    return dict(n=len(V), Y=[repr(y) for y in Y], V0=[vi[v] for v in F.V0],
                succ=succ, col={str(vi[v]): sorted(map(repr, F.c[v])) for v in V}, names=[repr(v) for v in V])
if __name__ == "__main__":
    print(json.dumps(export(json.loads(sys.argv[1]))))
