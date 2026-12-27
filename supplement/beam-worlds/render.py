"""render the directional beam world of the paper's running example F_ex (Fig. 1 of pfdm.tex)"""
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle
from filt import Filter, min_states, determinize, sim_exists
from world import planar_world
from realize import realize, compare
F = Filter([1, 2, 3, 4], {1}, ['s', 'w'], {(1, 's', 2), (1, 's', 4), (2, 'w', 2), (4, 's', 3), (3, 's', 4)},
           {1: {'red'}, 2: {'blue'}, 3: {'blue'}, 4: {'red'}})
W, meta = planar_world(F, 'dir'); G = realize(W, meta); n, nc, nb = compare(W, G)
print('F_ex: min(F)=%d ; world regions=%d cells=%d beams=%d T=%d crossings=%d' % (min_states(F), n, nc, nb, meta['T'], len(meta['drawing']['crossings'])))
det = determinize(W); print('min(world) =', min(k for k in range(1, 6) if sim_exists(W, k, det)))
fig, ax = plt.subplots(figsize=(16, 9))
xs = [c[0] for c in G['cell']]; ys = [c[1] for c in G['cell']]
ax.add_patch(Rectangle((min(xs) - 1, min(ys) - 1), max(xs) - min(xs) + 3, max(ys) - min(ys) + 3, color='#3a3a3a'))
def colour(nm):
    if nm in F.V or nm == ('iota',):
        c = F.col.get(nm, {'red'})
        return '#e06666' if 'red' in c else '#6fa8dc'
    k = nm[0]
    return {'p': '#f3f3f3', 'J': '#ffd966', 'q': '#b6d7a8', 'K': '#999999', 'K0': '#999999'}[k]
for c, nm in G['cell'].items():
    ax.add_patch(Rectangle((c[0], c[1]), 1, 1, color=colour(nm), lw=0))
labcol = {'s': '#cc0000', 'w': '#0000cc', ('s', 0): '#38761d', ('s', 1): '#b45f06'}
for k, (lab, (a, b)) in G['beams'].items():
    if a[0] == b[0]:
        y = max(a[1], b[1]); ax.plot([a[0], a[0] + 1], [y, y], color=labcol[lab], lw=2.2)
    else:
        x = max(a[0], b[0]); ax.plot([x, x], [a[1], a[1] + 1], color=labcol[lab], lw=2.2)
ax.set_xlim(min(xs) - 2, max(xs) + 3); ax.set_ylim(min(ys) - 2, max(ys) + 3); ax.set_aspect('equal'); ax.axis('off')
ax.set_title('Directional beam world of the running example $F_{ex}$ (rooms red/blue = task colour; corridor pieces light; '
             'junctions yellow; shadows green; closets grey).\nBeam colours: s red, w blue, clock $\\sigma_0$ green, $\\sigma_1$ orange.', fontsize=10)
plt.savefig('world_Fex.png', dpi=130, bbox_inches='tight'); print('saved world_Fex.png')
