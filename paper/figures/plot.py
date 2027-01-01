"""Draw figures/size_law.png. Run in the folder that holds compute.py."""
import os
import sys
from math import cos, floor, log2, pi

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

sys.path.insert(0, os.getcwd())
import compute as c  # noqa: E402

INK, MUTED, GRID = '#191919', '#666666', '#e3e3e3'
BLUE, ORANGE, AQUA = '#257de0', '#f47230', '#00b894'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10,
                     'axes.edgecolor': MUTED, 'text.color': INK,
                     'axes.labelcolor': INK, 'xtick.color': MUTED,
                     'ytick.color': MUTED})

fig, (left, right) = plt.subplots(1, 2, figsize=(9.6, 3.25))
errs = [i / 200 for i in range(100)]
left.plot(errs, [cos(pi * x)**2 for x in errs], color=INK, lw=2, zorder=2)
points = [i / 40 for i in range(1, 20)]
for d, color, mark in [(25, ORANGE, 'o'), (201, BLUE, 's')]:
    left.plot(points, [log2(c.vote_rand_size(d, x)) / d for x in points],
              mark, ms=6, color=color, mec='white', mew=0.8, zorder=3)
left.annotate(r'limit $\cos^2(\pi\varepsilon)$', (0.18, cos(pi * .18)**2),
              (0.24, 0.80), color=INK,
              arrowprops={'arrowstyle': '-', 'color': MUTED, 'lw': 0.8})
left.plot([], [], 's', ms=6, color=BLUE, label='vote of 201 bits')
left.plot([], [], 'o', ms=6, color=ORANGE, label='vote of 25 bits')
left.legend(frameon=False, loc='lower left', fontsize=9.5)
left.set_xlabel(r'allowed error $\varepsilon$')
left.set_ylabel(r'$\log_2$(expected leaves) per bit')
left.set_title('Error sets the exponent', loc='left', fontsize=11,
               fontweight='bold')
left.set_xlim(0, 0.5)
left.set_ylim(0, 1.03)

grid = [i / 80 for i in range(161)]
wave = [c.q_value(9, z) / 4**z for z in grid]
right.plot(grid, wave, color=INK, lw=2, zorder=2)
right.annotate(r'$4^{-z}Q_9(z)$, an estimate of $4^{-z}F(z)$',
               (0.32, wave[26]), (0.12, 1.085),
               color=INK, arrowprops={'arrowstyle': '-', 'color': MUTED,
                                      'lw': 0.8})
for d, color, mark in [(61, AQUA, '^'), (201, BLUE, 's')]:
    m = d // 2
    xs, ys = [], []
    for i in range(24):
        eps = 0.2 + i * 0.00125
        t = cos(pi * eps)**2
        n = floor(m * t)
        z = m * t - n + 0.25 + t / 2
        size = c.vote_rand_size(d, eps) / c.central(n)
        xs.append(z)
        ys.append(size / 4**z)
    right.plot(xs, ys, mark, ms=6, color=color, mec='white', mew=0.8,
               zorder=3, label=f'vote of {d} bits')
right.legend(frameon=False, loc='upper right', fontsize=9.5)
right.set_xlabel(r'phase $z$')
right.set_ylabel(r'expected leaves / ($4^z\,c_n$)')
right.set_title('The leading factor is a periodic wave', loc='left',
                fontsize=11, fontweight='bold')
right.set_xlim(0, 2)
right.set_ylim(0.9, 1.16)
for ax in (left, right):
    ax.grid(color=GRID, lw=0.7, zorder=0)
    ax.set_axisbelow(True)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
fig.tight_layout(w_pad=2.5)
fig.savefig('figures/size_law.png', dpi=300)
