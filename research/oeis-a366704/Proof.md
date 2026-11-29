# Sphinx tilings of a triangular frame

Let $a(n)$ count the tilings of the equilateral triangle of side $n+12$ with its concentric, parallel triangle of side $n$ removed. Both chiralities of the sphinx are allowed. The frame is fixed, so rotating a tiling can produce a different tiling. This is the convention in [OEIS A366704](https://oeis.org/A366704).

**Theorem.** For every integer $k\geq 0$,

$$
a(3k+2)=144,\qquad a(3k+1)=180k+216.
$$

The proof uses a finite enumeration of sphinx placements, followed by an induction on the length of the sides. The companion verifier constructs its matrices from the six cells of a sphinx and performs the finite checks using exact integers. Run `node verify.cjs` in this directory. It needs no packages or network access. [Verification code](verify.cjs)

## 1. The frame has three identical corners

Take the axes of the triangular lattice at $60^\circ$ and write $N=n+12$. A unit cell has coordinates $(a,b,d)$, where $d=0$ is the triangle with vertices $(a,b),(a+1,b),(a,b+1)$ and $d=1$ is the other triangle in that unit rhombus. Put $c=N-1-d-a-b$. Three times the barycentric coordinates of the cell centroid, in lattice units, are

$$
(3a+1+d,\;3b+1+d,\;3c+1+d).
$$

The frame consists of the cells with $a,b,c\geq 0$ and $\min(a,b,c)<4$. Indeed, adding 4 to all three cell coordinates takes the triangle of side $n$ to the central hole. Cyclically permuting $a,b,c$ rotates the board by $120^\circ$ and preserves $d$.

One sphinx consists of the six cells

$$
(0,0,0),\ (0,0,1),\ (1,0,0),\ (1,0,1),\ (2,0,0),\ (0,1,0).
$$

In lattice axes, a $60^\circ$ rotation sends $(x,y)$ to $(-y,x+y)$, and reflection exchanges $x,y$. Applying these transformations to the centroids gives twelve distinct footprints up to translation. In each footprint the spans of $a,b,c$ (maximum minus minimum) are $1,2,2$ in some order. The verifier checks this for all twelve.

Suppose $n\geq12$, so $N\geq24$. At least one of $a,b,c$ is below 4 and at least one is at least 4. In a cyclic triple containing both kinds there is a unique transition from a large coordinate to a small one. Thus the sector $a\geq4,\ b<4$ and its two rotations partition the frame. Sweep this sector in order of increasing $a$. Its three parts are as follows.

| Range of $a$ | Part of the frame |
| --- | --- |
| $4\leq a<12$ | Outgoing arm of the preceding corner |
| $12\leq a<N-12$ | $s=N-24=n-12$ straight columns |
| $N-12\leq a<N$ | Incoming arm of the following corner |

A straight column has eight cells, indexed by $2b+d$. The following corner consists of the last range in the table together with the first range of the next sector, namely $4\leq b<12,\ c<4$. Its two arms contain 80 and 64 cells. For different $N$ the corner and its first three outgoing columns are translates of the same patch. The verifier builds this patch at $N=48$. Thus one circuit of the frame comprises three copies of $s$ straight columns followed by a 144-cell corner. At $n=12$ consecutive corners meet directly.

## 2. Exact counts across a cut

Up to rotation, each cut between blocks crosses the four-row strip $0\leq b<4$ at $a=h$, with $12\leq h\leq N-12$. A sphinx crossing the cut touches the strip and occupies cells on both sides of $h$. The span bounds put every cell of that tile in $h-2\leq a\leq h+1$, with $b\leq5$. Hence $a\geq10$ and

$$
c=N-1-d-a-b\ \geq\ N-h-8\ \geq\ 4.
$$

Every cell of the tile therefore has $b<4$. Conversely all four rows exist in the two columns immediately on each side of the cut. This proves that crossing tiles can be enumerated in a single straight strip, even at the ends of corners.

Record a cut by the **set of occupied cells on its forward side** belonging to tiles crossing that cut. After moving the cut to $a=0$, enumerate the twelve footprints at every translation that spans $a=-1,0$ and stays in the four rows. There are 48 such tiles. Enumerate their pairwise disjoint subfamilies and retain the sets of cells they occupy to the right of the cut. There are 343 distinct sets, including the empty set. Tiles extend at most two columns beyond the cut. A set can arise from several subfamilies. Those choices are counted when their tiles are placed.

For each of the 343 incoming sets, fill the unoccupied cells of a block with tiles that start in the block. In a straight column such a tile has its minimum $a$ in that column. In a corner such a tile lies in the corner and its first two outgoing columns. A tile cannot cross both ends of a corner since crossing the incoming end requires $b<4$ throughout and crossing the outgoing end requires some $b\geq12$. Edge connectivity therefore gives each tile a unique first block in cyclic sweep order.

The finite search picks the first uncovered cell in a fixed order and tries the available placements whose least cell is that cell. In every completion exactly one tile covers that cell. Induction on the number of unfilled cells shows that the search counts every completion once. After filling the block, the occupied outgoing cells give its outgoing set. This includes occupancy carried across an entire straight column by a tile started earlier.

Let $T$ be the resulting matrix for one straight column and $C$ the matrix for one corner. Each entry is the number of local choices with its prescribed incoming and outgoing sets. The verifier enumerates every translation by the two coordinate minima of its footprint and tests containment in the block and its outgoing columns. It obtains 164 nonzero entries of $T$ and 314 of $C$.

A full tiling determines a closed sequence of these sets together with one local choice per block. Conversely, compatible local choices on a closed sequence give a full tiling. To see why every occupied cell in a set is accounted for, start just after a corner. Its incoming set lies entirely inside that corner, so all outgoing occupancy comes from its own placed tiles. Follow the blocks around the frame. At each block the incoming occupancy is now accounted for, and the local rule enforces disjointness and full coverage. Closure gives the same compatibility at the initial cut. The initial cut is fixed on the board, so each tiling is counted once. Consequently

$$
a(n)=\operatorname{tr}\big((T^{\,n-12}C)^3\big)\qquad(n\geq12).
$$

## 3. Why four traces determine each whole subsequence

Fix $r\in\{1,2\}$. Put $B=T^3$, $A=T^rC$ and $A_q=B^q A$. The transfer formula gives $a(12+r+3q)=\operatorname{tr}(A_q^3)$.

The verifier checks that $A$ and $BA$ have the same positive entries **by position**. All coefficients are nonnegative. The support of a product depends only on the two supports, so every $A_q$ has this same support. Call a position $(i,j)$ active if it lies on a directed closed walk of length three in this support, allowing repeated vertices. The only entries that appear in $\operatorname{tr}(A_q^3)$ are active.

For each active $(i,j)$ the verifier makes the following two checks on the matrices constructed above.

1. For every $h$ with $B_{ih}>0$ and $A_{hj}>0$, the position $(h,j)$ is also active.
2. The $(i,j)$ entry of $B^2A-2BA+A$ is zero.

The first check shows that left multiplication by $B$, restricted to the active entries on this fixed support, is a fixed linear map $L$. If $v_q$ lists the active entries of $A_q$, then $v_{q+1}=Lv_q$. The second check says $v_2-2v_1+v_0=0$. Applying $L^q$ proves that the second difference vanishes for every $q$. Thus each active entry is an affine function of $q$.

Each summand in the trace is a product of three such entries. The trace is therefore a polynomial in $q$ of degree at most three. The following four evaluations for each $r$ determine the polynomial for every $q$.

| $r$ | Active entries | $q=0$ | $q=1$ | $q=2$ | $q=3$ | Polynomial |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 20 | 936 | 1116 | 1296 | 1476 | $936+180q$ |
| 2 | 10 | 144 | 144 | 144 | 144 | $144$ |

For $k=q+4$, these are the two claimed formulas for every $k\geq4$.

## 4. The eight smaller frames

For $0\leq k<4$ the verifier generates all placements on the entire frame and counts its exact covers by the first-uncovered-cell rule. This computation uses the original frame cells directly.

| $k$ | $a(3k+1)$ | $a(3k+2)$ |
| ---: | ---: | ---: |
| 0 | 216 | 144 |
| 1 | 396 | 144 |
| 2 | 576 | 144 |
| 3 | 756 | 144 |

These counts complete the proof for every nonnegative $k$.
