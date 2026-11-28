# Four-point lines and exceptional points

This is supporting work for Erdős #101, not a solution of the unrestricted conjecture.

## Published input

Raz, Sharir, and de Zeeuw, *Polynomials vanishing on Cartesian products: The
Elekes–Szabó Theorem revisited*, [arXiv:1504.05012, Corollary 6.3,
page 30](https://arxiv.org/pdf/1504.05012#page=30), bounds proper collinear
quadruples on a degree-d algebraic curve without line components by
O_d(n^(11/6)). The curve may be reducible. This incidence theorem is **not
formalized in this directory**.

## Elementary deduction

Let S be n real planar points with no five collinear. Suppose all but b points
lie on an algebraic curve of degree at most d. Remove those b points and the
sample points on its line components. There are at most d such components,
each containing at most four sample points. Applying the cited result to the
remaining set, and the deletion bound below, gives

    t4(S) <= O_d(n^(11/6)) + (b + 4d)n.

Here t4 counts lines containing exactly four sample points. Thus, for fixed d
and b=o(n), t4(S)=o(n²). The curve and its coefficients may vary with n.
There is no cubic exception for the quadruple statement. If d grows with n,
the unspecified degree-dependent constant must also be controlled.

This does not show that the anchor-generated configurations in reduction
Erdos101.erdos_101.R3.H2 have the required curve concentration.

## Kernel-checked bookkeeping

`CurveOutliers.lean` imports only Mathlib. Its statements are:

- `touching_card_le`: in a finite family of blocks of size at least two, where
  distinct blocks share at most one point, at most |B||S| blocks meet B.
- `deletion_bound`: the corresponding surviving-block count.
- `four_lines_deletion`: the unconditional real-plane specialization
  t4(S) <= t4(S ∖ B) + |B||S|.
- `littleO_transfer`: a subquadratic count remains subquadratic after an
  additional error b(n)n with b(n)=o(n).

The planar theorem represents each line by its four sample points. Its
`fourBlocks` definition requires four collinear points and saturation: every
point of S on their affine span already belongs to the block. Thus it counts
exact four-point lines, without assuming a five-point cap. This artifact does
not yet identify that count with the upstream `linesWithPointsFor` definition.

The deletion proof assigns a block meeting B an ordered pair consisting of
one point in B and a different point in S. Distinct blocks cannot receive
the same pair. The planar specialization proves this uniqueness using
`Collinear.affineSpan_eq_of_ne` and saturation.

Reproduce using `lake env lean /absolute/path/to/CurveOutliers.lean` inside
the pinned formal-conjectures environment recorded in `verification.json`.
The four `#print axioms` commands make the trusted axioms visible. No algebraic
incidence assumption is hidden in those four declarations.
