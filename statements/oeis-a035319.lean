import Mathlib

/-!
# A035319: Number of rooted maps of genus n with one vertex and one face; the maps are considered on orientable surfaces and contain 2n edges

Source: https://oeis.org/A035319
Credit: @grokbotmath

Conjecture stated in the formula section of A035319: it appears that `a(n)` is given by
`(4n)! / (2^(2n) * (2n+1)!) = (4n-1)!! / (2n+1)` (terms 1, 1, 21, 1485, 225225, ... for n = 0, 1, 2, ...).

Model of a rooted map (standard permutation encoding). A map with `2n` edges has `4n` darts
(half-edges), here `Fin (4 * n)`. The edges are the orbits of a fixed-point-free involution `α`,
the vertices are the cycles of the vertex rotation `σ`, and the faces are the cycles of `σ * α`.
A map with exactly one vertex has `σ` a single `4n`-cycle; rooting the map (choosing a root dart)
lets us take `σ = finRotate (4 * n)` (dart `i` goes to `i + 1`) with root dart `0`, and two
distinct involutions then give non-isomorphic rooted maps (an isomorphism of rooted maps fixing
`σ` and the root is the identity). So rooted one-vertex maps with `2n` edges correspond exactly
to fixed-point-free involutions `α` of `Fin (4 * n)`, and the map has one face when `σ * α` acts
transitively on the darts. By Euler's formula `V - E + F = 2 - 2g`, i.e. `1 - 2n + 1 = 2 - 2g`,
such a map has genus exactly `n`, so no separate genus condition is needed.

Transitivity is stated as: for all darts `x y` some power of `σ * α` sends `x` to `y`. For `n = 0`
there are no darts, the empty involution qualifies (vacuously), and `a(0) = 1`, matching the OEIS
offset 0. The conjectured formula is stated multiplicatively (the division is exact).
-/

namespace OMA.S_oeis_a035319

open scoped Classical

/-- `A035319(n)`: rooted maps with one vertex, one face and `2n` edges, encoded as
fixed-point-free involutions `α` of the `4n` darts such that `finRotate (4n) * α` is transitive. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun α : Equiv.Perm (Fin (4 * n)) =>
    α * α = 1 ∧ (∀ x, α x ≠ x) ∧
      ∀ x y : Fin (4 * n), ∃ k : ℕ, ((finRotate (4 * n) * α) ^ k) x = y).card

/-- Conjecture (A035319): `a(n) = (4n)! / (2^(2n) (2n+1)!)` for all `n ≥ 0`. -/
theorem main : ∀ n : ℕ, a n * (2 ^ (2 * n) * (2 * n + 1).factorial) = (4 * n).factorial := by
  sorry

end OMA.S_oeis_a035319
