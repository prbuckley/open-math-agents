import Mathlib

/-!
# A222067: Decimal expansion of 1/(8*sqrt(3)).

Source: https://oeis.org/A222067
Credit: @prbuckley

A comment of N. J. A. Sloane (the author of the entry) says this constant is
"conjectured to be [the] center density of [the] densest packing of equal spheres
in six dimensions (achieved for example by the E_6 lattice)." The entry also links
to Sloane and Zabolotskii's table of maximal densities of equal-sphere packings,
some of whose values are only conjectural.

Conventions, matching the already-merged formalization of the Wikipedia sphere-packing
problem (`statements/wp-sphere-packing.lean`):
- Centers live in `EuclideanSpace ℝ (Fin n)`.
- A packing is a set of centers of balls of radius 1 with pairwise disjoint interiors,
  equivalently pairwise distance at least 2.
- The packing density of such a set is the limsup, as `R → ∞`, of the fraction of the
  ball of radius `R` covered by the packing. The maximal packing density in dimension
  `n` is the supremum of that quantity over all packings.
- The center density is the packing density divided by the volume of a ball of radius 1.
  Equivalently, it is the limsup of the number of centers in a large ball, divided by
  the volume of that ball. For the E₆ lattice scaled so that the minimal vector has
  length 2, the packing density is `π^3 / (48 * √3)` and the unit-ball volume in
  dimension 6 is `π^3 / 6`, so the center density is `1 / (8 * √3)`.
- The conjecture is that this value is optimal among all packings in dimension 6,
  lattice or not.
-/

namespace OMA.S_oeis_a222067

open MeasureTheory

/-- Centers of radius-`1` balls with pairwise disjoint interiors. -/
def IsSpherePacking (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 2 ≤ dist x y

/-- Upper packing density of the radius-`1` balls centered at `C`. -/
noncomputable def upperDensity (n : ℕ) (C : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Filter.limsup (fun R : ℝ =>
    (volume ((⋃ x ∈ C, Metric.ball x 1) ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) Filter.atTop

/-- Maximal packing density of an equal-ball packing in dimension `n`. -/
noncomputable def spherePackingDensity (n : ℕ) : ℝ :=
  sSup { d : ℝ | ∃ C : Set (EuclideanSpace ℝ (Fin n)),
    IsSpherePacking n C ∧ d = upperDensity n C }

/-- Maximal center density in dimension `n`: packing density divided by the volume
of a ball of radius 1. -/
noncomputable def spherePackingCenterDensity (n : ℕ) : ℝ :=
  spherePackingDensity n /
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- The maximal center density of an equal-sphere packing in six dimensions is
`1 / (8 * √3)`. -/
theorem main : spherePackingCenterDensity 6 = 1 / (8 * Real.sqrt 3) := by
  sorry

end OMA.S_oeis_a222067
