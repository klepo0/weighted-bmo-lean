import WeightedBMO.SharpTailModels

/-!
# The two-point model of `lem.twopoint`

This file begins the construction of the model of `lem.twopoint`, the engine of the lower
bounds in `thm.sharp`(iii): `N` independent coins, each showing `a` with probability
`p = 1/(N a)` and `0` otherwise, with the cost of coin `k` equal to `a` on heads.

The coin space is `Fin N → Bool` rather than `Fin N → ℝ`, because `CostModel.ζ_nonneg` asks
for nonnegativity at *every* point of the ambient space, not merely almost everywhere; on
`Fin N → Bool` the costs `a · 1{ω k}` are nonnegative everywhere, and the two-point law is
carried by the measure `Measure.pi (fun _ => twoPointMu p)`.

What is here: the two-point measure and its total mass, the costs and their nonnegativity and
measurability. What is still to come: the `ℕ`-indexed extension of the natural filtration,
the conditional means `E[ζ_k | ℱ_k] = 1/N` (independence), the integrability of `W^λ`, and
the law of the number of heads.

`λ` is a reserved token in Lean 4, so the paper's `λ` is `lam` here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace WeightedBMO

/-- The two-point measure on `Bool`: mass `p` at `true` and `1 - p` at `false`. -/
noncomputable def twoPointMu (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

theorem twoPointMu_univ {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    twoPointMu p Set.univ = 1 := by
  have hpt : twoPointMu p Set.univ = ENNReal.ofReal p + ENNReal.ofReal (1 - p) := by
    simp [twoPointMu, add_comm]
  rw [hpt, ← ENNReal.ofReal_add h0 (by linarith : (0:ℝ) ≤ 1 - p),
    show p + (1 - p) = 1 by ring, ENNReal.ofReal_one]

theorem twoPointMu_isProbabilityMeasure {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (twoPointMu p) :=
  ⟨twoPointMu_univ h0 h1⟩

/-- The `k`-th cost of the two-point model: `a` if coin `k` shows heads, `0` otherwise, and
`0` beyond the horizon. -/
def twoPointCost (a : ℝ) (N : ℕ) (k : ℕ) (ω : Fin N → Bool) : ℝ :=
  if h : k < N then (if ω ⟨k, h⟩ = true then a else 0) else 0

theorem twoPointCost_nonneg {a : ℝ} (ha : 0 ≤ a) (N k : ℕ) (ω : Fin N → Bool) :
    0 ≤ twoPointCost a N k ω := by
  unfold twoPointCost
  split_ifs with h h'
  · exact ha
  · exact le_rfl
  · exact le_rfl

theorem twoPointCost_measurable {a : ℝ} {N : ℕ} (k : ℕ) :
    Measurable (twoPointCost a N k) := by
  unfold twoPointCost
  split_ifs with h
  · have hk : Measurable fun ω : Fin N → Bool => ω ⟨k, h⟩ := measurable_pi_apply _
    exact Measurable.ite (hk (measurableSet_singleton true)) measurable_const measurable_const
  · exact measurable_const

end WeightedBMO
