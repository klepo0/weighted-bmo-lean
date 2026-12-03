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


/-! ## The coin space, its law and the filtration of the model -/

abbrev tpSpace (N : ℕ) := Fin N → Bool

noncomputable def tpMu (N : ℕ) (p : ℝ) : Measure (tpSpace N) :=
  Measure.pi (fun _ : Fin N => twoPointMu p)

theorem tpMu_isProbability {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (tpMu N p) := by
  haveI : ∀ i : Fin N, IsProbabilityMeasure (twoPointMu p) := fun _ =>
    ⟨twoPointMu_univ h0 h1⟩
  refine ⟨?_⟩
  rw [tpMu, Measure.pi_univ]
  exact Finset.prod_eq_one (fun i _ => twoPointMu_univ h0 h1)

def tpCoord (N : ℕ) (i : Fin N) (ω : tpSpace N) : Bool := ω i

theorem tpCoord_stronglyMeasurable {N : ℕ} (i : Fin N) : StronglyMeasurable (tpCoord N i) :=
  (measurable_pi_apply i).stronglyMeasurable

noncomputable def tpNat (N : ℕ) :
    Filtration (Fin N) (inferInstance : MeasurableSpace (tpSpace N)) :=
  Filtration.natural (tpCoord N) (tpCoord_stronglyMeasurable (N := N))

noncomputable def tpFilt (N : ℕ) (hN : 0 < N) (k : ℕ) : MeasurableSpace (tpSpace N) :=
  if k = 0 then ⊥ else (tpNat N) ⟨min (k - 1) (N - 1), by omega⟩

theorem tpFilt_le {N : ℕ} (hN : 0 < N) (k : ℕ) :
    tpFilt N hN k ≤ (inferInstance : MeasurableSpace (tpSpace N)) := by
  simp only [tpFilt]
  split_ifs with h
  · exact bot_le
  · exact (tpNat N).le _

theorem tpFilt_mono {N : ℕ} (hN : 0 < N) : Monotone (tpFilt N hN) := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi
    exact bot_le
  · have hj : j ≠ 0 := by omega
    simp only [tpFilt, if_neg hi, if_neg hj]
    exact (tpNat N).mono (by simp only [Fin.le_def]; omega)

noncomputable def tpFiltration {N : ℕ} (hN : 0 < N) :
    Filtration ℕ (inferInstance : MeasurableSpace (tpSpace N)) :=
  ⟨tpFilt N hN, tpFilt_mono hN, tpFilt_le hN⟩


end WeightedBMO
