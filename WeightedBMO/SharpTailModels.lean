import WeightedBMO.SharpTailUpper

/-!
# The class of models of `thm.sharp`(iii)

This file reifies the class over which the extremal tail `P^⋆` of Theorem 1.7 (`thm.sharp`)
is taken, and derives `thm.sharp`(ii) as a bound on it.

A model lives on a fixed measurable space `Ω` and consists of a probability measure, a
filtration, a horizon `n`, and nonnegative costs `ζ` satisfying the unit pathwise budget
`Σ_{j≤n} E_{j-1} ζ_j ≤ 1`. As in `WeightedBMO/SharpTail.lean`, `ζ k` is only required to be
`ℱ (k+1)`-measurable: that is the shift under which `W^λ` is a supermartingale. The
integrability of `W^λ_k` for every `λ ≥ 0` is a field, since mathlib's pull-out lemma cannot
supply it.

The cost bound of the class is a predicate `CostModel.BoundedBy`, so that both
`PstarC c u` (the paper's `P^⋆_c(u)`) and `Pstar u` (the paper's `P^⋆(u)`) come from the same
structure. Restricting `Ω` to one measurable space is a convenience: the lower bounds of
`thm.sharp`(iii) are obtained from explicit models, and the upper bound below holds for every
model on `Ω`.

`λ` is a reserved token in Lean 4, so the paper's `λ` is `lam` here.
-/

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace WeightedBMO

universe v

variable {Ω : Type*} [m : MeasurableSpace Ω]

/-- A model of the class of `thm.sharp`. -/
structure CostModel where
  /-- The probability measure. -/
  μ : Measure Ω
  /-- It is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- The filtration. -/
  ℱ : Filtration ℕ m
  /-- The horizon. -/
  n : ℕ
  /-- The costs. -/
  ζ : ℕ → Ω → ℝ
  /-- Costs are nonnegative. -/
  ζ_nonneg : ∀ k ω, 0 ≤ ζ k ω
  /-- The cost entering `W^λ` at step `k` is `ℱ (k+1)`-measurable. -/
  ζ_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ζ k)
  /-- Costs are integrable. -/
  ζ_int : ∀ k, Integrable (ζ k) μ
  /-- The unit pathwise budget. -/
  budget : ∀ᵐ ω ∂μ, ∑ j ∈ Finset.range (n + 1), bcond μ ℱ ζ j ω ≤ 1
  /-- Integrability of `W^λ_k`, for every `λ ≥ 0`. -/
  W_int : ∀ lam : ℝ, 0 ≤ lam → ∀ k, Integrable (Wlam ζ (bcond μ ℱ ζ) lam k) μ

namespace CostModel

variable (M : CostModel (Ω := Ω))

/-- The model belongs to the class whose costs are bounded by `c`. -/
def BoundedBy (c : ℝ) : Prop :=
  ∀ k, M.ζ k ≤ᵐ[M.μ] fun _ => c

/-- The tail event `{Z_n > u}`, written as the crossing event of the largest-jump barrier. -/
def tailEvent (u : ℝ) : Set Ω :=
  Crosses M.ζ u M.n

/-- The tail probability `P (Z_n > u)` of the model. -/
noncomputable def tail (u : ℝ) : ℝ≥0∞ :=
  M.μ (M.tailEvent u)

end CostModel

/-- The extremal tail `P^⋆_c (u)`: the supremum of `P (Z_n > u)` over the models whose costs
are bounded by `c`. -/
noncomputable def PstarC (c u : ℝ) : ℝ≥0∞ :=
  ⨆ (M : CostModel (Ω := Ω)), ⨆ (_ : M.BoundedBy c), M.tail u

/-- The extremal tail `P^⋆ (u)` over the whole class. -/
noncomputable def Pstar (u : ℝ) : ℝ≥0∞ :=
  ⨆ (M : CostModel (Ω := Ω)), M.tail u

theorem PstarC_le_Pstar (c u : ℝ) : PstarC (Ω := Ω) c u ≤ Pstar (Ω := Ω) u := by
  refine iSup_le fun M => iSup_le fun _ => ?_
  exact le_iSup (fun M : CostModel (Ω := Ω) => M.tail u) M

/-- **`thm.sharp`(ii) as a bound on the extremal tail**: for `u > 1` and `c > 0`,
`P^⋆_c (u) ≤ exp (-I_u (min c a_u))`. -/
theorem PstarC_le_exp {c u : ℝ} (hu : 1 < u) (hc : 0 < c) :
    PstarC (Ω := Ω) c u ≤ ENNReal.ofReal (Real.exp (-(Iu u (min c (au u))))) := by
  have hlam : 0 ≤ lambdaU u (min c (au u)) :=
    (lambdaU_pos hu (lt_min hc (au_pos hu))).le
  refine iSup_le fun M => iSup_le fun hM => ?_
  haveI := M.prob
  have h := thm_sharp_upper (μ := M.μ) (ℱ := M.ℱ) hu hc M.ζ_nonneg M.ζ_meas M.ζ_int hM
    M.budget (fun k => M.W_int (lambdaU u (min c (au u))) hlam k) (G := Set.univ)
    MeasurableSet.univ
  simpa [CostModel.tail, CostModel.tailEvent] using h

/-- The extremal tail over probability models on arbitrary sample spaces in
the given universe. -/
noncomputable def PstarAllC (c u : ℝ) : ℝ≥0∞ :=
  ⨆ (Ω : Type v) (m : MeasurableSpace Ω), @PstarC Ω m c u

/-- The unrestricted extremal tail over arbitrary sample spaces. -/
noncomputable def PstarAll (u : ℝ) : ℝ≥0∞ :=
  ⨆ (Ω : Type v) (m : MeasurableSpace Ω), @Pstar Ω m u

theorem PstarAllC_le_PstarAll (c u : ℝ) : PstarAllC.{v} c u ≤ PstarAll.{v} u := by
  apply iSup_le
  intro Ω
  apply iSup_le
  intro m
  exact (@PstarC_le_Pstar Ω m c u).trans
    ((le_iSup (fun m : MeasurableSpace Ω => @Pstar Ω m u) m).trans
      (le_iSup (fun Ω : Type v => ⨆ m : MeasurableSpace Ω, @Pstar Ω m u) Ω))

theorem PstarAllC_le_exp {c u : ℝ} (hu : 1 < u) (hc : 0 < c) :
    PstarAllC.{v} c u ≤ ENNReal.ofReal (Real.exp (-(Iu u (min c (au u))))) :=
  iSup_le fun Ω => iSup_le fun m => @PstarC_le_exp Ω m c u hu hc

end WeightedBMO
