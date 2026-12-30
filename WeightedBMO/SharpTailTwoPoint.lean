import WeightedBMO.SharpTailModels
import Mathlib.Probability.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# The two-point model of `lem.twopoint`

This file constructs the model of `lem.twopoint`, the engine of the lower bounds in
`thm.sharp`(iii): `N` independent coins, each showing `a` with probability `p = 1/(N a)`
and `0` otherwise, with the cost of coin `k` equal to `a` on heads.

The coin space is `Fin N → Bool` rather than `Fin N → ℝ`, because `CostModel.ζ_nonneg` asks
for nonnegativity at *every* point of the ambient space, not merely almost everywhere; on
`Fin N → Bool` the costs `a · 1{ω k}` are nonnegative everywhere, and the two-point law is
carried by the measure `Measure.pi (fun _ => twoPointMu p)`.

The filtration of the model is the natural filtration **of the ℝ-valued costs**
`Filtration.natural (twoPointCost a N)`, shifted by one: `tpFilt a N 0 = ⊥` and
`tpFilt a N k = σ(ζ 0, …, ζ (k-1))`. That is the shift under which `W^λ` is a supermartingale
and under which `iIndepFun.condExp_natural_ae_eq_of_lt` applies. The marginal law of one coin
is computed by the projection route: a cylinder is a `Set.pi`, and `MeasureTheory.Measure.pi_pi`
evaluates a cylinder as a product of factor masses.

`λ` is a reserved token in Lean 4, so the paper's `λ` is `lam` here.
-/

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory Topology
open scoped ENNReal

namespace WeightedBMO

/-! The measurable space on `Bool` is pinned to `⊤` throughout this file, so that
`Measure.map` and the two-point measure live in the same instance world and
`Measure.map_apply` applies. -/
section TwoPoint

local instance : MeasurableSpace Bool := ⊤

/-! ## The two-point measure on `Bool` -/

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

theorem twoPointMu_true {p : ℝ} : twoPointMu p {true} = ENNReal.ofReal p := by
  simp [twoPointMu, add_comm]

/-! ## The costs -/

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

theorem twoPointCost_le {a : ℝ} (ha : 0 ≤ a) (N k : ℕ) (ω : Fin N → Bool) :
    twoPointCost a N k ω ≤ a := by
  unfold twoPointCost
  split_ifs with h h'
  · exact le_rfl
  · exact ha
  · exact ha

theorem twoPointCost_stronglyMeasurable {a : ℝ} {N : ℕ} (k : ℕ) : StronglyMeasurable (twoPointCost a N k) := by
  unfold twoPointCost
  split_ifs with h
  · have hk : Measurable fun ω : Fin N → Bool => ω ⟨k, h⟩ := @measurable_pi_apply (Fin N) (fun _ => Bool) _ (⟨k, h⟩)
    exact (Measurable.ite (hk (measurableSet_singleton true)) measurable_const
      measurable_const).stronglyMeasurable
  · exact stronglyMeasurable_const

/-! ## The coin space and its law -/

/-- The law of the `N` coins, each two-point with mass `p` at `true`. -/
noncomputable def tpMu (N : ℕ) (p : ℝ) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N => twoPointMu p)

theorem tpMu_isProbability {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbabilityMeasure (tpMu N p) := by
  haveI : ∀ i : Fin N, IsProbabilityMeasure (twoPointMu p) := fun _ =>
    ⟨twoPointMu_univ h0 h1⟩
  refine ⟨?_⟩
  rw [tpMu, Measure.pi_univ]
  exact Finset.prod_eq_one (fun i _ => twoPointMu_univ h0 h1)

/-- **The marginal law of one coin**, by the projection route: `{ω i = true}` is the
cylinder `Set.pi univ (fun j => if j = i then {true} else univ)`, and `Measure.pi_pi`
evaluates a cylinder as a product of factor masses. -/
theorem tpMu_head {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin N) :
    tpMu N p {ω : Fin N → Bool | ω i = true} = ENNReal.ofReal p := by
  haveI : ∀ j : Fin N, IsProbabilityMeasure (twoPointMu p) := fun _ =>
    twoPointMu_isProbabilityMeasure h0 h1
  have hset : {ω : Fin N → Bool | ω i = true}
      = Set.pi univ (fun j : Fin N => if j = i then {true} else univ) := by
    ext ω
    constructor
    · intro h
      have h0 : ω i = true := h
      rw [Set.mem_pi]
      intro j _
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl, Set.mem_singleton_iff]
        exact h0
      · rw [if_neg hj]; exact Set.mem_univ _
    · intro h
      have h' := (Set.mem_pi.mp h) i (Set.mem_univ i)
      rwa [if_pos rfl, Set.mem_singleton_iff] at h'
  rw [hset, tpMu, Measure.pi_pi]
  rw [Finset.prod_eq_single i
    (fun j _ hj => by rw [if_neg hj]; exact twoPointMu_univ h0 h1)
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [if_pos rfl]
  exact twoPointMu_true

/-! ## The filtration of the model -/

/-- The cost sequence, `ℕ`-indexed. -/
def tpCostSeq (a : ℝ) (N : ℕ) : ℕ → (Fin N → Bool) → ℝ := fun j => twoPointCost a N j

theorem tpCostSeq_stronglyMeasurable (a : ℝ) (N : ℕ) (j : ℕ) :
    StronglyMeasurable (tpCostSeq a N j) :=
  twoPointCost_stronglyMeasurable (a := a) (N := N) j

/-- The natural filtration of the ℝ-valued costs, `ℕ`-indexed. -/
noncomputable def tpNatCost (a : ℝ) (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Bool)) :=
  Filtration.natural (tpCostSeq a N) (tpCostSeq_stronglyMeasurable a N)

/-- The filtration of the model: trivial at `0`, then `σ(ζ 0, …, ζ (k-1))`. -/
noncomputable def tpFilt (a : ℝ) (N : ℕ) (k : ℕ) :
    MeasurableSpace (Fin N → Bool) :=
  if k = 0 then ⊥ else tpNatCost a N (k - 1)

theorem tpFilt_le (a : ℝ) (N : ℕ) (k : ℕ) :
    tpFilt a N k ≤ (inferInstance : MeasurableSpace (Fin N → Bool)) := by
  simp only [tpFilt]
  split_ifs with h
  · exact bot_le
  · exact (tpNatCost a N).le _

theorem tpFilt_mono (a : ℝ) (N : ℕ) :
    Monotone (tpFilt a N) := by
  intro i j hij
  by_cases hi : i = 0
  · subst hi
    exact bot_le
  · have hj : j ≠ 0 := by omega
    simp only [tpFilt, if_neg hi, if_neg hj]
    exact (tpNatCost a N).mono (by omega)

/-- The filtration of the model, as a `Filtration ℕ`. -/
noncomputable def tpFiltration (a : ℝ) (N : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin N → Bool)) :=
  ⟨tpFilt a N, tpFilt_mono a N, tpFilt_le a N⟩

/-- The cost entering `W^λ` at step `j` is measurable for the model's filtration at `j + 1`. -/
theorem twoPointCost_stronglyMeasurable_filt (a : ℝ) (N j : ℕ)
    :
    StronglyMeasurable[tpFilt a N (j + 1)] (twoPointCost a N j) := by
  have h2 : tpFilt a N (j + 1) = tpNatCost a N j := by
    simp only [tpFilt]
    rw [if_neg (by omega : j + 1 ≠ 0)]
    simp
  rw [h2]
  have h1 : MeasurableSpace.comap (tpCostSeq a N j) (inferInstance : MeasurableSpace ℝ)
      ≤ tpNatCost a N j :=
    le_iSup₂ (f := fun (j' : ℕ) (_ : j' ≤ j) =>
      MeasurableSpace.comap (tpCostSeq a N j') (inferInstance : MeasurableSpace ℝ)) j (le_refl j)
  have hmeas : Measurable[MeasurableSpace.comap (tpCostSeq a N j)
      (inferInstance : MeasurableSpace ℝ)] (tpCostSeq a N j) :=
    fun t ht => ⟨t, ht, rfl⟩
  exact hmeas.stronglyMeasurable.mono h1

/-! ## Integrability of `W^λ` on the two-point space -/

/-! ## Integrability of `W^λ` on the two-point space -/

/-- On the two-point space every `W^λ_k` is integrable: the measure is a probability measure,
the budget terms are nonnegative a.e., and the costs are at most `a`, so `W^λ_k` is bounded
by `(1 + λ a)^k` a.e. -/
theorem tpMu_Wlam_integrable {a p : ℝ} (ha : 0 < a) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    {N : ℕ} (lam : ℝ) (hlam : 0 ≤ lam) (k : ℕ) :
    Integrable (Wlam (twoPointCost a N)
      (bcond (tpMu N p) (tpFiltration a N) (twoPointCost a N)) lam k) (tpMu N p) := by
  haveI := tpMu_isProbability (N := N) h0 h1
  set ζ : ℕ → (Fin N → Bool) → ℝ := twoPointCost a N with hζdef
  set b := bcond (tpMu N p) (tpFiltration a N) ζ with hbdef
  have hbnn : ∀ᵐ ω ∂tpMu N p, ∀ j, 0 ≤ b j ω :=
    MeasureTheory.ae_all_iff.2 (fun j => bcond_nonneg (μ := tpMu N p) (ℱ := tpFiltration a N)
      (ζ := ζ) (fun k ω => twoPointCost_nonneg ha.le N k ω) j)
  have hsm : StronglyMeasurable[tpFiltration a N k] (Wlam ζ b lam k) :=
    stronglyMeasurable_Wlam (fun j => twoPointCost_stronglyMeasurable_filt a N j) k
  have hsm' : StronglyMeasurable (Wlam ζ b lam k) := hsm.mono ((tpFiltration a N).le k)
  have hae : AEStronglyMeasurable (Wlam ζ b lam k) (tpMu N p) := hsm'.aestronglyMeasurable
  have hbound : ∀ᵐ ω ∂tpMu N p, ‖Wlam ζ b lam k ω‖ ≤ (1 + lam * a) ^ k := by
    filter_upwards [hbnn] with ω hbnnω
    rw [hζdef]
    have hB : 0 ≤ ∑ j ∈ Finset.range k, b j ω := Finset.sum_nonneg (fun j _ => hbnnω j)
    have hW : 0 ≤ Wlam ζ b lam k ω :=
      (Wlam_pos (fun k ω => twoPointCost_nonneg ha.le N k ω) hlam k ω).le
    rw [Real.norm_eq_abs, abs_of_nonneg hW]
    have hexp : Real.exp (-(lam * ∑ j ∈ Finset.range k, b j ω)) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hconst : (1 + lam * a) ^ k = ∏ j ∈ Finset.range k, (1 + lam * a) := by
      rw [Finset.prod_const, Finset.card_range]
    have hprod : ∏ j ∈ Finset.range k, (1 + lam * ζ j ω) ≤ (1 + lam * a) ^ k := by
      rw [hconst]
      refine Finset.prod_le_prod (fun j _ => by
        have h0' := twoPointCost_nonneg ha.le N j ω
        nlinarith [h0', hlam]) (fun j _ => by
        have h1' := twoPointCost_le ha.le N j ω
        nlinarith [h1', hlam])
    unfold Wlam
    have hmul : Real.exp (-(lam * ∑ j ∈ Finset.range k, b j ω))
        * ∏ j ∈ Finset.range k, (1 + lam * ζ j ω) ≤ (1 + lam * a) ^ k := by
      refine (mul_le_mul hexp hprod (Finset.prod_nonneg (fun j _ => by
        have h0' := twoPointCost_nonneg ha.le N j ω
        nlinarith)) (by positivity)).trans ?_
      simp
    exact hmul
  exact ⟨hae, hasFiniteIntegral_of_bounded hbound⟩

/-- **The marginal map of one coin**: pushing the law of the `N` coins forward along the
projection `ω ↦ ω i` gives the two-point measure. -/
theorem tpMu_map_eval {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : Fin N) :
    (tpMu N p).map (fun ω : Fin N → Bool => ω i) = twoPointMu p := by
  haveI : ∀ j : Fin N, IsProbabilityMeasure (twoPointMu p) := fun _ =>
    twoPointMu_isProbabilityMeasure h0 h1
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have hset : (fun ω : Fin N → Bool => ω i) ⁻¹' s
      = Set.pi univ (fun j : Fin N => if j = i then s else univ) := by
    ext ω
    constructor
    · intro h
      have h0 : ω i ∈ s := h
      rw [Set.mem_pi]
      intro j _
      by_cases hj : j = i
      · rw [if_pos hj, hj]; exact h0
      · rw [if_neg hj]; exact Set.mem_univ _
    · intro h
      have h' := (Set.mem_pi.mp h) i (Set.mem_univ i)
      rwa [if_pos rfl] at h' 
  rw [hset, tpMu, Measure.pi_pi]
  rw [Finset.prod_eq_single i
    (fun j _ hj => by rw [if_neg hj]; exact twoPointMu_univ h0 h1)
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [if_pos rfl]

/-- **The coins are independent**: the joint law of the coordinates is the product of the
marginals, by `iIndepFun_iff_map_fun_eq_pi_map` and the marginal map. -/
theorem tpMu_iIndepFun_coords {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    iIndepFun (fun i : Fin N => (fun ω : Fin N → Bool => ω i)) (tpMu N p) := by
  haveI := tpMu_isProbability (N := N) h0 h1
  have hmap : ∀ i : Fin N, (tpMu N p).map (fun ω : Fin N → Bool => ω i) = twoPointMu p :=
    fun i => tpMu_map_eval h0 h1 i
  have h1' : (tpMu N p).map (fun ω : Fin N → Bool => fun i : Fin N => ω i) = tpMu N p := by
    have h : (fun ω : Fin N → Bool => fun i : Fin N => ω i) = id := by funext ω i; rfl
    rw [h, Measure.map_id]
  refine (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply i).aemeasurable)).2 ?_
  rw [h1']
  simp only [hmap]
  rfl

/-- The mean of a two-point cost, including the zero costs after the horizon. -/
theorem tpMu_integral_cost {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a : ℝ) (k : ℕ) :
    (∫ ω, twoPointCost a N k ω ∂tpMu N p) = if k < N then a * p else 0 := by
  by_cases hk : k < N
  · let A : Set (Fin N → Bool) := {ω | ω ⟨k, hk⟩ = true}
    have hmA : MeasurableSet A := (@measurable_pi_apply (Fin N) (fun _ => Bool) _ ⟨k, hk⟩) (measurableSet_singleton true)
    have heq : twoPointCost a N k = A.indicator (fun _ => a) := by
      funext ω
      simp [twoPointCost, hk, A, Set.indicator]
    rw [heq, integral_indicator hmA, setIntegral_const, smul_eq_mul, if_pos hk, measureReal_def]
    rw [show tpMu N p A = ENNReal.ofReal p from tpMu_head h0 h1 ⟨k, hk⟩,
      ENNReal.toReal_ofReal h0, mul_comm]
  · simp [twoPointCost, hk]

/-- Before a coin is revealed, its conditional mean equals its ordinary mean. -/
theorem tpMu_condExp_cost {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a : ℝ) (k : ℕ) :
    bcond (tpMu N p) (tpFiltration a N) (twoPointCost a N) k =ᵐ[tpMu N p]
      fun _ => if k < N then a * p else 0 := by
  let μ := tpMu N p
  haveI := tpMu_isProbability (N := N) h0 h1
  let ζ := twoPointCost a N
  let ℱ := tpFiltration a N
  change μ[ζ k|ℱ k] =ᵐ[μ] _
  by_cases hk : k < N
  · have hmean : (∫ ω, ζ k ω ∂μ) = a * p := by simp [μ, ζ, tpMu_integral_cost h0 h1, hk]
    rw [if_pos hk, ← hmean]
    rcases Nat.eq_zero_or_pos k with hzero | hpos
    · subst k
      have hbot : ℱ 0 = ⊥ := by change tpFilt a N 0 = ⊥; simp [tpFilt]
      rw [hbot]
      simpa [measureReal_def, measure_univ] using condExp_bot_ae_eq (μ := μ) (ζ 0)
    · let j : Fin N := ⟨k, hk⟩
      let i : Fin N := ⟨k - 1, by omega⟩
      let c (l : Fin N) (ω : Fin N → Bool) : ℝ := if ω l = true then a else 0
      have hc (l : Fin N) : c l = ζ l := by
        funext ω
        simp [c, ζ, twoPointCost, l.isLt]
      have hcmeas (l : Fin N) : StronglyMeasurable (c l) := hc l ▸ twoPointCost_stronglyMeasurable l
      have hind : iIndepFun c μ :=
        (tpMu_iIndepFun_coords h0 h1).comp (fun _ b => if b = true then a else 0)
          (fun _ => Measurable.ite (measurableSet_singleton true) measurable_const measurable_const)
      let 𝒢 := Filtration.natural c hcmeas
      have hle : ℱ k ≤ 𝒢 i := by
        change tpFilt a N k ≤ 𝒢 i
        rw [tpFilt, if_neg hpos.ne']
        change (⨆ l ∈ {l : ℕ | l ≤ k - 1}, MeasurableSpace.comap (ζ l) inferInstance) ≤ _
        refine iSup₂_le fun l hl => ?_
        have hl' : l ≤ k - 1 := hl
        let l' : Fin N := ⟨l, by omega⟩
        rw [← show c l' = ζ l from hc l']
        exact le_iSup₂ (f := fun t : Fin N => fun _ : t ≤ i =>
          MeasurableSpace.comap (c t) inferInstance) l' hl'
      have hcond := hind.condExp_natural_ae_eq_of_lt hcmeas (show i < j by
        change k - 1 < k; omega)
      have heq : c j = ζ k := hc j
      rw [heq] at hcond
      exact (condExp_condExp_of_le hle (𝒢.le i)).symm.trans
        ((condExp_congr_ae hcond).trans (Filter.EventuallyEq.of_eq (condExp_const (ℱ.le k) _)))
  · have hζ0 : ζ k = 0 := by funext ω; simp [ζ, twoPointCost, hk]
    simp [hζ0, hk, condExp_zero]
    rfl

/-- The independent two-point costs form an admissible model when their total
conditional mean is at most one. -/
noncomputable def twoPointModel {N : ℕ} {a p : ℝ} (ha : 0 < a) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hbudget : (N : ℝ) * (a * p) ≤ 1) : CostModel (Ω := (Fin N → Bool)) where
  μ := tpMu N p
  prob := tpMu_isProbability h0 h1
  ℱ := tpFiltration a N
  n := N
  ζ := twoPointCost a N
  ζ_nonneg := twoPointCost_nonneg ha.le N
  ζ_meas := twoPointCost_stronglyMeasurable_filt a N
  ζ_int k := by
    haveI := tpMu_isProbability (N := N) h0 h1
    refine ⟨(twoPointCost_stronglyMeasurable k).aestronglyMeasurable, hasFiniteIntegral_of_bounded (C := a) ?_⟩
    exact (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (twoPointCost_nonneg ha.le N k ω)]
        exact twoPointCost_le ha.le N k ω)
  budget := by
    have hall := ae_all_iff.mpr (fun j => tpMu_condExp_cost (N := N) h0 h1 a j)
    filter_upwards [hall] with ω hω
    calc
      _ = ∑ j ∈ Finset.range (N + 1), if j < N then a * p else 0 :=
        Finset.sum_congr rfl fun j _ => hω j
      _ = (N : ℝ) * (a * p) := by
        rw [Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
        rw [Finset.sum_congr rfl (fun j hj => if_pos (Finset.mem_range.mp hj)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := hbudget
  W_int lam hlam := tpMu_Wlam_integrable ha h0 h1 lam hlam

theorem twoPointModel_boundedBy {N : ℕ} {a p : ℝ} (ha : 0 < a) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hbudget : (N : ℝ) * (a * p) ≤ 1) :
    (twoPointModel ha h0 h1 hbudget).BoundedBy a :=
  fun k => ae_of_all _ (twoPointCost_le ha.le N k)

private def coinPattern {N : ℕ} (s : Finset (Fin N)) : Fin N → Bool :=
  fun i => decide (i ∈ s)

private theorem coinPattern_injective {N : ℕ} : Function.Injective (@coinPattern N) := by
  intro s t h
  ext i
  have hh := congrFun h i
  simpa [coinPattern] using hh

private theorem tpMu_false {p : ℝ} : twoPointMu p {false} = ENNReal.ofReal (1 - p) := by
  simp [twoPointMu]

private theorem tpMu_coinPattern {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (s : Finset (Fin N)) :
    tpMu N p {coinPattern s} =
      ENNReal.ofReal p ^ s.card * ENNReal.ofReal (1 - p) ^ (N - s.card) := by
  haveI : ∀ i : Fin N, IsProbabilityMeasure (twoPointMu p) := fun _ =>
    twoPointMu_isProbabilityMeasure h0 h1
  rw [← Set.univ_pi_singleton, tpMu, Measure.pi_pi]
  have hc : (Finset.univ.filter fun i : Fin N => i ∈ s) = s := by ext; simp
  have hout : (Finset.univ.filter fun i : Fin N => i ∉ s) = Finset.univ \ s := by
    ext i
    simp
  have hc' : (Finset.univ.filter fun i : Fin N => i ∉ s).card = N - s.card := by
    rw [hout, Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin N => i ∈ s)
    (fun i => twoPointMu p {coinPattern s i})]
  congr 1
  · calc
      _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => i ∈ s), ENNReal.ofReal p := by
        exact Finset.prod_congr rfl fun i hi => by
          have hm := (Finset.mem_filter.mp hi).2
          simp [coinPattern, hm, twoPointMu_true]
      _ = _ := by rw [Finset.prod_const, hc]
  · calc
      _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin N => i ∉ s), ENNReal.ofReal (1 - p) := by
        exact Finset.prod_congr rfl fun i hi => by
          have hm := (Finset.mem_filter.mp hi).2
          simp [coinPattern, hm, tpMu_false]
      _ = _ := by rw [Finset.prod_const, hc']

private theorem twoPointCost_sum_pattern {N : ℕ} (a : ℝ) (s : Finset (Fin N)) :
    Scost (twoPointCost a N) N (coinPattern s) = (s.card : ℝ) * a := by
  rw [Scost, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin N, if i ∈ s then a else 0 := Finset.sum_congr rfl fun i _ => by
      simp [twoPointCost, coinPattern, i.isLt]
    _ = ∑ i ∈ s, a := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A finite admissible two-point model gives the binomial mass as a lower
bound on the extremal tail whenever r equal costs cross the barrier. -/
theorem twoPoint_binomial_le_PstarAllC {N r : ℕ} {a p u : ℝ} (ha : 0 < a)
    (h0 : 0 ≤ p) (h1 : p ≤ 1) (hbudget : (N : ℝ) * (a * p) ≤ 1)
    (hu : 0 ≤ u) (hcross : u * (1 + a) < r * a) :
    ENNReal.ofReal ((N.choose r : ℝ) * p ^ r * (1 - p) ^ (N - r)) ≤
      PstarAllC.{0} a u := by
  let M := twoPointModel ha h0 h1 hbudget
  let T := (Finset.univ : Finset (Fin N)).powersetCard r
  let B (s : T) : Set (Fin N → Bool) := {coinPattern s.val}
  have hcard (s : T) : s.val.card = r := (Finset.mem_powersetCard.mp s.property).2
  have hdisj : Pairwise fun s t : T => Disjoint (B s) (B t) := by
    intro s t hst
    exact Set.disjoint_singleton.mpr fun h => hst (Subtype.ext (coinPattern_injective h))
  have hBi (s : T) : MeasurableSet (B s) := measurableSet_singleton _
  have hmass (s : T) : M.μ (B s) =
      ENNReal.ofReal p ^ r * ENNReal.ofReal (1 - p) ^ (N - r) := by
    change tpMu N p {coinPattern s.val} = _
    rw [tpMu_coinPattern h0 h1, hcard]
  have hcount : Fintype.card T = N.choose r := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hb : (⋃ s : T, B s) ⊆ M.tailEvent u := by
    intro ω hω
    obtain ⟨s, hs⟩ := mem_iUnion.mp hω
    have heq : ω = coinPattern s.val := hs
    subst ω
    refine ⟨N, le_rfl, ?_⟩
    have hj : Jmax (twoPointCost a N) N (coinPattern s.val) ≤ a :=
      Jmax_le_of_le (fun j _ => twoPointCost_le ha.le N j _) ha.le
    change u * (1 + Jmax (twoPointCost a N) N (coinPattern s.val)) <
      Scost (twoPointCost a N) N (coinPattern s.val)
    rw [twoPointCost_sum_pattern, hcard]
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hj 1) hu).trans_lt hcross
  calc
    _ = M.μ (⋃ s : T, B s) := by
      rw [measure_iUnion hdisj hBi]
      simp_rw [hmass]
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcount, nsmul_eq_mul,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (N.choose r : ℝ) * p ^ r),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_pow h0,
        ENNReal.ofReal_pow (sub_nonneg.mpr h1), ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ M.tail u := measure_mono hb
    _ ≤ @PstarC (Fin N → Bool) _ a u :=
      (le_iSup (fun _ : M.BoundedBy a => M.tail u) (twoPointModel_boundedBy ha h0 h1 hbudget)).trans
        (le_iSup (fun M : CostModel (Ω := Fin N → Bool) => ⨆ _ : M.BoundedBy a, M.tail u) M)
    _ ≤ _ := (le_iSup (fun m => @PstarC (Fin N → Bool) m a u) inferInstance).trans
      (le_iSup (fun Ω : Type => ⨆ m, @PstarC Ω m a u) (Fin N → Bool))

/-- The fixed-count binomial masses with success probability x/N converge
to the mass of the corresponding Poisson law. -/
theorem tendsto_binomial_mass_poisson (x : ℝ) (r : ℕ) :
    Tendsto (fun N : ℕ => (N.choose r : ℝ) * (x / N)^r * (1 - x / N)^(N - r))
      atTop (𝓝 (Real.exp (-x) * x^r / (r.factorial : ℝ))) := by
  let L (N : ℕ) := 1 - x / (N : ℝ)
  have hinv (t : ℝ) : Tendsto (fun N : ℕ => t / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop t
  have hprod : Tendsto (fun N : ℕ => ∏ i ∈ Finset.range r, (1 - (i : ℝ) / N))
      atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_finset_prod (Finset.range r) (fun i _ =>
      show Tendsto (fun N : ℕ => 1 - (i : ℝ) / N) atTop (𝓝 (1 : ℝ)) by
        simpa only [sub_zero] using (hinv (i : ℝ)).const_sub 1)
  have hr : Tendsto (fun N : ℕ => (N.choose r : ℝ) * (x / N)^r)
      atTop (𝓝 (x^r / (r.factorial : ℝ))) := by
    have h := hprod.const_mul (x^r / (r.factorial : ℝ))
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 r)] with N hN
    have hNr : r ≤ N := (le_max_right _ _).trans hN
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast (le_max_left 1 r).trans hN
    have hdesc : (N.descFactorial r : ℝ) = (r.factorial : ℝ) * (N.choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N r
    have hr' : (∏ i ∈ Finset.range r, (1 - (i : ℝ) / N)) =
        (N.descFactorial r : ℝ) / (N : ℝ)^r := by
      have hPow : ((N : ℝ)^r) = ∏ _i ∈ Finset.range r, (N : ℝ) := by simp
      rw [hPow, Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro i hi
      rw [Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hNr), sub_div, div_self hNpos.ne']
    rw [hr', hdesc, div_pow]
    field_simp [hNpos.ne', show (r.factorial : ℝ) ≠ 0 by positivity]
    ring
  have hL : Tendsto L atTop (𝓝 1) := by simpa only [sub_zero] using (hinv x).const_sub 1
  have hpow : Tendsto (fun N : ℕ => L N ^ N) atTop (𝓝 (Real.exp (-x))) := by
    simpa only [L, neg_div, sub_eq_add_neg] using tendsto_one_plus_div_pow_exp (-x)
  have ht : Tendsto (fun N : ℕ => L N ^ (N - r)) atTop (𝓝 (Real.exp (-x))) := by
    have hd := hpow.div (hL.pow r) (by simp : (1 : ℝ)^r ≠ 0)
    simp only [one_pow, div_one] at hd
    refine hd.congr' ?_
    filter_upwards [eventually_ge_atTop r, hL.eventually (Ioi_mem_nhds zero_lt_one)] with N hN hp
    have heq : L N ^ N = L N ^ (N - r) * L N ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hN]
    change L N ^ N / L N ^ r = L N ^ (N - r)
    rw [heq, mul_div_cancel_right₀ _ (pow_ne_zero _ hp.ne')]
  convert hr.mul ht using 1
  ring_nf

/-- The Poisson point mass in the two-point lower-bound lemma. -/
theorem twoPoint_poisson_le_PstarAllC {a u : ℝ} {r : ℕ} (ha : 0 < a) (hu : 0 ≤ u)
    (hcross : u * (1 + a) < r * a) :
    ENNReal.ofReal (Real.exp (-(1 / a)) * (1 / a)^r / (r.factorial : ℝ)) ≤ PstarAllC.{0} a u := by
  let x := 1 / a
  have hx : 0 < x := one_div_pos.mpr ha
  have hp : Tendsto (fun N : ℕ => x / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop x
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_binomial_mass_poisson x r))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hp.eventually (Iio_mem_nhds zero_lt_one)] with N hN hpN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  exact twoPoint_binomial_le_PstarAllC ha (div_nonneg hx.le hN'.le) hpN.le (by
    apply le_of_eq
    dsimp [x]
    field_simp [ha.ne', hN'.ne']
    ring) hu hcross

end TwoPoint

end WeightedBMO
