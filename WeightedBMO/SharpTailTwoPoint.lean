import WeightedBMO.SharpTailModels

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
open MeasureTheory Set Filter ProbabilityTheory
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

end TwoPoint

end WeightedBMO
