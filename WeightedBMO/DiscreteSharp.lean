import WeightedBMO.ConditionalBound
import WeightedBMO.DoobMaximal

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace WeightedBMO

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m}

private theorem measurable_stopped_grid {f : ℕ → Ω → ℝ} {R : Ω → ℕ}
    (hf : ∀ i, Measurable (f i)) (hR : IsStoppingTime ℱ R) :
    Measurable (fun ω => f (R ω) ω) := by
  apply measurable_of_Ioi
  intro a
  rw [show (fun ω => f (R ω) ω) ⁻¹' Ioi a =
    ⋃ i : ℕ, {ω | R ω = i} ∩ {ω | a < f i ω} by
      ext ω
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun h => ⟨_, rfl, h⟩, by rintro ⟨i, rfl, h⟩; exact h⟩]
  exact MeasurableSet.iUnion fun i => (ℱ.le i _ (hR.measurableSet_eq i)).inter
    (measurableSet_lt measurable_const (hf i))

omit [IsProbabilityMeasure μ] in
private theorem grid_lintegral_stopped_le {f : ℕ → Ω → ℝ≥0∞} {R : Ω → ℕ}
    (hR : IsStoppingTime ℱ R) {G : Set Ω} (hG : MeasurableSet[hR.measurableSpace] G)
    (h : ∀ i A, MeasurableSet[ℱ i] A →
      (∫⁻ ω in A, f i ω ∂μ) ≤ μ A) :
    (∫⁻ ω in G, f (R ω) ω ∂μ) ≤ μ G := by
  let A i := G ∩ {ω | R ω = i}
  have hm i : MeasurableSet[ℱ i] (A i) := by
    have he : A i = (G ∩ {ω | R ω ≤ i}) ∩ {ω | R ω = i} := by
      ext ω
      simp only [A, mem_inter_iff, mem_setOf_eq]
      exact ⟨fun ⟨hg, hr⟩ => ⟨⟨hg, hr.le⟩, hr⟩, fun hh => ⟨hh.1.1, hh.2⟩⟩
    rw [he]
    exact (hG i).inter (hR.measurableSet_eq i)
  have hd : Pairwise fun i j => Disjoint (A i) (A j) := fun i j hij =>
    Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  have hu : (⋃ i, A i) = G := by
    ext ω
    simp only [A, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    exact ⟨fun ⟨_, hg, _⟩ => hg, fun hg => ⟨R ω, hg, rfl⟩⟩
  rw [← hu, lintegral_iUnion (fun i => ℱ.le i _ (hm i)) hd, measure_iUnion hd
    (fun i => ℱ.le i _ (hm i))]
  apply ENNReal.tsum_le_tsum
  intro i
  refine (lintegral_congr_ae ((ae_restrict_iff' (ℱ.le i _ (hm i))).mpr ?_)).le.trans (h i _ (hm i))
  exact ae_of_all μ fun ω hw => congrArg (fun j => f j ω) hw.2

private theorem normalized_grid_test {f w : ℕ → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hi : ∀ i, Integrable (f i) μ)
    (hn : ∀ i ω, 0 ≤ f i ω) (hw : ∀ i, Measurable[ℱ i] (w i))
    (hp : ∀ i ω, 0 < w i ω) (hdom : ∀ i, μ[f i|ℱ i] ≤ᵐ[μ] w i)
    {R : Ω → ℕ} (hR : IsStoppingTime ℱ R) {G : Set Ω}
    (hG : MeasurableSet[hR.measurableSpace] G) :
    (∫⁻ ω in G, ENNReal.ofReal (f (R ω) ω / w (R ω) ω) ∂μ) ≤ μ G := by
  apply grid_lintegral_stopped_le (f := fun i ω => ENNReal.ofReal (f i ω / w i ω)) hR hG
  intro i A hA
  have hbound : eLpNorm (fun ω => (μ[f i|ℱ i]) ω / w i ω) ⊤ μ ≤ ENNReal.ofReal 1 := by
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hdom i, condExp_nonneg (m := ℱ i) (ae_of_all μ (hn i))] with ω hω h0
    rw [Real.enorm_of_nonneg (div_nonneg h0 (hp i ω).le)]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (hp i ω)).mpr hω)
  simpa only [ENNReal.ofReal_one, one_mul] using
    (@weighted_condExp_iff_event_tests Ω m (ℱ i) (ℱ.le i) μ _ _ _
      (hf i) (hi i) (hn i) (hw i) (hp i) 1).mp hbound A hA

private theorem grid_triangle_test {f g w z : ℕ → Ω → ℝ}
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (hfi : ∀ i, Integrable (f i) μ) (hgi : ∀ i, Integrable (g i) μ)
    (hf0 : ∀ i ω, 0 ≤ f i ω) (hg0 : ∀ i ω, 0 ≤ g i ω)
    (hw : ∀ i, Measurable[ℱ i] (w i)) (hz : ∀ i, Measurable[ℱ i] (z i))
    (hw0 : ∀ i ω, 0 < w i ω) (hz0 : ∀ i ω, 0 < z i ω)
    (hfw : ∀ i, μ[f i|ℱ i] ≤ᵐ[μ] w i) (hgz : ∀ i, μ[g i|ℱ i] ≤ᵐ[μ] z i)
    {R Q : Ω → ℕ} (hR : IsStoppingTime ℱ R) (hQ : IsStoppingTime ℱ Q)
    {G : Set Ω} (hGR : MeasurableSet[hR.measurableSpace] G)
    (hGQ : MeasurableSet[hQ.measurableSpace] G)
    {J W : Ω → ℝ} (hJ : ∀ ω, J ω ≤ f (R ω) ω + g (Q ω) ω)
    (hW : ∀ ω, w (R ω) ω ≤ W ω) (hZ : ∀ ω, z (Q ω) ω ≤ W ω) :
    (∫⁻ ω in G, ENNReal.ofReal (J ω / W ω) ∂μ) ≤ ENNReal.ofReal 2 * μ G := by
  let F ω := ENNReal.ofReal (f (R ω) ω / w (R ω) ω)
  let B ω := ENNReal.ofReal (g (Q ω) ω / z (Q ω) ω)
  have hmF : Measurable F := (measurable_stopped_grid
    (fun i => (hf i).div ((hw i).mono (ℱ.le i) le_rfl)) hR).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω in G, (F ω + B ω) ∂μ := by
      apply lintegral_mono
      intro ω
      change _ ≤ ENNReal.ofReal (f (R ω) ω / w (R ω) ω) +
        ENNReal.ofReal (g (Q ω) ω / z (Q ω) ω)
      rw [← ENNReal.ofReal_add (div_nonneg (hf0 _ _) (hw0 _ _).le)
        (div_nonneg (hg0 _ _) (hz0 _ _).le)]
      apply ENNReal.ofReal_le_ofReal
      exact ((div_le_div_of_nonneg_right (hJ ω) ((hw0 _ _).le.trans (hW ω))).trans_eq
        (add_div _ _ _)).trans (add_le_add
          (div_le_div_of_nonneg_left (hf0 _ _) (hw0 _ _) (hW ω))
          (div_le_div_of_nonneg_left (hg0 _ _) (hz0 _ _) (hZ ω)))
    _ = (∫⁻ ω in G, F ω ∂μ) + ∫⁻ ω in G, B ω ∂μ := lintegral_add_left hmF _
    _ ≤ μ G + μ G := add_le_add
      (normalized_grid_test hf hfi hf0 hw hw0 hfw hR hGR)
      (normalized_grid_test hg hgi hg0 hz hz0 hgz hQ hGQ)
    _ = _ := by rw [← two_mul]; norm_num

section DiscreteSharp

variable {E : Type*} [PseudoMetricSpace E]

private def discreteSharpFiltration (ℱ : Filtration ℕ m) : Filtration ℕ m :=
  ⟨fun k => ℱ (max 1 k), fun _ _ hij => ℱ.mono (max_le_max_left _ hij), fun _ => ℱ.le _⟩

/-- The left oscillation, with the value at index 1 also used at index 0. -/
noncomputable def discreteSharpLeft (μ : Measure Ω) (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → E) (n k : ℕ) (ω : Ω) : ℝ :=
  max 0 ((μ[fun ω => dist (X n ω) (X (max 1 k - 1) ω)|ℱ (max 1 k)]) ω)

/-- The current oscillation, with the value at index 1 also used at index 0. -/
noncomputable def discreteSharpRight (μ : Measure Ω) (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → E) (n k : ℕ) (ω : Ω) : ℝ :=
  max 0 ((μ[fun ω => dist (X n ω) (X (max 1 k) ω)|ℱ (max 1 k)]) ω)

/-- The running sharp weight over times 1 through k, with H₀ = 0. -/
noncomputable def discreteSharpWeight (μ : Measure Ω) (ℱ : Filtration ℕ m)
    (X : ℕ → Ω → E) (n k : ℕ) (ω : Ω) : ℝ :=
  if k = 0 then 0 else
    gridMax (fun j => max (discreteSharpLeft μ ℱ X n j ω) (discreteSharpRight μ ℱ X n j ω)) 1 k

private theorem gridMax_zero_eq_one {f : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h0 : f 0 ≤ f 1) : gridMax f 0 n = gridMax f 1 n := by
  apply le_antisymm
  · apply gridMax_le (le_gridMax hn le_rfl)
    intro k _ hk
    cases k with
    | zero => exact h0.trans (le_gridMax le_rfl hn)
    | succ k => exact le_gridMax (Nat.succ_le_succ (Nat.zero_le k)) hk
  · exact gridMax_le (le_gridMax (Nat.zero_le n) le_rfl)
      (fun k _ hk => le_gridMax (Nat.zero_le k) hk)

omit [IsProbabilityMeasure μ] in
private theorem discreteSharpLeft_measurable (X : ℕ → Ω → E) (n k : ℕ) :
    Measurable[discreteSharpFiltration ℱ k] (discreteSharpLeft μ ℱ X n k) :=
  measurable_const.max stronglyMeasurable_condExp.measurable

omit [IsProbabilityMeasure μ] in
private theorem discreteSharpRight_measurable (X : ℕ → Ω → E) (n k : ℕ) :
    Measurable[discreteSharpFiltration ℱ k] (discreteSharpRight μ ℱ X n k) :=
  measurable_const.max stronglyMeasurable_condExp.measurable

omit [IsProbabilityMeasure μ] in
private theorem discreteSharp_left_right_zero (X : ℕ → Ω → E) (n : ℕ) :
    discreteSharpLeft μ ℱ X n 0 = discreteSharpLeft μ ℱ X n 1 ∧
    discreteSharpRight μ ℱ X n 0 = discreteSharpRight μ ℱ X n 1 := by
  exact ⟨rfl, rfl⟩

private theorem normalized_grid_moment {Z : Ω → ℝ} (hm : Measurable Z) (hz : ∀ ω, 0 ≤ Z ω)
    (htail : ∀ a b : ℝ, 0 < a → 0 < b →
      μ {ω | a + b < Z ω} ≤ ENNReal.ofReal (2 / b) * μ {ω | a < Z ω})
    {p : ℝ} (hp : 0 < p) :
    eLpNorm Z (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (2 * goodLambdaConstant p) := by
  have hpne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hone : eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) μ = 1 := by
    rw [eLpNorm_const' (1 : ℝ) hpne ENNReal.ofReal_ne_top, measure_univ]
    simp
  have h := goodLambda_eLpNorm_le μ measurable_const (hm.div_const 2)
    (fun _ => zero_le_one) (fun ω => div_nonneg (hz ω) (by norm_num)) hp
  have bound := h fun a b θ ha hb hθ _ => by
    by_cases ht : θ * b < 1
    · simpa [ht] using (show μ {ω | a + b < Z ω / 2} ≤
          ENNReal.ofReal θ * μ {ω | a < Z ω / 2} + μ univ from
        (measure_mono (subset_univ _)).trans le_add_self)
    have hb' : 2 / (b * 2) ≤ θ := by
      rw [show (2 : ℝ) / (b * 2) = 1 / b by field_simp; ring]
      exact (div_le_iff₀ hb).mpr (le_of_not_gt ht)
    have heq : {ω | a + b < Z ω / 2} = {ω | a * 2 + b * 2 < Z ω} := by
      ext ω
      simp only [mem_setOf_eq, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2), add_mul]
    have heq' : {ω | a < Z ω / 2} = {ω | a * 2 < Z ω} :=
      Set.ext fun _ => lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)
    rw [heq, heq']
    exact (htail _ _ (by positivity) (by positivity)).trans
      ((mul_le_mul_right' (ENNReal.ofReal_le_ofReal hb') _).trans le_self_add)
  have heq : (fun ω => Z ω / 2) = (2⁻¹ : ℝ) • Z := by ext ω; simp [div_eq_mul_inv, mul_comm]
  rw [hone, mul_one, heq, eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : 0 ≤ (2⁻¹ : ℝ))]
    at bound
  have result := mul_le_mul_left' bound (ENNReal.ofReal 2)
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at result

/-- The revised discrete normalized moment and exponential inequalities.
The distance functions are supplied in the measurable and integrable forms
used by conditional expectation. -/
theorem discreteSharp_normalized (X : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ i, Measurable[ℱ i] (fun ω => dist (X 0 ω) (X i ω)))
    (hm : ∀ i, Measurable (fun ω => dist (X n ω) (X i ω)))
    (hi : ∀ i, Integrable (fun ω => dist (X n ω) (X i ω)) μ)
    {ε : ℝ} (he : 0 < ε) :
    let Z ω := gridMax (fun k => dist (X 0 ω) (X k ω) /
      (ε + discreteSharpWeight μ ℱ X n k ω)) 1 n
    (∀ p : ℝ, 0 < p → eLpNorm Z (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * goodLambdaConstant p)) ∧
    (∀ rate : ℝ, rate * 2 < Real.exp (-1) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * Z ω)) ∂μ) ≤
        ENNReal.ofReal (jnExponentialBound (Real.exp 1 * (max rate 0 * 2)))) := by
  let v i ω := dist (X 0 ω) (X i ω)
  let a := discreteSharpLeft μ ℱ X n
  let b := discreteSharpRight μ ℱ X n
  let f i ω := dist (X n ω) (X (max 1 i - 1) ω)
  let g i ω := dist (X n ω) (X (max 1 i) ω)
  let 𝒢 := discreteSharpFiltration ℱ
  let H k ω := gridMax (fun j => max (a j ω) (b j ω)) 0 k
  let w k ω := ε + H k ω
  have ha i : Measurable[𝒢 i] (a i) := discreteSharpLeft_measurable X n i
  have hb i : Measurable[𝒢 i] (b i) := discreteSharpRight_measurable X n i
  have hw i : Measurable[𝒢 i] (w i) := measurable_const.add
    (@measurable_gridMax Ω (𝒢 i) _ i (fun j hj => ((ha j).max (hb j)).mono (𝒢.mono hj) le_rfl))
  have hmono ω : Monotone fun k => w k ω := by
    intro i j hij
    apply add_le_add_left
    exact gridMax_le (le_gridMax (f := fun k => max (a k ω) (b k ω)) (Nat.zero_le _) hij)
      (fun k hk hki => le_gridMax (f := fun k => max (a k ω) (b k ω)) hk (hki.trans hij))
  have hfa i ω : a i ω ≤ H i ω := (le_max_left _ _).trans (le_gridMax (f := fun k => max (a k ω) (b k ω)) (Nat.zero_le _) le_rfl)
  have hgb i ω : b i ω ≤ H i ω := (le_max_right _ _).trans (le_gridMax (f := fun k => max (a k ω) (b k ω)) (Nat.zero_le _) le_rfl)
  have ht0 i ω : 0 < w i ω := add_pos_of_pos_of_nonneg he ((le_max_left 0 _ : 0 ≤ a i ω).trans (hfa i ω))
  have htest (S U : Ω → ℕ) (hS : IsStoppingTime 𝒢 S) (hU : IsStoppingTime 𝒢 U)
      (hSU : ∀ ω, S ω ≤ U ω) {G : Set Ω} (hG : MeasurableSet[hS.measurableSpace] G) :
      (∫⁻ ω in G, ENNReal.ofReal (|v (U ω) ω - v (S ω - 1) ω| / w (U ω) ω) ∂μ) ≤
        ENNReal.ofReal 2 * μ G := by
    apply grid_triangle_test (ℱ := 𝒢) (f := f) (g := g) (w := w) (z := w)
      (fun _ => hm _) (fun _ => hm _) (fun _ => hi _) (fun _ => hi _)
      (fun _ _ => dist_nonneg) (fun _ _ => dist_nonneg) hw hw ht0 ht0 _ _
      hS hU hG (hS.measurableSpace_mono hU hSU _ hG) _ (fun ω => hmono ω (hSU ω)) (fun _ => le_rfl)
    · intro i
      exact ae_of_all μ fun ω => (le_max_right 0 _).trans ((hfa i ω).trans (le_add_of_nonneg_left he.le))
    · intro i
      exact ae_of_all μ fun ω => (le_max_right 0 _).trans ((hgb i ω).trans (le_add_of_nonneg_left he.le))
    · intro ω
      have hSidx : max 1 (S ω) - 1 = S ω - 1 := by omega
      by_cases hU0 : U ω = 0
      · have hS0 : S ω = 0 := Nat.eq_zero_of_le_zero (hU0 ▸ hSU ω)
        simp only [hU0, hS0, Nat.zero_sub, sub_self, abs_zero]
        exact add_nonneg dist_nonneg dist_nonneg
      · have hUidx : max 1 (U ω) = U ω := max_eq_right (by omega)
        have h1 : |v (U ω) ω - v (S ω - 1) ω| ≤ dist (X (U ω) ω) (X (S ω - 1) ω) := by
          simpa only [v, dist_comm (X (U ω) ω) (X 0 ω), dist_comm (X (S ω - 1) ω) (X 0 ω)] using
            abs_dist_sub_le (X (U ω) ω) (X (S ω - 1) ω) (X 0 ω)
        exact h1.trans (by
          dsimp [f, g]
          rw [hSidx, hUidx, add_comm, dist_comm (X n ω) (X (U ω) ω)]
          exact dist_triangle _ _ _)
  obtain ⟨hZm, hZ0, hZtail⟩ := grid_normalized_tail μ 𝒢 n v w
    (fun i => (hv i).mono (ℱ.mono (le_max_right _ _)) le_rfl) hw
    (fun ω => dist_self _) hmono ht0
    (fun S U hS hU hSU _ G hG => htest S U hS hU hSU hG)
  have hH k ω (hk : k ≠ 0) : H k ω = discreteSharpWeight μ ℱ X n k ω := by
    rw [discreteSharpWeight, if_neg hk]
    apply gridMax_zero_eq_one (by omega)
    dsimp [a, b]
    rw [(discreteSharp_left_right_zero (μ := μ) (ℱ := ℱ) X n).1,
      (discreteSharp_left_right_zero (μ := μ) (ℱ := ℱ) X n).2]
  have hZ ω : gridMax (fun i => |v i ω| / w i ω) 0 n =
      gridMax (fun i => dist (X 0 ω) (X i ω) / (ε + discreteSharpWeight μ ℱ X n i ω)) 1 n := by
    rw [gridMax_zero_eq_one hn (by
      simp only [v, dist_self, abs_zero, zero_div]
      exact div_nonneg (abs_nonneg _) (ht0 1 ω).le)]
    apply le_antisymm
    · apply gridMax_le
      · simpa only [w, hH n ω (by omega), v, abs_of_nonneg dist_nonneg] using
          (le_gridMax hn le_rfl (f := fun i => dist (X 0 ω) (X i ω) /
            (ε + discreteSharpWeight μ ℱ X n i ω)))
      · intro k hk hkn
        simpa only [w, hH k ω (by omega), v, abs_of_nonneg dist_nonneg] using
          (le_gridMax hk hkn (f := fun i => dist (X 0 ω) (X i ω) /
            (ε + discreteSharpWeight μ ℱ X n i ω)))
    · apply gridMax_le
      · simpa only [w, hH n ω (by omega), v, abs_of_nonneg dist_nonneg] using
          (le_gridMax hn le_rfl (f := fun i => |v i ω| / w i ω))
      · intro k hk hkn
        simpa only [w, hH k ω (by omega), v, abs_of_nonneg dist_nonneg] using
          (le_gridMax hk hkn (f := fun i => |v i ω| / w i ω))
  simp only [hZ] at hZm hZ0 hZtail
  refine ⟨fun p hp => normalized_grid_moment hZm hZ0 hZtail hp, fun rate hrate => ?_⟩
  simpa only [measure_univ, mul_one] using
    exponential_of_normalized_tail μ hZm hZ0 (by norm_num : (0 : ℝ) ≤ 2) hrate hZtail

end DiscreteSharp

section DiscreteSharpBounds

variable {E : Type*} [PseudoMetricSpace E]

private theorem gridMax_div_two (f : ℕ → ℝ) (n : ℕ) :
    gridMax (fun i => f i / 2) 0 n = gridMax f 0 n / 2 := by
  apply le_antisymm
  · apply gridMax_le
    · exact div_le_div_of_nonneg_right (le_gridMax (Nat.zero_le n) le_rfl) (by norm_num)
    · intro k hk hkn
      exact div_le_div_of_nonneg_right (le_gridMax hk hkn) (by norm_num)
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    apply gridMax_le
    · exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp
        (le_gridMax (f := fun i => f i / 2) (Nat.zero_le n) le_rfl)
    · intro k hk hkn
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp
        (le_gridMax (f := fun i => f i / 2) hk hkn)

/-- The discrete upper maximal inequality, with the maximum of the left
oscillations alone on the right-hand side. -/
theorem discreteSharp_upper (X : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ i, Measurable[ℱ i] (fun ω => dist (X 0 ω) (X i ω)))
    (hm : ∀ i, Measurable (fun ω => dist (X n ω) (X i ω)))
    (hi : ∀ i, Integrable (fun ω => dist (X n ω) (X i ω)) μ)
    {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun ω => gridMax (fun k => dist (X 0 ω) (X k ω)) 0 n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * goodLambdaConstant p) *
        eLpNorm (fun ω => gridMax (fun k => discreteSharpLeft μ ℱ X n k ω) 1 n)
          (ENNReal.ofReal p) μ := by
  let v i ω := dist (X 0 ω) (X i ω)
  let a := discreteSharpLeft μ ℱ X n
  let Y ω := gridMax (fun k => v k ω) 0 n
  let K ω := gridMax (fun k => a k ω) 0 n
  let 𝒢 := discreteSharpFiltration ℱ
  have hk0 ω : 0 ≤ K ω := (le_max_left 0 _ : 0 ≤ a n ω).trans
    (le_gridMax (f := fun k => a k ω) (Nat.zero_le n) le_rfl)
  have ha i : Measurable[𝒢 i] (a i) := discreteSharpLeft_measurable X n i
  have hK : Measurable K := measurable_gridMax n fun i _ => (ha i).mono (𝒢.le i) le_rfl
  have hK_eq ω : K ω = gridMax (fun k => a k ω) 1 n :=
    gridMax_zero_eq_one hn (congrFun (discreteSharp_left_right_zero (μ := μ) (ℱ := ℱ) X n).1 ω).le
  have htarget : eLpNorm Y (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * goodLambdaConstant p) * eLpNorm K (ENNReal.ofReal p) μ := by
    refine eLpNorm_le_of_le_add_const μ hp (C := ENNReal.ofReal (2 * goodLambdaConstant p))
      ?_ ENNReal.ofReal_ne_top hK hk0 ?_
    · exact ENNReal.ofReal_pos.mpr (by unfold goodLambdaConstant; positivity)
    · intro ε hε
      let f i ω := dist (X n ω) (X (max 1 i - 1) ω)
      let w i ω := ε + a i ω
      let v2 i ω := v i ω / 2
      let Z ω := gridMax (fun i => |v2 i ω|) 0 n
      have hw i : Measurable[𝒢 i] (w i) := measurable_const.add (ha i)
      have hw0 i ω : 0 < w i ω := add_pos_of_pos_of_nonneg hε (le_max_left 0 _)
      have hv2 i : Measurable[𝒢 i] (v2 i) :=
        ((hv i).mono (ℱ.mono (le_max_right _ _)) le_rfl).div_const _
      have hwa i : μ[f i|𝒢 i] ≤ᵐ[μ] w i := ae_of_all μ fun ω =>
        (le_max_right 0 _).trans (le_add_of_nonneg_left hε.le)
      have hest := grid_maximal_eLpNorm_le μ 𝒢 n v2 (fun _ _ => 1)
        (fun _ _ ω => ε + K ω) (X := fun ω => ε + K ω) (Y := Z)
        (measurable_const.add hK) (measurable_gridMax n fun i _ =>
          (continuous_abs.measurable.comp (hv2 i)).mono (𝒢.le i) le_rfl)
        (fun ω => add_nonneg hε.le (hk0 ω))
        (fun ω => (abs_nonneg _).trans
          (le_gridMax (f := fun i => |v2 i ω|) (Nat.zero_le n) le_rfl))
        (fun ω => by simp [v2, v]) (fun _ _ _ _ => le_rfl) (fun _ _ => zero_lt_one)
        (fun t i => measurableSet_lt measurable_const (continuous_abs.measurable.comp (hv2 i)))
        (fun t ω => by simp [Z, lt_gridMax_zero])
        (fun _ _ ω _ _ => ⟨add_pos_of_pos_of_nonneg hε (hk0 ω), by rw [mul_one]⟩) ?_ hp
      · have hZ : Z = (2⁻¹ : ℝ) • Y := by
          funext ω
          change gridMax (fun i => |v i ω / 2|) 0 n = (2⁻¹ : ℝ) * Y ω
          have habs (i : ℕ) : |v i ω / 2| = v i ω / 2 :=
            abs_of_nonneg (div_nonneg dist_nonneg (by norm_num))
          simp_rw [habs, gridMax_div_two]
          change Y ω / 2 = 2⁻¹ * Y ω
          ring
        rw [hZ, eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)] at hest
        have hscaled := mul_le_mul_left' hest (ENNReal.ofReal 2)
        rwa [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.ofReal_one, one_mul,
          ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hscaled
      · intro S U hS hU hSU hUn G hG
        let Q ω := min (U ω + 1) n
        have hQ : IsStoppingTime 𝒢 Q := hU.add_const_nat.min_const n
        have hSQ ω : S ω ≤ Q ω := le_min ((hSU ω).trans (Nat.le_succ _)) ((hSU ω).trans (hUn ω))
        have hdom k ω (hk : k ≤ n) : w k ω ≤ ε + K ω :=
          add_le_add_left (le_gridMax (f := fun k => a k ω) (Nat.zero_le _) hk) ε
        have hjump ω : |v (U ω) ω - v (S ω - 1) ω| ≤ f (S ω) ω + f (Q ω) ω := by
          have hSidx : max 1 (S ω) - 1 = S ω - 1 := by omega
          have hd : |v (U ω) ω - v (S ω - 1) ω| ≤ dist (X (U ω) ω) (X (S ω - 1) ω) := by
            simpa only [v, dist_comm (X (U ω) ω) (X 0 ω), dist_comm (X (S ω - 1) ω) (X 0 ω)] using
              abs_dist_sub_le (X (U ω) ω) (X (S ω - 1) ω) (X 0 ω)
          apply hd.trans
          rcases (hUn ω).eq_or_lt with hEq | hlt
          · dsimp [f]
            rw [hEq, hSidx]
            exact le_add_of_nonneg_right dist_nonneg
          · have hidx : max 1 (Q ω) - 1 = U ω := by dsimp [Q]; omega
            dsimp [f]
            rw [hSidx, hidx, add_comm, dist_comm (X n ω) (X (U ω) ω)]
            exact dist_triangle _ _ _
        have htest := grid_triangle_test (ℱ := 𝒢) (f := f) (g := f) (w := w) (z := w)
          (fun _ => hm _) (fun _ => hm _) (fun _ => hi _) (fun _ => hi _)
          (fun _ _ => dist_nonneg) (fun _ _ => dist_nonneg) hw hw hw0 hw0 hwa hwa
          hS hQ hG (hS.measurableSpace_mono hQ hSQ _ hG) hjump
          (fun ω => hdom _ _ ((hSU ω).trans (hUn ω))) (fun ω => hdom _ _ (min_le_right _ _))
        change (∫⁻ ω in G, ENNReal.ofReal (|v (U ω) ω / 2 - v (S ω - 1) ω / 2| /
          (ε + K ω)) ∂μ) ≤ μ G
        simp_rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          show ∀ x y : ℝ, x / 2 / y = 2⁻¹ * (x / y) by intro x y; ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact (mul_le_mul_left' htest _).trans_eq (by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
            show (2⁻¹ : ℝ) * 2 = 1 by norm_num, ENNReal.ofReal_one, one_mul])
  rw [funext hK_eq] at htarget
  exact htarget

end DiscreteSharpBounds

/-- The reverse discrete sharp maximal inequality, equation (1.14). -/
theorem discreteSharp_reverse {E : Type*} [PseudoMetricSpace E] (X : ℕ → Ω → E)
    {n : ℕ} (hn : 1 ≤ n)
    (hv : ∀ i, Measurable[ℱ i] (fun ω => dist (X 0 ω) (X i ω)))
    (hi : ∀ i, Integrable (fun ω => dist (X n ω) (X i ω)) μ)
    (hD : Integrable (fun ω => gridMax (fun k => dist (X 0 ω) (X k ω)) 0 n) μ)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (discreteSharpWeight μ ℱ X n n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 * p - 1) / (p - 1)) *
        eLpNorm (fun ω => gridMax (fun k => dist (X 0 ω) (X k ω)) 0 n) (ENNReal.ofReal p) μ := by
  let v i ω := dist (X 0 ω) (X i ω)
  let D ω := gridMax (fun k => v k ω) 0 n
  let 𝒢 := discreteSharpFiltration ℱ
  let N j ω := max 0 ((μ[D|𝒢 j]) ω)
  have hvD i (hin : i ≤ n) ω : v i ω ≤ D ω :=
    le_gridMax (f := fun k => v k ω) (Nat.zero_le i) hin
  have hD0 ω : 0 ≤ D ω := dist_nonneg.trans (hvD n le_rfl ω)
  have hDm : Measurable[𝒢 n] D := @measurable_gridMax Ω (𝒢 n) _ n fun i hin =>
    (hv i).mono (ℱ.mono (hin.trans (le_max_right _ _))) le_rfl
  have hNm j : Measurable[𝒢 j] (N j) :=
    measurable_const.max stronglyMeasurable_condExp.measurable
  have hN0 : 0 ≤ N := fun _ _ => le_max_left _ _
  have hNae j : N j =ᵐ[μ] μ[D|𝒢 j] := (condExp_nonneg (m := 𝒢 j) (ae_of_all μ hD0)).mono
    (fun _ hx => max_eq_right hx)
  have hmart : Martingale N 𝒢 μ := by
    refine ⟨fun j => (hNm j).stronglyMeasurable, fun i j hij => ?_⟩
    exact (condExp_congr_ae (hNae j)).trans
      (((martingale_condExp D 𝒢 μ).condExp_ae_eq hij).trans (hNae i).symm)
  have hterm : N n =ᵐ[μ] D :=
    (hNae n).trans (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (𝒢.le n) hDm.stronglyMeasurable hD))
  have hosc j i (hij : i ≤ max 1 j) (hin : i ≤ n) :
      (fun ω => max 0 ((μ[fun x => dist (X n x) (X i x)|𝒢 j]) ω)) ≤ᵐ[μ]
        (fun ω => D ω + N j ω) := by
    have hvm : Measurable[𝒢 j] (v i) := (hv i).mono (ℱ.mono hij) le_rfl
    have hvi : Integrable (v i) μ :=
      hD.mono' ((hvm.mono (𝒢.le j) le_rfl).aestronglyMeasurable)
        (ae_of_all μ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
          exact hvD i hin ω)
    have htriangle ω : dist (X n ω) (X i ω) ≤ (D + v i) ω := by
      have h := dist_triangle (X n ω) (X 0 ω) (X i ω)
      rw [dist_comm (X n ω) (X 0 ω)] at h
      exact h.trans (add_le_add_right (hvD n le_rfl ω) _)
    have hce := condExp_mono (m := 𝒢 j) (hi i) (hD.add hvi) (ae_of_all μ htriangle)
    have hself := condExp_of_stronglyMeasurable (𝒢.le j) hvm.stronglyMeasurable hvi
    filter_upwards [hce, condExp_add hD hvi (𝒢 j), hNae j] with ω hce hadd hN
    rw [hadd, Pi.add_apply, hself, ← hN] at hce
    exact max_le (add_nonneg (hD0 ω) (hN0 j ω))
      (hce.trans (by rw [add_comm]; exact add_le_add_right (hvD i hin ω) _))
  have hdom j (hj : j ≤ n) : (fun ω =>
      max (discreteSharpLeft μ ℱ X n j ω) (discreteSharpRight μ ℱ X n j ω)) ≤ᵐ[μ]
        (fun ω => D ω + N j ω) := by
    filter_upwards [hosc j (max 1 j - 1) (by omega) (by omega),
      hosc j (max 1 j) le_rfl (max_le hn hj)] with ω hl hr
    exact max_le hl hr
  have hd : ∀ᵐ ω ∂μ, ∀ j ≤ n,
      max (discreteSharpLeft μ ℱ X n j ω) (discreteSharpRight μ ℱ X n j ω) ≤ D ω + N j ω := by
    rw [ae_all_iff]
    exact fun j => by
      by_cases hj : j ≤ n
      · exact (hdom j hj).mono (fun _ hh _ => hh)
      · exact ae_of_all μ fun _ h => (hj h).elim
  have hcomp : ∀ᵐ ω ∂μ, ‖discreteSharpWeight μ ℱ X n n ω‖ ≤ D ω + subMax N n ω := by
    filter_upwards [hd] with ω hω
    rw [Real.norm_eq_abs, discreteSharpWeight, if_neg (by omega : n ≠ 0),
      abs_of_nonneg ((le_max_left 0 _ : 0 ≤ discreteSharpLeft μ ℱ X n n ω).trans
        ((le_max_left _ _).trans (le_gridMax (f := fun j =>
          max (discreteSharpLeft μ ℱ X n j ω) (discreteSharpRight μ ℱ X n j ω)) hn le_rfl)))]
    have hmax j (hj : j ≤ n) : N j ω ≤ subMax N n ω :=
      Finset.le_sup' (f := fun k => N k ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have hle j (hj : j ≤ n) :=
      (hω j hj).trans (add_le_add_left (hmax j hj) (D ω))
    exact gridMax_le (hle n le_rfl) fun j _ hj => hle j hj
  have hdoob := martingale_eLpNorm_maximal_le hmart hN0 hp n
  rw [eLpNorm_congr_ae hterm] at hdoob
  have hmaxm := measurable_subMax (fun j => (hNm j).mono (𝒢.le j) le_rfl) n
  exact eLpNorm_le_of_add_doob hp hD.aestronglyMeasurable hmaxm.aestronglyMeasurable hcomp hdoob

/-- The discrete sharp-weight theorem for adapted processes with a measurable
distance and integrable distances to a reference point. -/
theorem discreteSharp {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    (X : ℕ → Ω → E) {n : ℕ} (hn : 1 ≤ n)
    (hd : Measurable (fun z : E × E => dist z.1 z.2))
    (hX : ∀ k, Measurable[ℱ k] (X k)) (x₀ : E)
    (hi : ∀ k, Integrable (fun ω => dist (X k ω) x₀) μ) :
    let D ω := gridMax (fun k => dist (X 0 ω) (X k ω)) 0 n
    let A ω := gridMax (fun k => discreteSharpLeft μ ℱ X n k ω) 1 n
    let H := discreteSharpWeight μ ℱ X n
    let Z (ε : ℝ) ω := gridMax (fun k => dist (X 0 ω) (X k ω) / (ε + H k ω)) 1 n
    (∀ p : ℝ, 0 < p → eLpNorm D (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * goodLambdaConstant p) * eLpNorm A (ENNReal.ofReal p) μ) ∧
    (∀ ε p : ℝ, 0 < ε → 0 < p → eLpNorm (Z ε) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * goodLambdaConstant p)) ∧
    (∀ ε rate : ℝ, 0 < ε → rate * 2 < Real.exp (-1) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * Z ε ω)) ∂μ) ≤
        ENNReal.ofReal (jnExponentialBound (Real.exp 1 * (max rate 0 * 2)))) ∧
    (∀ p : ℝ, 1 < p → eLpNorm (H n) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 * p - 1) / (p - 1)) * eLpNorm D (ENNReal.ofReal p) μ) := by
  have hm i j : Measurable (fun ω => dist (X i ω) (X j ω)) :=
    hd.comp (((hX i).mono (ℱ.le i) le_rfl).prodMk ((hX j).mono (ℱ.le j) le_rfl))
  have hv i : Measurable[ℱ i] (fun ω => dist (X 0 ω) (X i ω)) :=
    hd.comp (((hX 0).mono (ℱ.mono (Nat.zero_le i)) le_rfl).prodMk (hX i))
  have hI i j : Integrable (fun ω => dist (X i ω) (X j ω)) μ := by
    refine ((hi i).add (hi j)).mono' (hm i j).aestronglyMeasurable (ae_of_all μ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    simpa only [Pi.add_apply, dist_comm x₀ (X j ω)] using dist_triangle (X i ω) x₀ (X j ω)
  have hDm : Measurable (fun ω => gridMax (fun k => dist (X 0 ω) (X k ω)) 0 n) :=
    measurable_gridMax n fun i _ => hm 0 i
  have hD : Integrable (fun ω => gridMax (fun k => dist (X 0 ω) (X k ω)) 0 n) μ := by
    have hi' : Integrable (fun ω => ∑ j ∈ Finset.range (n + 1), dist (X 0 ω) (X j ω)) μ :=
      integrable_finset_sum _ (fun j _ => hI 0 j)
    refine hi'.mono' hDm.aestronglyMeasurable (ae_of_all μ fun ω => ?_)
    have hpoint j (hj : j ≤ n) :
        dist (X 0 ω) (X j ω) ≤ ∑ j ∈ Finset.range (n + 1), dist (X 0 ω) (X j ω) :=
      Finset.single_le_sum (f := fun k => dist (X 0 ω) (X k ω))
        (fun _ _ => dist_nonneg) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    rw [Real.norm_eq_abs, abs_of_nonneg
      (dist_nonneg.trans (le_gridMax (f := fun i => dist (X 0 ω) (X i ω)) (Nat.zero_le n) le_rfl))]
    exact gridMax_le (hpoint n le_rfl) fun j _ hj => hpoint j hj
  exact ⟨fun _ hp => discreteSharp_upper X hn hv (hm n) (hI n) hp,
    fun _ _ hε hp => (discreteSharp_normalized X hn hv (hm n) (hI n) hε).1 _ hp,
    fun _ _ hε hrate => (discreteSharp_normalized X hn hv (hm n) (hI n) hε).2 _ hrate,
    fun _ hp => discreteSharp_reverse X hn hv (hI n) hD hp⟩

end WeightedBMO
