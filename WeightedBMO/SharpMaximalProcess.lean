import WeightedBMO.RealJohnNirenberg

/-!
# The sharp maximal function `X^♯`

`def.dagger` of Khoa Lê, *Maximal inequalities, weighted BMO processes and the largest-jump normaliser*
(arXiv:2211.15550):

  `X^♯_{t,τ} = sup_{s∈[t,τ]} E_s d(X_{s-}, X_τ)`,   `X^♯_τ = X^♯_{0,τ}`,

where `E_· Ξ` denotes a right-continuous version of `t ↦ E_t Ξ`.

This file makes the right-open sharp grid an object of the formalization:
`sharpMaximal` takes the supremum of the conditional-expectation process over
`sup_{q ∈ ℚ ∩ (t,τ]} E_q d(X_{q-}, X_τ)`, read in `ℝ≥0∞`.  The open lower
endpoint is essential: if `t_n ↓ t`, these suprema increase to the one at `t`,
which is the monotone-convergence step behind right-continuity of the mean of
`B_t = E_t Y_{t,τ}` in the paper.  A supremum over `ℚ` is countable, hence:

* `measurable_sharpMaximal`: it is measurable with **no** regularity assumption
  on the paths;
* `sharpMaximal_antitone`: it decreases in `t`, since `(t₂,τ] ⊆ (t₁,τ]` for
  `t₁ ≤ t₂` — this is the monotonicity behind the supermartingale property.

Dellacherie--Meyer II (2.9) then gives an RCLL version of `B`; mathlib does not
currently provide that modification theorem, so `B` remains a hypothesis in the
end-to-end statements.  The current jump omitted by the open lower endpoint is
restored separately by `runningJumpMax`.  With `D_t = sup_{s≤t} d(X_{s-},X_s)`,
`sharpNormalizer B D = B + D` is the normalizer and `sharpWeight B D ε = 2(B+D)+ε`
is the strictly positive RCLL weight used in the paper.  The jump process is not
added to the supermartingale hypothesis: `B+D` need not be a supermartingale.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace WeightedBMO

variable {Ω : Type*} {E : Type*} [PseudoMetricSpace E] [m : MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ℝ m}

/-- The right-open sharp grid
`Y_{t,τ} = sup_{q ∈ ℚ ∩ (t,τ]} E_q d(X_{q-}, X_τ)`, read in `ℝ≥0∞`. -/
noncomputable def sharpMaximal (X Xl : Ω → ℝ → E) (τ t : ℝ) : Ω → ℝ≥0∞ :=
  fun ω => ⨆ q : {q : ℚ // (q : ℝ) ∈ Ioc t τ},
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω)

/-- The current jump `D_t = d(X_{t-},X_t)`. -/
noncomputable def jumpSize (X Xl : Ω → ℝ → E) (t : ℝ) : Ω → ℝ :=
  fun ω => dist (Xl ω t) (X ω t)

/-- The running jump supremum `D^*_{a,t} = sup_{s∈[a,t]} D_s`. -/
noncomputable def runningJumpMax (X Xl : Ω → ℝ → E) (a t : ℝ) : Ω → ℝ :=
  fun ω => intervalSup (fun s => dist (Xl ω s) (X ω s)) a t

/-- The normalizer `B+D` in the repaired sharp-process construction. -/
noncomputable def sharpNormalizer (B D : Ω → ℝ → ℝ) : Ω → ℝ → ℝ :=
  fun ω t => B ω t + D ω t

/-- The positive BMO weight `2(B+D)+ε` in the repaired construction. -/
noncomputable def sharpWeight (B D : Ω → ℝ → ℝ) (ε : ℝ) : Ω → ℝ → ℝ :=
  fun ω t => 2 * sharpNormalizer B D ω t + ε

/-- The right-open sharp grid evaluated at its initial time. -/
noncomputable def sharpMaximalAt (X Xl : Ω → ℝ → E) (τ : ℝ) : Ω → ℝ≥0∞ :=
  sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ 0

/-- The right-open sharp grid is measurable because it is a countable supremum
of strongly measurable conditional expectations. -/
theorem measurable_sharpMaximal (X Xl : Ω → ℝ → E) (τ t : ℝ) :
    Measurable (sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ t) :=
  Measurable.iSup fun q =>
    ENNReal.measurable_ofReal.comp
      ((stronglyMeasurable_condExp (μ := μ) (m := ℱ (q : ℝ))).measurable.mono (ℱ.le _) le_rfl)

theorem measurable_sharpMaximalAt (X Xl : Ω → ℝ → E) (τ : ℝ) :
    Measurable (sharpMaximalAt (μ := μ) (ℱ := ℱ) X Xl τ) :=
  measurable_sharpMaximal X Xl τ 0

theorem sharpMaximal_nonneg (X Xl : Ω → ℝ → E) (τ t : ℝ) (ω : Ω) :
    0 ≤ sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ t ω := zero_le _

/-- The right-open sharp grid decreases because `(t₂,τ] ⊆ (t₁,τ]` for
`t₁ ≤ t₂`. This is the monotonicity behind the supermartingale property. -/
theorem sharpMaximal_antitone (X Xl : Ω → ℝ → E) (τ : ℝ) :
    Antitone (sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ) := by
  intro t₁ t₂ ht ω
  refine iSup_le fun q => ?_
  exact le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Ioc t₁ τ} =>
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω))
    ⟨q.1, ⟨lt_of_le_of_lt ht q.2.1, q.2.2⟩⟩

/-- Each term of the right-open sharp grid is dominated by its supremum. -/
theorem condExp_le_sharpMaximal (X Xl : Ω → ℝ → E) {τ t : ℝ} (q : ℚ) (hq : (q : ℝ) ∈ Ioc t τ)
    (ω : Ω) :
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω) ≤
      sharpMaximal (μ := μ) (ℱ := ℱ) X Xl τ t ω :=
  le_iSup (fun q : {q : ℚ // (q : ℝ) ∈ Ioc t τ} =>
    ENNReal.ofReal (μ[fun ω' => dist (Xl ω' (q : ℝ)) (X ω' τ) | ℱ (q : ℝ)] ω))
    ⟨q, hq⟩

/-- Running maximum of both conditional mean oscillation processes. -/
noncomputable def optionalSharpWeight (a b : Ω → ℝ → ℝ) (ω : Ω) (t : ℝ) : ℝ :=
  intervalSup (fun s => max (a ω s) (b ω s)) 0 t

omit m in
/-- The running optional sharp weight is nondecreasing on nonnegative times. -/
theorem optionalSharpWeight_mono (a b : Ω → ℝ → ℝ) (ω : Ω) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (hbounded : BddAbove ((fun u => max (a ω u) (b ω u)) '' Icc 0 t)) :
    optionalSharpWeight a b ω s ≤ optionalSharpWeight a b ω t :=
  weight_mono le_rfl hs hst hbounded

omit m in
/-- The running maximum of the two oscillations equals the maximum of the
current right oscillation and the running maximum of the left oscillation. -/
theorem optionalSharpWeight_eq_max (a b : Ω → ℝ → ℝ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t)
    (hbounded : BddAbove ((fun s => max (a ω s) (b ω s)) '' Icc 0 t))
    (hlim : ∀ s ∈ Ico 0 t, Tendsto (a ω) (𝓝[>] s) (𝓝 (b ω s))) :
    optionalSharpWeight a b ω t = max (b ω t) (intervalSup (a ω) 0 t) := by
  have ha : BddAbove (a ω '' Icc 0 t) := by
    obtain ⟨C, hC⟩ := hbounded
    refine ⟨C, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (le_max_left _ _).trans (hC (mem_image_of_mem _ hs))
  apply le_antisymm
  · apply intervalSup_le ht
    intro s hs
    apply max_le
    · exact (le_intervalSup ha hs).trans (le_max_right _ _)
    · rcases hs.2.eq_or_lt with heq | hlt
      · exact heq ▸ le_max_left _ _
      · apply le_of_tendsto (hlim s ⟨hs.1, hlt⟩)
        filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
        exact (le_intervalSup ha ⟨hs.1.trans hu.1.le, hu.2.le⟩).trans (le_max_right _ _)
  · apply max_le
    · exact (le_max_right _ _).trans (le_intervalSup hbounded (right_mem_Icc.mpr ht))
    · exact intervalSup_le ht fun s hs => (le_max_left _ _).trans (le_intervalSup hbounded hs)

omit m in
/-- At the terminal time, the weight is the running maximum of the left
oscillation when the current oscillation vanishes. -/
theorem optionalSharpWeight_terminal (a b : Ω → ℝ → ℝ) (ω : Ω) {T : ℝ} (hT : 0 ≤ T)
    (hbounded : BddAbove ((fun s => max (a ω s) (b ω s)) '' Icc 0 T))
    (hlim : ∀ s ∈ Ico 0 T, Tendsto (a ω) (𝓝[>] s) (𝓝 (b ω s)))
    (ha : 0 ≤ a ω 0) (hb : b ω T = 0) :
    optionalSharpWeight a b ω T = intervalSup (a ω) 0 T := by
  rw [optionalSharpWeight_eq_max a b ω hT hbounded hlim, hb, max_eq_right]
  apply ha.trans (le_intervalSup _ (left_mem_Icc.mpr hT))
  obtain ⟨C, hC⟩ := hbounded
  refine ⟨C, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (le_max_left _ _).trans (hC (mem_image_of_mem _ hs))

/-- A stopped distance divided by a positive stopped weight has conditional
mean at most one when the stopped weight dominates its conditional mean. -/
private theorem optionalSharp_distance_test [IsFiniteMeasure μ]
    {s : MeasurableSpace Ω} (hs : s ≤ m) {f w : Ω → ℝ}
    (hf : Measurable[m] f) (hi : Integrable f μ) (hn : ∀ ω, 0 ≤ f ω)
    (hw : Measurable[s] w) (hp : ∀ ω, 0 < w ω) (hdom : μ[f|s] ≤ᵐ[μ] w)
    {G : Set Ω} (hG : MeasurableSet[s] G) :
    (∫⁻ ω in G, ENNReal.ofReal (f ω / w ω) ∂μ) ≤ μ G := by
  have hbound : eLpNorm (fun ω => (μ[f|s]) ω / w ω) ⊤ μ ≤ ENNReal.ofReal 1 := by
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [hdom, condExp_nonneg (m := s) (ae_of_all μ hn)] with ω hω h0
    rw [Real.enorm_of_nonneg (div_nonneg h0 (hp ω).le)]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (hp ω)).mpr hω)
  simpa only [ENNReal.ofReal_one, one_mul] using
    (@weighted_condExp_iff_event_tests Ω m s hs μ _ f w hf hi hn hw hp 1).mp hbound G hG

/-- The regularized running sharp weight gives the manuscript's stopped
oscillation bound of two. The stopped conditional means and the measurability
of the stopped weights are supplied as hypotheses. -/
theorem optionalSharp_stopped_bound [IsFiniteMeasure μ] (X Xl : Ω → ℝ → E)
    (a b H : Ω → ℝ → ℝ) {T ε : ℝ} (hε : 0 < ε)
    (hH : ∀ ω, MonotoneOn (H ω) (Icc 0 T))
    (hpos : ∀ ω t, t ∈ Icc 0 T → 0 ≤ H ω t)
    (hdom : ∀ ω t, t ∈ Icc 0 T → a ω t ≤ H ω t ∧ b ω t ≤ H ω t)
    (hdata : ∀ (S : Ω → ℝ) (hS : IsStoppingTime ℱ S),
      (∀ ω, S ω ∈ Icc 0 T) →
        Measurable[hS.measurableSpace] (fun ω => H ω (S ω)) ∧
        Measurable (fun ω => dist (X ω T) (Xl ω (S ω))) ∧
        Integrable (fun ω => dist (X ω T) (Xl ω (S ω))) μ ∧
        (μ[fun ω => dist (X ω T) (Xl ω (S ω)) | hS.measurableSpace] =ᵐ[μ]
          fun ω => a ω (S ω)) ∧
        Measurable (fun ω => dist (X ω T) (X ω (S ω))) ∧
        Integrable (fun ω => dist (X ω T) (X ω (S ω))) μ ∧
        (μ[fun ω => dist (X ω T) (X ω (S ω)) | hS.measurableSpace] =ᵐ[μ]
          fun ω => b ω (S ω))) :
    StoppedOscillationBound μ ℱ (fun ω t => dist (X ω 0) (X ω t))
      (fun ω t => dist (X ω 0) (Xl ω t)) (fun ω t => ε + H ω t) 0 T 2 := by
  intro S U hS hU hS0 hSU hUT G hG
  have hSmem ω : S ω ∈ Icc 0 T := ⟨hS0 ω, (hSU ω).trans (hUT ω)⟩
  have hUmem ω : U ω ∈ Icc 0 T := ⟨(hS0 ω).trans (hSU ω), hUT ω⟩
  obtain ⟨wmS, fm, fi, hf, _, _, _⟩ := hdata S hS hSmem
  obtain ⟨wmU, _, _, _, gm, gi, hg⟩ := hdata U hU hUmem
  let f ω := dist (X ω T) (Xl ω (S ω))
  let g ω := dist (X ω T) (X ω (U ω))
  let wS ω := ε + H ω (S ω)
  let wU ω := ε + H ω (U ω)
  have hpS ω : 0 < wS ω := add_pos_of_pos_of_nonneg hε (hpos ω _ (hSmem ω))
  have hpU ω : 0 < wU ω := add_pos_of_pos_of_nonneg hε (hpos ω _ (hUmem ω))
  have hweight ω :
      intervalSup (fun t => ε + H ω t) (S ω) (U ω) = wU ω := by
    have hmax : ∀ t ∈ Icc (S ω) (U ω), ε + H ω t ≤ wU ω := fun t ht =>
      add_le_add_left (hH ω ⟨(hS0 ω).trans ht.1, ht.2.trans (hUT ω)⟩ (hUmem ω) ht.2) ε
    exact le_antisymm (intervalSup_le (hSU ω) hmax)
      (le_intervalSup ⟨wU ω, by rintro _ ⟨t, ht, rfl⟩; exact hmax t ht⟩
        (right_mem_Icc.mpr (hSU ω)))
  have htestS := optionalSharp_distance_test (μ := μ) hS.measurableSpace_le fm fi
    (fun _ => dist_nonneg) (measurable_const.add wmS) hpS
    (hf.mono fun ω heq => heq.le.trans
      ((hdom ω _ (hSmem ω)).1.trans (le_add_of_nonneg_left hε.le))) hG
  have htestU := optionalSharp_distance_test (μ := μ) hU.measurableSpace_le gm gi
    (fun _ => dist_nonneg) (measurable_const.add wmU) hpU
    (hg.mono fun ω heq => heq.le.trans
      ((hdom ω _ (hUmem ω)).2.trans (le_add_of_nonneg_left hε.le)))
    (hS.measurableSpace_mono hU hSU _ hG)
  let F ω := ENNReal.ofReal (f ω / wS ω)
  let J ω := ENNReal.ofReal (g ω / wU ω)
  have hF : Measurable F := (fm.div ((measurable_const.add wmS).mono hS.measurableSpace_le le_rfl)).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω in G, F ω + J ω ∂μ := by
      apply lintegral_mono
      intro ω
      change ENNReal.ofReal (|dist (X ω 0) (X ω (U ω)) - dist (X ω 0) (Xl ω (S ω))| /
        intervalSup (fun t => ε + H ω t) (S ω) (U ω)) ≤
          ENNReal.ofReal (f ω / wS ω) + ENNReal.ofReal (g ω / wU ω)
      rw [hweight, ← ENNReal.ofReal_add (div_nonneg dist_nonneg (hpS ω).le)
        (div_nonneg dist_nonneg (hpU ω).le)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (f ω + g ω) / wU ω := by
          apply div_le_div_of_nonneg_right _ (hpU ω).le
          have h1 : |dist (X ω 0) (X ω (U ω)) - dist (X ω 0) (Xl ω (S ω))| ≤
              dist (X ω (U ω)) (Xl ω (S ω)) := by
            simpa only [dist_comm (X ω (U ω)) (X ω 0), dist_comm (Xl ω (S ω)) (X ω 0)] using
              abs_dist_sub_le (X ω (U ω)) (Xl ω (S ω)) (X ω 0)
          have h2 := dist_triangle (X ω (U ω)) (X ω T) (Xl ω (S ω))
          rw [dist_comm (X ω (U ω)) (X ω T)] at h2
          exact h1.trans (h2.trans_eq (add_comm (g ω) (f ω)))
        _ = f ω / wU ω + g ω / wU ω := add_div _ _ _
        _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left dist_nonneg (hpS ω)
          (add_le_add_left (hH ω (hSmem ω) (hUmem ω) (hSU ω)) ε)) _
    _ = (∫⁻ ω in G, F ω ∂μ) + ∫⁻ ω in G, J ω ∂μ := lintegral_add_left hF _
    _ ≤ μ G + μ G := add_le_add htestS htestU
    _ = ENNReal.ofReal 2 * μ G := by rw [← two_mul]; norm_num

/-- The revised normalized maximal estimates, once the regularized running
sharp weight has the stopped oscillation bound. -/
theorem optionalSharp_normalized_estimates [IsProbabilityMeasure μ] (X Xl : Ω → ℝ → E)
    (H : Ω → ℝ → ℝ) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε)
    (hℱ : RightContinuousFiltration ℱ)
    (hH : ∀ ω, MonotoneOn (H ω) (Icc 0 T))
    (hpos : ∀ ω t, t ∈ Icc 0 T → 0 ≤ H ω t)
    (hv : ∀ ω, BddAbove ((fun t => dist (X ω 0) (X ω t)) '' Icc 0 T))
    (mv : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => dist (X ω 0) (X ω t)))
    (mw : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => H ω t))
    (cv : ∀ ω t, t ∈ Ico 0 T → ContinuousWithinAt (X ω) (Ici t) t)
    (cw : ∀ ω t, t ∈ Ico 0 T → ContinuousWithinAt (H ω) (Ici t) t)
    (lv : ∀ ω t, t ∈ Ioc 0 T → Tendsto (X ω) (𝓝[<] t) (𝓝 (Xl ω t)))
    (hmean : StoppedOscillationBound μ ℱ (fun ω t => dist (X ω 0) (X ω t))
      (fun ω t => dist (X ω 0) (Xl ω t)) (fun ω t => ε + H ω t) 0 T 2) :
    let Z ω := intervalSup (fun t => dist (X ω 0) (X ω t) / (ε + H ω t)) 0 T
    (∀ p : ℝ, 0 < p → eLpNorm Z (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * goodLambdaConstant p)) ∧
    (∀ rate : ℝ, rate * 2 < Real.exp (-1) →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * Z ω)) ∂μ) ≤
        ENNReal.ofReal (jnExponentialBound (Real.exp 1 * (max rate 0 * 2)))) := by
  let v ω t := dist (X ω 0) (X ω t)
  let vLeft ω t := dist (X ω 0) (Xl ω t)
  let φ ω t := ε + H ω t
  let Z ω := intervalSup (fun t => v ω t / φ ω t) 0 T
  have hW ω {t : ℝ} (ht : t ∈ Icc 0 T) :
      ∀ s ∈ Icc 0 t, φ ω s ≤ φ ω t := fun s hs =>
    add_le_add_left (hH ω ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2) ε
  have hz : (fun ω => normalizedMaximum (v ω) (φ ω) 0 T) = Z := by
    funext ω
    apply congrArg sSup
    apply Set.image_congr
    intro t ht
    have hmax : intervalSup (φ ω) 0 t = φ ω t :=
      le_antisymm (intervalSup_le ht.1 (hW ω ht))
        (le_intervalSup ⟨φ ω t, by rintro _ ⟨s, hs, rfl⟩; exact hW ω ht s hs⟩
          (right_mem_Icc.mpr ht.1))
    have hv0 : v ω 0 = 0 := dist_self _
    rw [hv0, sub_zero, abs_of_nonneg dist_nonneg, hmax]
  have hφpos ω t (ht : t ∈ Icc 0 T) : 0 < φ ω t :=
    add_pos_of_pos_of_nonneg hε (hpos ω t ht)
  have hbv ω : BddAbove ((fun t => |v ω t|) '' Icc 0 T) := by
    simpa only [v, abs_of_nonneg dist_nonneg] using hv ω
  have hbφ ω : BddAbove (φ ω '' Icc 0 T) :=
    ⟨φ ω T, by rintro _ ⟨t, ht, rfl⟩; exact hW ω (right_mem_Icc.mpr hT) t ht⟩
  have hmv t (ht : t ∈ Icc 0 T) : Measurable[ℱ t] (fun ω => v ω t) := mv t ht
  have hmw t (ht : t ∈ Icc 0 T) : Measurable[ℱ t] (fun ω => φ ω t) := measurable_const.add (mw t ht)
  have hcv ω t (ht : t ∈ Ico 0 T) : ContinuousWithinAt (v ω) (Ici t) t :=
    continuousWithinAt_const.dist (cv ω t ht)
  have hcw ω t (ht : t ∈ Ico 0 T) : ContinuousWithinAt (φ ω) (Ici t) t :=
    continuousWithinAt_const.add (cw ω t ht)
  have hlv ω t (ht : t ∈ Ioc 0 T) :
      Tendsto (v ω) (𝓝[<] t) (𝓝 (vLeft ω t)) := tendsto_const_nhds.dist (lv ω t ht)
  constructor
  · intro p hp
    have h := real_interval_moments μ ℱ hℱ v vLeft φ hT (by norm_num : (0 : ℝ) < 2) hp
      hbv hbφ hφpos hmv hmw hcv hcw hlv hmean (E := univ) MeasurableSet.univ
    have hone : eLpNorm (fun _ : Ω => (1 : ℝ)) (ENNReal.ofReal p) μ = 1 := by
      rw [eLpNorm_const' (1 : ℝ) (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
        measure_univ]
      simp
    rw [Measure.restrict_univ, hone, mul_one] at h
    have hz' : (fun ω => normalizedMaximum (v ω) (φ ω) 0 T / 2) = (2⁻¹ : ℝ) • Z := by
      change (fun ω => (fun x => normalizedMaximum (v x) (φ x) 0 T) ω / 2) = _
      rw [hz]
      ext ω
      simp [div_eq_mul_inv, mul_comm]
    rw [hz', eLpNorm_const_smul, Real.enorm_of_nonneg (by norm_num : 0 ≤ (2⁻¹ : ℝ))] at h
    have hh := mul_le_mul_left' h (ENNReal.ofReal 2)
    rwa [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * 2⁻¹ = 1 by norm_num, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at hh
  · intro rate hrate
    have h := real_interval_exponential μ ℱ hℱ v vLeft φ hT (by norm_num : (0 : ℝ) ≤ 2)
      hrate hbv hbφ hφpos hmv hmw hcv hcw hlv hmean (E := univ) MeasurableSet.univ
    change (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * Z ω)) ∂μ) ≤ _
    rw [← hz]
    simpa only [Measure.restrict_univ, measure_univ, mul_one] using h

/-- The optional sharp maximal upper bound, obtained by taking the positive
regularization of the running weight to zero. At the horizon the running
weight can be rewritten using `optionalSharpWeight_terminal`. -/
theorem optionalSharp_upper [IsProbabilityMeasure μ] (X Xl : Ω → ℝ → E)
    (H : Ω → ℝ → ℝ) {T p : ℝ} (hT : 0 ≤ T) (hp : 0 < p)
    (hℱ : RightContinuousFiltration ℱ)
    (hH : ∀ ω, MonotoneOn (H ω) (Icc 0 T))
    (hpos : ∀ ω t, t ∈ Icc 0 T → 0 ≤ H ω t)
    (hv : ∀ ω, BddAbove ((fun t => dist (X ω 0) (X ω t)) '' Icc 0 T))
    (mv : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => dist (X ω 0) (X ω t)))
    (mw : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => H ω t))
    (cv : ∀ ω t, t ∈ Ico 0 T → ContinuousWithinAt (X ω) (Ici t) t)
    (cw : ∀ ω t, t ∈ Ico 0 T → ContinuousWithinAt (H ω) (Ici t) t)
    (lv : ∀ ω t, t ∈ Ioc 0 T → Tendsto (X ω) (𝓝[<] t) (𝓝 (Xl ω t)))
    (hmean : ∀ ε : ℝ, 0 < ε → StoppedOscillationBound μ ℱ
      (fun ω t => dist (X ω 0) (X ω t)) (fun ω t => dist (X ω 0) (Xl ω t))
      (fun ω t => ε + H ω t) 0 T 2) :
    eLpNorm (fun ω => intervalSup (fun t => dist (X ω 0) (X ω t)) 0 T) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (2 * goodLambdaConstant p) * eLpNorm (fun ω => H ω T) (ENNReal.ofReal p) μ := by
  let v ω t := dist (X ω 0) (X ω t)
  let vLeft ω t := dist (X ω 0) (Xl ω t)
  let W ω := H ω T
  let C := ENNReal.ofReal (2 * goodLambdaConstant p)
  have hW0 ω : 0 ≤ W ω := hpos ω T (right_mem_Icc.mpr hT)
  have hWm : Measurable W := (mw T (right_mem_Icc.mpr hT)).mono (ℱ.le T) le_rfl
  have hC : 0 < C := by
    apply ENNReal.ofReal_pos.mpr
    unfold goodLambdaConstant
    positivity
  have hε (ε : ℝ) (he : 0 < ε) :
      eLpNorm (fun ω => intervalSup (v ω) 0 T) (ENNReal.ofReal p) μ ≤
        C * eLpNorm (fun ω => ε + W ω) (ENNReal.ofReal p) μ := by
    let φ ω t := ε + H ω t
    have hbφ ω : BddAbove (φ ω '' Icc 0 T) := by
      refine ⟨φ ω T, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact add_le_add_left (hH ω ht (right_mem_Icc.mpr hT) ht.2) _
    have hφ ω : intervalSup (φ ω) 0 T = ε + W ω :=
      le_antisymm (intervalSup_le hT fun t ht =>
        add_le_add_left (hH ω ht (right_mem_Icc.mpr hT) ht.2) _) (le_intervalSup (hbφ ω) (right_mem_Icc.mpr hT))
    have hm := real_weighted_maximal_moments μ ℱ hℱ v vLeft φ hT (by norm_num : (0 : ℝ) ≤ 2) hp
      (fun ω => by simpa only [v, abs_of_nonneg dist_nonneg] using hv ω) hbφ
      (fun ω t ht => add_pos_of_pos_of_nonneg he (hpos ω t ht)) mv
      (fun t ht => measurable_const.add (mw t ht))
      (fun ω t ht => continuousWithinAt_const.dist (cv ω t ht))
      (fun ω t ht => continuousWithinAt_const.add (cw ω t ht))
      (fun ω t ht => tendsto_const_nhds.dist (lv ω t ht)) (hmean ε he)
      (E := univ) MeasurableSet.univ
    simpa only [Measure.restrict_univ, v, dist_self, sub_zero, abs_of_nonneg dist_nonneg,
      hφ, C, mul_comm (goodLambdaConstant p) 2] using hm
  exact eLpNorm_le_of_le_add_const μ hp hC ENNReal.ofReal_ne_top hWm hW0 hε

end WeightedBMO
