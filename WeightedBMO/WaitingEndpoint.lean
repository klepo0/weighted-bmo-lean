import WeightedBMO.WaitingFiltration
import WeightedBMO.JohnNirenberg
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Layercake

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal

namespace WeightedBMO

/-- The dimensionless conditional mean profile of the stopped waiting
example, with post-arrival weight A. -/
noncomputable def waitingProfile (A q : ℝ) : ℝ :=
  q * Real.exp (-q) + A⁻¹ * (1 - (q + 1) * Real.exp (-q))

/-- The supremum of the conditional mean profile. -/
noncomputable def waitingProfileBound (A : ℝ) : ℝ :=
  sSup (waitingProfile A '' Ici 0)

theorem waitingProfileBound_bounds {A : ℝ} (hA : 0 < A) :
    Real.exp (-1) < waitingProfileBound A ∧ waitingProfileBound A ≤ Real.exp (-1) + A⁻¹ := by
  have hu q (hq : 0 ≤ q) : waitingProfile A q ≤ Real.exp (-1) + A⁻¹ := by
    have hh := mul_le_mul_of_nonneg_right
      (show q ≤ Real.exp (q - 1) by linarith [Real.add_one_le_exp (q - 1)])
      (Real.exp_pos (-q)).le
    rw [← Real.exp_add, show q - 1 + -q = -1 by ring] at hh
    have hh' : 1 - (q + 1) * Real.exp (-q) ≤ 1 := sub_le_self _ (by positivity)
    exact add_le_add hh (by simpa using mul_le_mul_of_nonneg_left hh' (inv_nonneg.mpr hA.le))
  have hB : BddAbove (waitingProfile A '' Ici 0) := by
    refine ⟨Real.exp (-1) + A⁻¹, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hu q hq
  refine ⟨lt_of_lt_of_le ?_ (le_csSup hB (mem_image_of_mem _ (zero_le_one : (0 : ℝ) ≤ 1))),
    csSup_le ((nonempty_Ici).image _) ?_⟩
  · have he : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hh : 0 < 1 - (1 + 1) * Real.exp (-1) := by
      rw [Real.exp_neg, ← div_eq_mul_inv, sub_pos]
      exact (div_lt_one (Real.exp_pos _)).mpr (by norm_num at he ⊢; exact he)
    simpa [waitingProfile] using lt_add_of_pos_right (Real.exp (-1)) (mul_pos (inv_pos.mpr hA) hh)
  · rintro _ ⟨q, hq, rfl⟩
    exact hu q hq

/-- The exponential moment of an exponential law below its rate. -/
theorem expMeasure_exponentialMoment {k rate : ℝ} (hr : rate < k) (hk : 0 < k) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (rate * x)) ∂expMeasure k) = ENNReal.ofReal (k / (k - rate)) := by
  let p := k - rate
  have hp : 0 < p := sub_pos.mpr hr
  have hm (r : ℝ) : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  change (∫⁻ x, ENNReal.ofReal (Real.exp (rate * x))
    ∂MeasureTheory.volume.withDensity (exponentialPDF k)) = _
  have hme : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (rate * x))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume (hm k) hme]
  have hpt (x : ℝ) : exponentialPDF k x * ENNReal.ofReal (Real.exp (rate * x)) =
      ENNReal.ofReal (k / p) * exponentialPDF p x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (mul_nonneg hk.le (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul (div_nonneg hk.le hp.le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add]
      have he : -(k * x) + rate * x = -(p * x) := by dsimp [p]; ring
      rw [he]
      field_simp [hp.ne']
      ring
    · simp [exponentialPDF_of_neg hx]
  simp only [Pi.mul_apply, hpt]
  rw [lintegral_const_mul _ (hm p), lintegral_exponentialPDF_eq_one hp, mul_one]

/-- At its own rate the exponential law has infinite exponential moment. -/
theorem expMeasure_exponentialMoment_at_rate {k : ℝ} (hk : 0 < k) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (k * x)) ∂expMeasure k) = ⊤ := by
  have hm : Measurable (exponentialPDF k) := (measurable_exponentialPDFReal k).ennreal_ofReal
  change (∫⁻ x, ENNReal.ofReal (Real.exp (k * x))
    ∂MeasureTheory.volume.withDensity (exponentialPDF k)) = _
  have hme : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (k * x))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume hm hme]
  have hp (x : ℝ) : exponentialPDF k x * ENNReal.ofReal (Real.exp (k * x)) =
      (Ici (0 : ℝ)).indicator (fun _ => ENNReal.ofReal k) x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [Set.indicator_of_mem (show x ∈ Ici (0 : ℝ) from hx), exponentialPDF_of_nonneg hx, ← ENNReal.ofReal_mul
        (mul_nonneg hk.le (Real.exp_pos _).le)]
      congr 1
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · simp [exponentialPDF_of_neg hx, Set.indicator_of_not_mem (show x ∉ Ici (0 : ℝ) from not_le_of_gt hx)]
  simp only [Pi.mul_apply, hp]
  rw [lintegral_indicator_const measurableSet_Ici, Real.volume_Ici, ENNReal.mul_top
    (ENNReal.ofReal_pos.mpr hk).ne']

/-- The component exponential moments in the endpoint construction grow at
least as fast as A/e at the proposed endpoint. -/
theorem waitingProfileBound_endpoint_moment {A : ℝ} (hA : 0 < A) :
    ENNReal.ofReal (A * Real.exp (-1)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (Real.exp (-1) * x)) ∂expMeasure (waitingProfileBound A) := by
  obtain ⟨hl, hu⟩ := waitingProfileBound_bounds hA
  rw [expMeasure_exponentialMoment hl ((Real.exp_pos _).trans hl)]
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (sub_pos.mpr hl)).mpr
  calc
    _ ≤ (A * Real.exp (-1)) * A⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = Real.exp (-1) := by rw [mul_comm A, mul_assoc, mul_inv_cancel₀ hA.ne', mul_one]
    _ ≤ _ := hl.le

/-- The survival probability for the exponential clock. -/
theorem expMeasure_survival {k s : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    expMeasure k (Ioi s) = ENNReal.ofReal (Real.exp (-(k * s))) := by
  haveI := isProbabilityMeasureExponential hk
  have h : expMeasure k (Iic s) = ENNReal.ofReal (1 - Real.exp (-(k * s))) := by
    change volume.withDensity (exponentialPDF k) (Iic s) = _
    rw [withDensity_apply _ measurableSet_Iic, lintegral_exponentialPDF_eq_antiDeriv hk, if_pos hs]
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, h,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  · congr 1
    ring
  · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk.le hs)))

/-- For an exponential clock of rate one, the unconditional integral of the
positive remaining lifetime equals the probability of still waiting. -/
theorem expMeasure_one_residual {s : ℝ} (hs : 0 ≤ s) :
    (∫⁻ x, ENNReal.ofReal (max 0 (x - s)) ∂expMeasure 1) = ENNReal.ofReal (Real.exp (-s)) := by
  have hm : Measurable (fun x : ℝ => max 0 (x - s)) :=
    measurable_const.max (measurable_id.sub_const s)
  rw [lintegral_eq_lintegral_meas_lt (f := fun x : ℝ => max 0 (x - s))
    (expMeasure 1) (ae_of_all _ fun _ => le_max_left _ _) hm.aemeasurable]
  calc
    _ = ∫⁻ t in Ioi 0, ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal (Real.exp (-t)) ∂volume := by
      apply lintegral_congr_ae
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
      have ht' : 0 < t := ht
      change expMeasure 1 {x : ℝ | t < max 0 (x - s)} = _
      rw [show {x : ℝ | t < max 0 (x - s)} = Ioi (s + t) by
        ext x; simp only [mem_setOf_eq, mem_Ioi, lt_max_iff]; constructor
        · rintro (h | h); exact (not_lt_of_ge ht'.le h).elim; linarith
        · intro h; exact Or.inr (by linarith)]
      rw [expMeasure_survival zero_lt_one (add_nonneg hs ht'.le), one_mul, neg_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ = _ := by
      have hmE : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) :=
        (Real.continuous_exp.measurable.comp measurable_id.neg).ennreal_ofReal
      rw [lintegral_const_mul _ hmE]
      have hi : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by simpa using exp_neg_integrableOn_Ioi 0 (b := 1) zero_lt_one
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => (Real.exp_pos _).le),
        integral_exp_neg_Ioi_zero, ENNReal.ofReal_one, mul_one]

/-- The compressed clock used to place the waiting family on a finite
horizon. -/
noncomputable def compressWaitingClock (x : ℝ) : ℝ := x / (1 + x)

/-- The inverse clock before the terminal endpoint. -/
noncomputable def expandWaitingClock (t : ℝ) : ℝ := t / (1 - t)

theorem compressWaitingClock_mem {x : ℝ} (hx : 0 ≤ x) :
    compressWaitingClock x ∈ Ico 0 1 :=
  ⟨div_nonneg hx (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

theorem expand_compressWaitingClock {x : ℝ} (hx : 0 ≤ x) :
    expandWaitingClock (compressWaitingClock x) = x := by
  have hd : 1 - compressWaitingClock x ≠ 0 :=
    (sub_pos.mpr (compressWaitingClock_mem hx).2).ne'
  unfold expandWaitingClock
  apply (div_eq_iff hd).2
  unfold compressWaitingClock
  field_simp [show (1 + x : ℝ) ≠ 0 by positivity]

theorem compressWaitingClock_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    compressWaitingClock x < compressWaitingClock y := by
  have hy : 0 ≤ y := hx.trans hxy.le
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).2 (by nlinarith)

theorem expandWaitingClock_lt {t s : ℝ} (hs : s < 1) (hts : t < s) :
    expandWaitingClock t < expandWaitingClock s :=
  (div_lt_div_iff₀ (sub_pos.mpr (hts.trans hs)) (sub_pos.mpr hs)).2 (by nlinarith)

/-- The arrival time of the unit exponential clock in the compact interval. -/
noncomputable def waitingArrival (x : ℝ) : ℝ := compressWaitingClock (max 0 x)

/-- The process increases with the clock until arrival, then stays constant. -/
noncomputable def compactWaitingValue (x t : ℝ) : ℝ :=
  if t < waitingArrival x then expandWaitingClock t else max 0 x

/-- A positive weight, equal to one before arrival and larger afterwards. -/
noncomputable def compactWaitingWeight (x t : ℝ) : ℝ :=
  if t < waitingArrival x then 1 else 1 + max 0 x

theorem compactWaitingWeight_mono (x : ℝ) : Monotone (compactWaitingWeight x) := by
  intro s t hst
  by_cases ht : t < waitingArrival x
  · rw [compactWaitingWeight, if_pos (hst.trans_lt ht), compactWaitingWeight, if_pos ht]
  · by_cases hs : s < waitingArrival x
    · simp only [compactWaitingWeight, if_pos hs, if_neg ht]
      exact le_add_of_nonneg_right (le_max_left _ _)
    · simp [compactWaitingWeight, if_neg hs, if_neg ht]

theorem compactWaitingWeight_pos (x t : ℝ) : 0 < compactWaitingWeight x t := by
  unfold compactWaitingWeight
  split_ifs
  · exact zero_lt_one
  · exact add_pos_of_pos_of_nonneg zero_lt_one (le_max_left _ _)

theorem compactWaitingValue_zero (x : ℝ) : compactWaitingValue x 0 = 0 := by
  have h := compressWaitingClock_mem (le_max_left 0 x)
  by_cases hx : 0 < waitingArrival x
  · simp [compactWaitingValue, hx, expandWaitingClock]
  · have ha : waitingArrival x = 0 := le_antisymm (le_of_not_gt hx) h.1
    have he := expand_compressWaitingClock (le_max_left 0 x)
    change expandWaitingClock (waitingArrival x) = max 0 x at he
    simp [compactWaitingValue, hx, ← he, ha, expandWaitingClock]

/-- With the current jump in the normalization, the supremum over the finite
horizon is the uncompressed waiting time. -/
theorem compactWaiting_normalizedMaximum (x : ℝ) :
    normalizedMaximum (compactWaitingValue x) (compactWaitingWeight x) 0 1 = max 0 x := by
  let e := max 0 x
  let t₀ := waitingArrival x
  have he : 0 ≤ e := le_max_left _ _
  have ht₀ := compressWaitingClock_mem he
  have hclock : expandWaitingClock t₀ = e := expand_compressWaitingClock he
  have hweight t (ht : 0 ≤ t) :
      intervalSup (compactWaitingWeight x) 0 t = compactWaitingWeight x t :=
    le_antisymm (intervalSup_le ht fun _ hs => compactWaitingWeight_mono x hs.2)
      (le_intervalSup ⟨compactWaitingWeight x t, by
        rintro _ ⟨s, hs, rfl⟩
        exact compactWaitingWeight_mono x hs.2⟩ (right_mem_Icc.mpr ht))
  have hval t (ht : 0 ≤ t) : 0 ≤ compactWaitingValue x t ∧ compactWaitingValue x t ≤ e := by
    unfold compactWaitingValue
    split_ifs with h
    · exact ⟨div_nonneg ht (sub_nonneg.mpr (h.le.trans ht₀.2.le)),
        (expandWaitingClock_lt ht₀.2 h).le.trans_eq hclock⟩
    · exact ⟨he, le_rfl⟩
  let f t := |compactWaitingValue x t - compactWaitingValue x 0| /
    intervalSup (compactWaitingWeight x) 0 t
  have hf t (ht : 0 ≤ t) : f t ≤ e := by
    dsimp [f]
    rw [compactWaitingValue_zero, sub_zero, abs_of_nonneg (hval t ht).1, hweight t ht]
    have hw : 1 ≤ compactWaitingWeight x t := by
      unfold compactWaitingWeight
      split_ifs <;> (first | rfl | exact le_add_of_nonneg_right he)
    exact ((div_le_iff₀ (compactWaitingWeight_pos x t)).mpr
      ((hval t ht).2.trans (by simpa using mul_le_mul_of_nonneg_left hw he)))
  apply le_antisymm (intervalSup_le zero_le_one fun t ht => hf t ht.1)
  by_cases ht0 : 0 < t₀
  · have hle : ∀ᶠ t in 𝓝[<] t₀, expandWaitingClock t ≤ intervalSup f 0 1 := by
      filter_upwards [Ioo_mem_nhdsLT ht0] with t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, (ht.2.trans ht₀.2).le⟩
      have heq : f t = expandWaitingClock t := by
        dsimp [f]
        rw [compactWaitingValue_zero, sub_zero, abs_of_nonneg (hval t ht.1.le).1, hweight t ht.1.le]
        simp [compactWaitingValue, compactWaitingWeight, show t < waitingArrival x from ht.2]
      rw [← heq]
      exact le_intervalSup ⟨e, by rintro _ ⟨s, hs, rfl⟩; exact hf s hs.1⟩ ht'
    rw [← hclock]
    have hc : ContinuousAt expandWaitingClock t₀ :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) ((sub_pos.mpr ht₀.2).ne')
    exact le_of_tendsto (hc.continuousWithinAt.tendsto) hle
  · have ht : t₀ = 0 := le_antisymm (le_of_not_gt ht0) ht₀.1
    have hzero : e = 0 := by rw [← hclock, ht]; simp [expandWaitingClock]
    rw [hzero]
    have h0 : f 0 = 0 := by simp [f]
    exact h0.symm.le.trans (le_intervalSup
      ⟨e, by rintro _ ⟨s, hs, rfl⟩; exact hf s hs.1⟩ (left_mem_Icc.mpr zero_le_one))

/-- The compact waiting path has an infinite exponential moment at rate one. -/
theorem compactWaiting_exponentialMoment_infinite :
    (∫⁻ x, ENNReal.ofReal (Real.exp (normalizedMaximum
      (compactWaitingValue x) (compactWaitingWeight x) 0 1)) ∂expMeasure 1) = ⊤ := by
  apply le_antisymm le_top
  calc
    ⊤ = ∫⁻ x, ENNReal.ofReal (Real.exp (1 * x)) ∂expMeasure 1 :=
      (expMeasure_exponentialMoment_at_rate zero_lt_one).symm
    _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (by rw [one_mul, compactWaiting_normalizedMaximum]; exact le_max_right _ _))

theorem waitingArrival_gt_iff {x t : ℝ} (ht : t ∈ Ico 0 1) :
    t < waitingArrival x ↔ expandWaitingClock t < x := by
  have hx : 0 ≤ max 0 x := le_max_left _ _
  have ht0 : 0 ≤ expandWaitingClock t := div_nonneg ht.1 (sub_pos.mpr ht.2).le
  unfold waitingArrival compressWaitingClock expandWaitingClock at *
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 1 + max 0 x)]
  have h : t * (1 + max 0 x) < max 0 x ↔ t / (1 - t) < max 0 x := by
    rw [div_lt_iff₀ (sub_pos.mpr ht.2)]
    constructor <;> intro hh <;> nlinarith
  rw [h, lt_max_iff]
  exact or_iff_right (not_lt_of_ge ht0)

/-- The compact waiting-clock filtration. -/
noncomputable def compactWaitingFiltration : Filtration ℝ (inferInstance : MeasurableSpace ℝ) :=
  waitingFiltration inferInstance waitingArrival

theorem compactWaitingFiltration_rightContinuous : RightContinuousFiltration compactWaitingFiltration :=
  waitingFiltration_rightContinuous _ _

private theorem waitingCutoff_mem {S : ℝ → ℝ} {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1)
    (hst : s ≤ t) (hSlo : ∀ x, s ≤ S x) (hShi : ∀ x, S x ≤ t) :
    waitingCutoff waitingArrival S ∈ Icc s t := by
  let A := {q | 0 ≤ q ∧ ∀ x, q < waitingArrival x → S x ≤ q}
  have hm : t ∈ A := ⟨hs.trans hst, fun x _ => hShi x⟩
  refine ⟨le_csInf ⟨t, hm⟩ ?_, csInf_le ⟨0, fun _ hq => hq.1⟩ hm⟩
  intro q hq
  apply le_of_not_gt
  intro hlt
  have hq' : q ∈ Ico (0 : ℝ) 1 := ⟨hq.1, hlt.trans_le (hst.trans ht)⟩
  have hhit : q < waitingArrival (expandWaitingClock q + 1) :=
    (waitingArrival_gt_iff hq').2 (lt_add_one _)
  exact (not_le_of_gt (hlt.trans_le (hSlo _))) (hq.2 _ hhit)

private theorem waitingCutoff_mono {S U : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hU : ∀ x, U x ≤ t) (hle : ∀ x, S x ≤ U x) :
    waitingCutoff waitingArrival S ≤ waitingCutoff waitingArrival U := by
  apply csInf_le_csInf
  · exact ⟨0, fun _ h => h.1⟩
  · exact ⟨t, ht, fun x _ => hU x⟩
  · exact fun _ h => ⟨h.1, fun x hx => (hle x).trans (h.2 x hx)⟩

private theorem q_mul_exp_neg_le (q : ℝ) : q * Real.exp (-q) ≤ Real.exp (-1) := by
  have hh := mul_le_mul_of_nonneg_right
    (show q ≤ Real.exp (q - 1) by linarith [Real.add_one_le_exp (q - 1)])
    (Real.exp_pos (-q)).le
  rwa [← Real.exp_add, show q - 1 + -q = -1 by ring] at hh

private theorem compactWaiting_weight_interval (x s t : ℝ) (hst : s ≤ t) :
    intervalSup (compactWaitingWeight x) s t = compactWaitingWeight x t :=
  le_antisymm (intervalSup_le hst fun _ hs => compactWaitingWeight_mono x hs.2)
    (le_intervalSup ⟨compactWaitingWeight x t, by
      rintro _ ⟨u, hu, rfl⟩
      exact compactWaitingWeight_mono x hu.2⟩ (right_mem_Icc.mpr hst))

set_option maxHeartbeats 1000000 in
/-- The normalized stopped oscillation on intervals late in the compact clock
is bounded by e⁻¹ plus the residual-life contribution. -/
theorem compactWaiting_late_stopped_bound {s t : ℝ}
    (hs : s ∈ Ico 0 1) (hst : s ≤ t) (ht : t ≤ 1) :
    StoppedOscillationBound (expMeasure 1) compactWaitingFiltration
      compactWaitingValue compactWaitingValue compactWaitingWeight s t
      (Real.exp (-1) + 1 / (1 + expandWaitingClock s)) := by
  let μ := expMeasure 1
  haveI : IsProbabilityMeasure μ := isProbabilityMeasureExponential zero_lt_one
  let C := Real.exp (-1) + 1 / (1 + expandWaitingClock s)
  intro S U hS hU hSs hSU hUt G hG
  have hSs' x : 0 ≤ S x := hs.1.trans (hSs x)
  have hUs' x : 0 ≤ U x := (hSs' x).trans (hSU x)
  let σ := waitingCutoff waitingArrival S
  let τ := waitingCutoff waitingArrival U
  have hσ : σ ∈ Icc s t := waitingCutoff_mem hs.1 ht hst hSs (fun x => (hSU x).trans (hUt x))
  have hτ : τ ∈ Icc s t := waitingCutoff_mem hs.1 ht hst (fun x => (hSs x).trans (hSU x)) hUt
  have hστ : σ ≤ τ := waitingCutoff_mono (hs.1.trans hst) hUt hSU
  have hSpecS := waitingCutoff_spec hS (hs.1.trans hst) hSs' (fun x => (hSU x).trans (hUt x))
  have hSpecU := waitingCutoff_spec hU (hs.1.trans hst) hUs' hUt
  let J x := |compactWaitingValue x (U x) - compactWaitingValue x (S x)| /
    compactWaitingWeight x (U x)
  simp_rw [compactWaiting_weight_interval _ _ _ (hSU _)]
  change (∫⁻ x in G, ENNReal.ofReal (J x) ∂μ) ≤ ENNReal.ofReal C * μ G
  let D := {x : ℝ | σ < waitingArrival x}
  have hzero x (hx : x ∉ D) : J x = 0 := by
    have hno : ¬ S x < waitingArrival x := mt (hSpecS x).2.mp hx
    have hnu : ¬ U x < waitingArrival x := fun hu => hno ((hSU x).trans_lt hu)
    simp [J, compactWaitingValue, hno, hnu]
  have hGm := hS.measurableSpace_le _ hG
  by_cases hGD : (G ∩ D).Nonempty
  · obtain ⟨x₀, hG₀, hD₀⟩ := hGD
    have hσ1 : σ < 1 := hD₀.trans
      (compressWaitingClock_mem (le_max_left 0 x₀)).2
    let b := expandWaitingClock σ
    have hb : 0 ≤ b := div_nonneg (hs.1.trans hσ.1) (sub_pos.mpr hσ1).le
    have heqD : D = Ioi b := Set.ext fun x => waitingArrival_gt_iff ⟨hs.1.trans hσ.1, hσ1⟩
    have hDm : MeasurableSet D := heqD ▸ measurableSet_Ioi
    have hsub : D ⊆ G := fun x hx =>
      (waitingCutoff_stopped_atom hS (hs.1.trans hst) hSs' (fun x => (hSU x).trans (hUt x))
        hG hD₀ hx).mp hG₀
    have hiG : (∫⁻ x in G, ENNReal.ofReal (J x) ∂μ) =
        ∫⁻ x in D, ENNReal.ofReal (J x) ∂μ := by
      rw [← lintegral_indicator hGm, ← lintegral_indicator hDm]
      apply lintegral_congr
      intro x
      by_cases h : x ∈ D
      · rw [indicator_of_mem h, indicator_of_mem (hsub h)]
      · rw [indicator_of_not_mem h]
        by_cases hx : x ∈ G
        · simp [indicator_of_mem hx, hzero x h]
        · rw [indicator_of_not_mem hx]
    let c := expandWaitingClock τ
    let P := if τ < 1 then Ioi c else (∅ : Set ℝ)
    let F := P.indicator (fun _ => ENNReal.ofReal (c - b))
    let R x := ENNReal.ofReal (1 / (1 + b)) * ENNReal.ofReal (max 0 (x - b))
    have hPm : MeasurableSet P := by dsimp [P]; split_ifs <;> measurability
    have hJ x (hx : x ∈ D) : ENNReal.ofReal (J x) ≤ F x + R x := by
      have hx' : b < x := (waitingArrival_gt_iff ⟨hs.1.trans hσ.1, hσ1⟩).mp hx
      have hSx := (hSpecS x).2.mpr hx
      have heqS := (hSpecS x).1
      rw [min_eq_left hSx.le, min_eq_left (show σ ≤ waitingArrival x from hx.le)] at heqS
      have hvS : compactWaitingValue x (S x) = b := by
        rw [compactWaitingValue, if_pos hSx, heqS]
      by_cases hUx : U x < waitingArrival x
      · have hτx := (hSpecU x).2.mp hUx
        have hτ1 : τ < 1 := hτx.trans (compressWaitingClock_mem (le_max_left 0 x)).2
        have hc0 : b ≤ c := by
          rcases hστ.eq_or_lt with h | h
          · exact (congrArg expandWaitingClock h).le
          · exact (expandWaitingClock_lt hτ1 h).le
        have heqU := (hSpecU x).1
        rw [min_eq_left hUx.le, min_eq_left hτx.le] at heqU
        have hp : x ∈ P := by
          rw [show P = Ioi c from if_pos hτ1]
          exact (waitingArrival_gt_iff ⟨hs.1.trans hτ.1, hτ1⟩).mp hτx
        have hval : compactWaitingValue x (U x) = c := by
          rw [compactWaitingValue, if_pos hUx, heqU]
        rw [show J x = c - b by
          simp [J, hval, hvS, compactWaitingWeight, hUx, abs_of_nonneg (sub_nonneg.mpr hc0)],
          show F x = ENNReal.ofReal (c - b) from indicator_of_mem hp _]
        exact le_self_add
      · have hx0 : 0 ≤ x := hb.trans hx'.le
        have hh : J x = (x - b) / (1 + x) := by
          have hvU : compactWaitingValue x (U x) = x := by
            simp [compactWaitingValue, hUx, max_eq_right hx0]
          change |compactWaitingValue x (U x) - compactWaitingValue x (S x)| /
            compactWaitingWeight x (U x) = _
          rw [hvU, hvS, abs_of_nonneg (sub_nonneg.mpr hx'.le)]
          simp [compactWaitingWeight, hUx, max_eq_right hx0]
        rw [hh]
        refine le_trans ?_ le_add_self
        dsimp [R]
        rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (by positivity)),
          max_eq_right (sub_nonneg.mpr hx'.le)]
        apply ENNReal.ofReal_le_ofReal
        rw [one_div, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr hx'.le) (by positivity)
          (add_le_add_left hx'.le 1)
    have hF : (∫⁻ x, F x ∂μ) ≤ ENNReal.ofReal (Real.exp (-b) * Real.exp (-1)) := by
      by_cases hτ1 : τ < 1
      · have hc0 : 0 ≤ c := div_nonneg (hs.1.trans hτ.1) (sub_pos.mpr hτ1).le
        have hc : b ≤ c := by
          rcases hστ.eq_or_lt with h | h
          · simp [b, c, h]
          · exact (expandWaitingClock_lt hτ1 h).le
        change (∫⁻ x, P.indicator (fun _ => ENNReal.ofReal (c - b)) x ∂μ) ≤ _
        rw [lintegral_indicator_const hPm, show P = Ioi c from if_pos hτ1,
          expMeasure_survival zero_lt_one hc0, one_mul,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hc)]
        apply ENNReal.ofReal_le_ofReal
        have hq' := q_mul_exp_neg_le (c - b)
        calc
          _ = Real.exp (-b) * ((c - b) * Real.exp (-(c - b))) := by
            rw [mul_left_comm, ← Real.exp_add]
            congr 2
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hq' (Real.exp_pos _).le
      · simp [F, P, hτ1]
    have hR : (∫⁻ x, R x ∂μ) =
        ENNReal.ofReal (1 / (1 + b)) * ENNReal.ofReal (Real.exp (-b)) := by
      rw [show R = (fun x => ENNReal.ofReal (1 / (1 + b)) * ENNReal.ofReal (max 0 (x - b))) from rfl,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, expMeasure_one_residual hb]
    have hmF : Measurable F := measurable_const.indicator hPm
    have hbComp : expandWaitingClock s ≤ b := by
      rcases hσ.1.eq_or_lt with h | h
      · exact (congrArg expandWaitingClock h).le
      · exact (expandWaitingClock_lt hσ1 h).le
    have hcC : Real.exp (-1) + 1 / (1 + b) ≤ C :=
      add_le_add_left (one_div_le_one_div_of_le (by
        have heev : 0 ≤ expandWaitingClock s := div_nonneg hs.1 (sub_pos.mpr hs.2).le
        positivity) (add_le_add_left hbComp 1)) _
    rw [hiG]
    calc
      _ ≤ ∫⁻ x in D, (F x + R x) ∂μ := lintegral_mono_ae
        ((ae_restrict_iff' hDm).2 (ae_of_all μ hJ))
      _ ≤ ∫⁻ x, (F x + R x) ∂μ := by
        simpa only [Measure.restrict_univ] using
          (lintegral_mono_set (μ := μ) (f := fun x => F x + R x) (subset_univ D))
      _ = (∫⁻ x, F x ∂μ) + ∫⁻ x, R x ∂μ := lintegral_add_left hmF _
      _ ≤ ENNReal.ofReal (Real.exp (-b) * Real.exp (-1)) +
            ENNReal.ofReal (1 / (1 + b)) * ENNReal.ofReal (Real.exp (-b)) := add_le_add hF hR.le
      _ = ENNReal.ofReal (Real.exp (-1) + 1 / (1 + b)) * μ D := by
        rw [heqD, expMeasure_survival zero_lt_one hb, one_mul,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / (1 + b)),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul' (ENNReal.ofReal_le_ofReal hcC) (measure_mono hsub)
  · have hatt : ∀ x ∈ G, ENNReal.ofReal (J x) = 0 := fun x hx => by
      rw [hzero x (fun h => hGD ⟨x, hx, h⟩), ENNReal.ofReal_zero]
    rw [lintegral_congr_ae ((ae_restrict_iff' hGm).2 (ae_of_all μ hatt)), lintegral_zero]
    exact zero_le _

private theorem compactWaitingValue_eq_min x {t : ℝ} (ht : t ∈ Ico 0 1) :
    compactWaitingValue x t = min (expandWaitingClock t) (max 0 x) := by
  unfold compactWaitingValue
  split_ifs with h
  · exact (min_eq_left (((waitingArrival_gt_iff ht).mp h).le.trans
      (le_max_right 0 x))).symm
  · have hh : ¬ expandWaitingClock t < x := mt (waitingArrival_gt_iff ht).mpr h
    refine (min_eq_right (max_le ?_ (le_of_not_gt hh))).symm
    exact div_nonneg ht.1 (sub_pos.mpr ht.2).le

private theorem compactWaiting_early_stopped_bound {s t R : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (htR : t ≤ R) (hR : R < 1) :
    StoppedOscillationBound (expMeasure 1) compactWaitingFiltration
      compactWaitingValue compactWaitingValue compactWaitingWeight s t ((t - s) / (1 - R)^2) := by
  intro S U hS hU hSs hSU hUt G hG
  have hJ x : |compactWaitingValue x (U x) - compactWaitingValue x (S x)| ≤
      (t - s) / (1 - R)^2 := by
    have hsx : S x ∈ Ico (0 : ℝ) 1 := ⟨hs.trans (hSs x), ((hSU x).trans (hUt x)).trans_lt (htR.trans_lt hR)⟩
    have hux : U x ∈ Ico (0 : ℝ) 1 := ⟨hsx.1.trans (hSU x), (hUt x).trans_lt (htR.trans_lt hR)⟩
    have hm : expandWaitingClock (S x) ≤ expandWaitingClock (U x) := by
      rcases (hSU x).eq_or_lt with h | h
      · simp [h]
      · exact (expandWaitingClock_lt hux.2 h).le
    rw [compactWaitingValue_eq_min x hsx, compactWaitingValue_eq_min x hux,
      abs_of_nonneg (sub_nonneg.mpr (min_le_min_right _ hm))]
    calc
      _ ≤ expandWaitingClock (U x) - expandWaitingClock (S x) := by
        by_cases he : max 0 x ≤ expandWaitingClock (S x)
        · rw [min_eq_right he, min_eq_right (he.trans hm), sub_self]
          exact sub_nonneg.mpr hm
        · rw [min_eq_left (le_of_not_ge he)]
          exact sub_le_sub_right (min_le_left _ _) _
      _ = (U x - S x) / ((1 - U x) * (1 - S x)) := by
        unfold expandWaitingClock
        field_simp [(sub_pos.mpr hux.2).ne', (sub_pos.mpr hsx.2).ne']
        ring
      _ ≤ _ := by
        apply div_le_div₀ (sub_nonneg.mpr hst) (by linarith [hUt x, hSs x])
          (sq_pos_of_ne_zero (sub_pos.mpr hR).ne')
        rw [sq]
        have huR := (hUt x).trans htR
        have hsR := (hSU x).trans huR
        exact mul_le_mul (by linarith) (by linarith) (sub_nonneg.mpr hR.le)
          (sub_nonneg.mpr hux.2.le)
  have hP : (∫⁻ x in G, ENNReal.ofReal (|compactWaitingValue x (U x) -
      compactWaitingValue x (S x)| / intervalSup (compactWaitingWeight x) (S x) (U x)) ∂expMeasure 1)
      ≤ ∫⁻ _ in G, ENNReal.ofReal ((t - s) / (1 - R)^2) ∂expMeasure 1 := by
    apply lintegral_mono
    intro x
    change ENNReal.ofReal (|compactWaitingValue x (U x) - compactWaitingValue x (S x)| /
      intervalSup (compactWaitingWeight x) (S x) (U x)) ≤ _
    rw [compactWaiting_weight_interval x _ _ (hSU x)]
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (hJ x)
    apply (div_le_iff₀ (compactWaitingWeight_pos x _)).mpr
    have hh : 1 ≤ compactWaitingWeight x (U x) := by
      unfold compactWaitingWeight
      split_ifs <;> (first | rfl | exact le_add_of_nonneg_right (le_max_left _ _))
    simpa using mul_le_mul_of_nonneg_left hh (abs_nonneg
      (compactWaitingValue x (U x) - compactWaitingValue x (S x)))
  simpa using hP

private theorem compactWaiting_rate_lower_window {b : ℝ} (hb : 0 ≤ b) :
    Real.exp (-1) ≤ oscillationModulus (expMeasure 1) compactWaitingFiltration
      compactWaitingValue compactWaitingValue compactWaitingWeight
      (compressWaitingClock b) (compressWaitingClock (b + 1)) := by
  let μ := expMeasure 1
  haveI : IsProbabilityMeasure μ := isProbabilityMeasureExponential zero_lt_one
  let s := compressWaitingClock b
  let t := compressWaitingClock (b + 1)
  have hs := compressWaitingClock_mem hb
  have ht := compressWaitingClock_mem (by positivity : 0 ≤ b + 1)
  have hst := (compressWaitingClock_lt hb (lt_add_one b)).le
  let C := Real.exp (-1) + 1 / (1 + expandWaitingClock s)
  have hC : 0 ≤ C := by
    have h0 : 0 ≤ expandWaitingClock s := div_nonneg hs.1 (sub_pos.mpr hs.2).le
    dsimp [C]
    positivity
  change _ ≤ sInf {K | 0 ≤ K ∧ StoppedOscillationBound μ compactWaitingFiltration
    compactWaitingValue compactWaitingValue compactWaitingWeight s t K}
  refine le_csInf ⟨C, hC, compactWaiting_late_stopped_bound hs hst ht.2.le⟩ ?_
  intro B hB
  let G : Set ℝ := Ioi b
  have hGs : MeasurableSet[compactWaitingFiltration s] G := by
    refine ⟨measurableSet_Ioi, fun x y hx hy => ?_⟩
    have heq := expand_compressWaitingClock hb
    have hx' := (waitingArrival_gt_iff hs).mp hx
    have hy' := (waitingArrival_gt_iff hs).mp hy
    change expandWaitingClock (compressWaitingClock b) < x at hx'
    change expandWaitingClock (compressWaitingClock b) < y at hy'
    rw [heq] at hx' hy'
    exact iff_of_true hx' hy'
  let S : ℝ → ℝ := fun _ => s
  let U : ℝ → ℝ := fun _ => t
  have hS : IsStoppingTime compactWaitingFiltration S := isStoppingTime_const _ _
  have hU : IsStoppingTime compactWaitingFiltration U := isStoppingTime_const _ _
  have hG : MeasurableSet[hS.measurableSpace] G := by
    rwa [IsStoppingTime.measurableSpace_const]
  have hbnd := hB.2 S U hS hU (fun _ => le_rfl) (fun _ => hst) (fun _ => le_rfl) G hG
  let F : Set ℝ := Ioi (b + 1)
  have hseg : μ F ≤ ENNReal.ofReal B * μ G := by
    calc
      _ = ∫⁻ _ in F, (1 : ℝ≥0∞) ∂μ := by simp
      _ ≤ ∫⁻ x in F, ENNReal.ofReal
        (|compactWaitingValue x t - compactWaitingValue x s| /
          intervalSup (compactWaitingWeight x) s t) ∂μ := by
        apply lintegral_mono_ae
        refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all μ fun x hx => ?_)
        have hu : t < waitingArrival x := (waitingArrival_gt_iff ht).mpr
          (by rw [expand_compressWaitingClock (by positivity : 0 ≤ b + 1)]; exact hx)
        rw [compactWaiting_weight_interval x s t hst, compactWaitingValue, if_pos hu,
          compactWaitingValue, if_pos (hst.trans_lt hu), compactWaitingWeight, if_pos hu,
          expand_compressWaitingClock hb, expand_compressWaitingClock (by positivity : 0 ≤ b + 1)]
        simp
      _ ≤ _ := (lintegral_mono_set (show F ⊆ G from fun x hx => (lt_add_one b).trans hx)).trans hbnd
  rw [show μ F = ENNReal.ofReal (Real.exp (-(b + 1))) from by
      simpa using expMeasure_survival zero_lt_one (by positivity : 0 ≤ b + 1),
    show μ G = ENNReal.ofReal (Real.exp (-b)) from by
      simpa using expMeasure_survival zero_lt_one hb,
    ← ENNReal.ofReal_mul hB.1] at hseg
  have hr := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hB.1 (Real.exp_pos _).le)).mp hseg
  rw [neg_add, Real.exp_add, mul_comm] at hr
  exact le_of_mul_le_mul_right hr (Real.exp_pos _)

/-- The small-scale modulus for the compact waiting example equals e⁻¹. The
large post-arrival weight makes the residual-life contribution disappear on
the shrinking intervals near time one. -/
theorem compactWaiting_smallScaleModulus :
    smallScaleModulus
      (oscillationModulus (expMeasure 1) compactWaitingFiltration
        compactWaitingValue compactWaitingValue compactWaitingWeight) 0 1 = Real.exp (-1) := by
  let ρ := oscillationModulus (expMeasure 1) compactWaitingFiltration
    compactWaitingValue compactWaitingValue compactWaitingWeight
  let A := smallScaleBounds ρ 0 1
  have hup c (hc : Real.exp (-1) < c) : c ∈ A := by
    have hc0 := (Real.exp_pos _).trans hc
    let R := 1 - min (1 / 2) ((c - Real.exp (-1)) / 2)
    let B := (R + 1) / 2
    let δ := min (B - R) (c * (1 - B)^2)
    have hR0 : 0 ≤ R := by dsimp [R]; linarith [min_le_left (1 / 2 : ℝ) ((c - Real.exp (-1)) / 2)]
    have hR1 : R < 1 := sub_lt_self _ (lt_min (by norm_num) (by linarith))
    have hB1 : B < 1 := (div_lt_one (by norm_num)).2 (by linarith [hR1])
    have hδ : 0 < δ := lt_min (sub_pos.mpr ((lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith [hR1])))
      (mul_pos hc0 (sq_pos_of_ne_zero (sub_pos.mpr hB1).ne'))
    have hRc : Real.exp (-1) + (1 - R) ≤ c := by
      dsimp [R]
      linarith [min_le_right (1 / 2 : ℝ) ((c - Real.exp (-1)) / 2)]
    refine ⟨hc0.le, δ, hδ, fun s t hs hst ht hlen => ?_⟩
    have hInf0 : BddBelow {k | 0 ≤ k ∧ StoppedOscillationBound (expMeasure 1)
        compactWaitingFiltration compactWaitingValue compactWaitingValue compactWaitingWeight s t k} :=
      ⟨0, fun _ hk => hk.1⟩
    apply csInf_le hInf0
    refine ⟨hc0.le, ?_⟩
    by_cases hearly : s < R
    · have htB : t ≤ B := by linarith [min_le_left (B - R) (c * (1 - B)^2)]
      have he : (t - s) / (1 - B)^2 ≤ c :=
        (div_le_iff₀ (sq_pos_of_ne_zero (sub_pos.mpr hB1).ne')).2
          (hlen.trans (min_le_right (B - R) _))
      intro S U hS hU hSs hSU hUt G hG
      exact (compactWaiting_early_stopped_bound hs hst htB hB1 S U hS hU hSs hSU hUt G hG).trans
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal he) _)
    · rcases ht.eq_or_lt with htEq | htLt
      · by_cases hs1 : s < 1
        · have heq : 1 / (1 + expandWaitingClock s) = 1 - s := by
            unfold expandWaitingClock
            field_simp [(sub_pos.mpr hs1).ne']
          intro S U hS hU hSs hSU hUt G hG
          have hbound := compactWaiting_late_stopped_bound ⟨hs, hs1⟩ hst ht S U hS hU hSs hSU hUt G hG
          rw [heq] at hbound
          exact hbound.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by linarith)) _)
        · intro S U hS hU hSs hSU hUt G hG
          have hz x : S x = U x := by linarith [hSs x, hSU x, hUt x]
          simp [hz]
      · have hs1 := hst.trans_lt htLt
        have heq : 1 / (1 + expandWaitingClock s) = 1 - s := by
          unfold expandWaitingClock
          field_simp [(sub_pos.mpr hs1).ne']
        intro S U hS hU hSs hSU hUt G hG
        have hbound := compactWaiting_late_stopped_bound ⟨hs, hs1⟩ hst ht S U hS hU hSs hSU hUt G hG
        rw [heq] at hbound
        exact hbound.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by linarith)) _)
  have hlo c (hc : c ∈ A) : Real.exp (-1) ≤ c := by
    obtain ⟨_, h, hh, hm⟩ := hc
    let b := 1 / h
    have hb : 0 ≤ b := by dsimp [b]; positivity
    have hs := compressWaitingClock_mem hb
    have ht := compressWaitingClock_mem (by positivity : 0 ≤ b + 1)
    have hst := (compressWaitingClock_lt hb (lt_add_one b)).le
    have hmesh : compressWaitingClock (b + 1) - compressWaitingClock b ≤ h := by
      unfold compressWaitingClock
      have hrec : (b + 1) / (1 + (b + 1)) - b / (1 + b) =
          1 / ((1 + (b + 1)) * (1 + b)) := by
        field_simp [show (1 + (b + 1) : ℝ) ≠ 0 by positivity, show (1 + b : ℝ) ≠ 0 by positivity]
        ring
      rw [hrec, div_le_iff₀ (by positivity)]
      have hb' : h * b = 1 := by dsimp [b]; field_simp
      have hh' : (1 + (b + 1)) * (1 + b) ≥ b := by nlinarith
      exact hb'.symm.le.trans (mul_le_mul_of_nonneg_left hh' hh.le)
    exact (compactWaiting_rate_lower_window hb).trans (hm _ _ hs.1 hst ht.2.le hmesh)
  change sInf A = Real.exp (-1)
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    set c := (sInf A + Real.exp (-1)) / 2
    have hc : c ∈ A := hup c (by dsimp [c]; linarith)
    have hle := csInf_le ⟨Real.exp (-1), fun k hk => hlo k hk⟩ hc
    dsimp [c] at hle
    linarith
  · exact le_csInf ⟨_, hup _ (lt_add_of_pos_right _ zero_lt_one)⟩ hlo

/-- The endpoint model has small-scale modulus e⁻¹ and an infinite normalized
exponential moment at rate one. -/
theorem compactWaiting_endpoint_failure :
    smallScaleModulus
      (oscillationModulus (expMeasure 1) compactWaitingFiltration
        compactWaitingValue compactWaitingValue compactWaitingWeight) 0 1 = Real.exp (-1) ∧
    (∫⁻ x, ENNReal.ofReal (Real.exp (normalizedMaximum
      (compactWaitingValue x) (compactWaitingWeight x) 0 1)) ∂expMeasure 1) = ⊤ :=
  ⟨compactWaiting_smallScaleModulus, compactWaiting_exponentialMoment_infinite⟩

theorem compactWaitingValue_continuous (x : ℝ) : Continuous (compactWaitingValue x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t < 1
  · have hx : 0 ≤ max 0 x := le_max_left _ _
    have hclock : ContinuousAt expandWaitingClock t :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr ht).ne'
    have he : (fun s => min (expandWaitingClock s) (max 0 x)) =ᶠ[𝓝 t] compactWaitingValue x := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      by_cases hs0 : 0 ≤ s
      · exact (compactWaitingValue_eq_min x ⟨hs0, hs⟩).symm
      · have ha := (compressWaitingClock_mem hx).1
        have hsa : s < waitingArrival x := (lt_of_not_ge hs0).trans_le ha
        have hv : expandWaitingClock s ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (le_of_not_ge hs0) (sub_pos.mpr hs).le
        rw [compactWaitingValue, if_pos hsa, min_eq_left (hv.trans hx)]
    have hc : ContinuousAt (fun s => min (expandWaitingClock s) (max 0 x)) t :=
      hclock.min continuousAt_const
    exact hc.congr he
  · have h := (compressWaitingClock_mem (le_max_left 0 x)).2.trans_le (le_of_not_gt ht)
    have he : (fun _ : ℝ => max 0 x) =ᶠ[𝓝 t] compactWaitingValue x := by
      filter_upwards [Ioi_mem_nhds h] with s hs
      exact (if_neg (not_lt_of_ge hs.le) : compactWaitingValue x s = max 0 x).symm
    exact continuousAt_const.congr he

theorem compactWaitingValue_adapted (t : ℝ) :
    Measurable[compactWaitingFiltration t] (fun x => compactWaitingValue x t) := by
  have hmA : Measurable waitingArrival := by
    unfold waitingArrival compressWaitingClock
    exact (measurable_const.max measurable_id).div (measurable_const.add (measurable_const.max measurable_id))
  intro G hG
  refine ⟨?_, fun x y hx hy => ?_⟩
  · exact (Measurable.ite (measurableSet_lt measurable_const hmA) measurable_const
      (measurable_const.max measurable_id)) hG
  · simp [compactWaitingValue, hx, hy]

theorem compactWaitingWeight_adapted (t : ℝ) :
    Measurable[compactWaitingFiltration t] (fun x => compactWaitingWeight x t) := by
  have hmA : Measurable waitingArrival := by
    unfold waitingArrival compressWaitingClock
    exact (measurable_const.max measurable_id).div (measurable_const.add (measurable_const.max measurable_id))
  intro G hG
  refine ⟨?_, fun x y hx hy => ?_⟩
  · exact (Measurable.ite (measurableSet_lt measurable_const hmA) measurable_const
      (measurable_const.add (measurable_const.max measurable_id))) hG
  · simp [compactWaitingWeight, hx, hy]

theorem compactWaitingWeight_right_continuous (x t : ℝ) :
    ContinuousWithinAt (compactWaitingWeight x) (Ici t) t := by
  by_cases h : t < waitingArrival x
  · apply tendsto_const_nhds.congr'
    have hE : ∀ᶠ s in 𝓝[Ici t] t, s < waitingArrival x :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)
    exact hE.mono fun s hs => by simp [compactWaitingWeight, hs, h]
  · apply tendsto_const_nhds.congr'
    have hE : ∀ᶠ s in 𝓝[Ici t] t, t ≤ s := self_mem_nhdsWithin
    exact hE.mono fun s hs => by simp [compactWaitingWeight, h, not_lt_of_ge ((le_of_not_gt h).trans hs)]

theorem compactWaitingWeight_left_limit (x t : ℝ) :
    ∃ a, Tendsto (compactWaitingWeight x) (𝓝[<] t) (𝓝 a) := by
  by_cases h : waitingArrival x < t
  · refine ⟨1 + max 0 x, tendsto_const_nhds.congr' ?_⟩
    have hh : ∀ᶠ s in 𝓝[<] t, waitingArrival x < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)
    exact hh.mono fun s hs => by simp [compactWaitingWeight, not_lt_of_ge hs.le]
  · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    have hh : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
    exact hh.mono fun s hs => by simp [compactWaitingWeight, hs.trans_le (le_of_not_gt h)]

/-- The example meets the stopped BMO hypothesis with a finite bound. -/
theorem compactWaiting_global_stopped_bound :
    StoppedOscillationBound (expMeasure 1) compactWaitingFiltration
      compactWaitingValue compactWaitingValue compactWaitingWeight 0 1 (Real.exp (-1) + 1) := by
  simpa [expandWaitingClock] using
    compactWaiting_late_stopped_bound (s := 0) (t := 1) (by simp) zero_le_one le_rfl

end WeightedBMO
