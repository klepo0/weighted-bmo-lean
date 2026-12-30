import WeightedBMO.SharpMaximal
import WeightedBMO.ContinuousDoob

/-!
# `est.Smaximal` end to end

Khoa Lê, *Maximal inequalities, weighted BMO processes and the largest-jump normaliser*
(arXiv:2211.15550), Theorem 1.1, the two-sided estimate `est.Smaximal`:

  `(p-1)/(2p-1) ‖X^♯_T‖_p ≤ ‖sup_{t∈[0,T]} d(X_0, X_t)‖_p ≤ c_p p²/(p-1) ‖X^♯_T‖_p`.

The upper bound `estSmaximal_upper` bounds the maximal function of
`t ↦ d(X_0, X_t)` by the John--Nirenberg constant `c_p p` times `p/(p-1)` times
the `Lᵖ` norm of the terminal value of the dominating martingale; the lower
bound `estSmaximal_lower` bounds the sharp maximal function at the horizon by
`(2p-1)/(p-1)` times the maximal function, from the triangle-inequality step
and Doob's inequality for the martingale `t ↦ E_t d(X_0, X_T)`.

The bookkeeping between the two formulations of the supremum is
`ofReal_intervalSup_le_supOn`: on each time `t` of `[0,T]` the interval
supremum used by the John--Nirenberg estimate is at most the dyadic supremum
`supOn` used by the continuous-time Doob step, provided the dominating process
is right-continuous.

`estSmaximal_upper` assembles the three pieces: the weighted BMO bound
`weightedBMOOfSharpMaximal`, the John--Nirenberg inequality
`sharpMaximal_eLpNorm_le` with the weight `2ψ`, and Doob's step
`eLpNorm_supOn_le`.  The sharp maximal function `ψ` is a hypothesis; in the
paper `ψ = X^♯_{·,T}` and `M = 2 E_· X^♯_T`, so `M_T = 2 X^♯_T` and the
constant `c_p p²/(p-1)` becomes `2 c_p p²/(p-1)`, as in `est.Smaximal`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace WeightedBMO

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ m}

omit m in
/-- An interval supremum dominated by a right-continuous process is bounded by
the dyadic supremum of that process. -/
theorem ofReal_intervalSup_le_supOn {M : ℝ → Ω → ℝ} {f : Ω → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hcont : ∀ ω, ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s => M s ω) (Ici t) t)
    (hf0 : ∀ ω t, t ∈ Icc 0 T → 0 ≤ f ω t)
    (hle : ∀ ω t, t ∈ Icc 0 T → f ω t ≤ M t ω) (ω : Ω) :
    ENNReal.ofReal (intervalSup (f ω) 0 T) ≤ supOn M T ω := by
  rcases eq_or_ne (supOn M T ω) ⊤ with htop | htop
  · simp [htop]
  · have hbound : ∀ x ∈ f ω '' Icc 0 T, x ≤ (supOn M T ω).toReal := by
      rintro _ ⟨u, hu, rfl⟩
      have h1 : ENNReal.ofReal (M u ω) ≤ supOn M T ω :=
        ofReal_le_supOn hT hcont hu ω
      have h2 : ENNReal.ofReal (f ω u) ≤ supOn M T ω :=
        (ENNReal.ofReal_le_ofReal (hle ω u hu)).trans h1
      have h3 : (ENNReal.ofReal (f ω u)).toReal ≤ (supOn M T ω).toReal :=
        ENNReal.toReal_mono htop h2
      rwa [ENNReal.toReal_ofReal (hf0 ω u hu)] at h3
    have hs : intervalSup (f ω) 0 T = sSup (f ω '' Icc 0 T) := rfl
    rw [hs, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (Real.sSup_le hbound (by positivity))

/-- **`est.Smaximal`, right-hand side, end to end.**  With the sharp maximal
function `ψ` supplied as a hypothesis and the paper's weight `2ψ` dominated by a
nonnegative right-continuous martingale `M`, the maximal function of the path
`t ↦ d(X_0, X_t)` is bounded by `c_p p · p/(p-1)` times `‖M_T‖_p`.  In the
paper `ψ = X^♯_{·,T}` and `M = 2 E_· X^♯_T`, so `M_T = 2 X^♯_T` and the constant
becomes `2 c_p p²/(p-1)`. -/
theorem estSmaximal_upper {E : Type*} [PseudoMetricSpace E]
    (X Xl : Ω → ℝ → E) (ψ : Ω → ℝ → ℝ) (M : ℝ → Ω → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hℱ : RightContinuousFiltration ℱ)
    (hψpos : ∀ ω t, t ∈ Icc 0 T → 0 < ψ ω t)
    (hψmeas : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => ψ ω t))
    (hdom : ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
      ∀ G : Set Ω, MeasurableSet[hS.measurableSpace] G →
        (∫ ω in G, dist (X ω (U ω)) (X ω T) ∂μ) ≤ ∫ ω in G, ψ ω (S ω) ∂μ)
    (hdomL : ∀ (S : Ω → ℝ) (hS : IsStoppingTime ℱ S),
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ T) →
      ∀ G : Set Ω, MeasurableSet[hS.measurableSpace] G →
        (∫ ω in G, dist (Xl ω (S ω)) (X ω T) ∂μ) ≤ ∫ ω in G, ψ ω (S ω) ∂μ)
    (hdata : ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
      Measurable[hS.measurableSpace] (fun ω => ψ ω (S ω)) ∧
      Measurable[m] (fun ω => |dist (X ω 0) (X ω (U ω)) - dist (X ω 0) (Xl ω (S ω))|) ∧
      Integrable (fun ω => |dist (X ω 0) (X ω (U ω)) - dist (X ω 0) (Xl ω (S ω))|) μ ∧
      Integrable (fun ω => dist (X ω (U ω)) (X ω T)) μ ∧
      Integrable (fun ω => dist (Xl ω (S ω)) (X ω T)) μ ∧
      Integrable (fun ω => ψ ω (S ω)) μ)
    (mv : ∀ u ∈ Icc 0 T, Measurable[ℱ u] (fun ω => dist (X ω 0) (X ω u)))
    (cX : ∀ ω u, u ∈ Ico 0 T → ContinuousWithinAt (X ω) (Ici u) u)
    (lX : ∀ ω u, u ∈ Ioc 0 T → Tendsto (X ω) (𝓝[<] u) (𝓝 (Xl ω u)))
    (cw : ∀ ω u, u ∈ Ico 0 T → ContinuousWithinAt (ψ ω) (Ici u) u)
    (lw : ∀ ω u, u ∈ Ioc 0 T → ∃ l, Tendsto (ψ ω) (𝓝[<] u) (𝓝 l))
    (hM : Martingale M ℱ μ) (hMmeas : ∀ t, Measurable (M t)) (hM0 : ∀ t ω, 0 ≤ M t ω)
    (hMc : ∀ ω, ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s => M s ω) (Ici t) t)
    (hwt : ∀ ω t, t ∈ Icc 0 T → 2 * ψ ω t ≤ M t ω)
    {p : ℝ} (hp : 1 < p) :
    eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (goodLambdaConstant p * (p / (p - 1))) *
        eLpNorm (M T) (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  -- (1) the Johnson--Nirenberg bound with the weight `2ψ`
  have hJN := sharpMaximal_eLpNorm_le (ℱ := ℱ) (a := 0) (p := p) X Xl ψ hT hℱ hψpos hψmeas
    hdom hdomL hdata mv cX lX cw lw hp0 (E₀ := univ) MeasurableSet.univ
  -- (2) the sup of the weight is dominated by the dyadic sup of `M`
  have hbdd : ∀ ω, BddAbove ((fun u => 2 * ψ ω u) '' Icc 0 T) := by
    intro ω
    obtain ⟨d, hd⟩ := cadlag_bounded (cw ω) (lw ω)
    refine ⟨2 * d, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self (ψ ω u)).trans (hd (mem_image_of_mem _ hu))) (by norm_num)
  have hf0 : ∀ ω t, t ∈ Icc 0 T → 0 ≤ 2 * ψ ω t := fun ω t ht =>
    (mul_pos (by norm_num) (hψpos ω t ht)).le
  have hpt : ∀ ω, ENNReal.ofReal (intervalSup (fun u => 2 * ψ ω u) 0 T) ≤ supOn M T ω :=
    fun ω => ofReal_intervalSup_le_supOn hT hMc hf0 hwt ω
  have hInt0 : ∀ ω, 0 ≤ intervalSup (fun u => 2 * ψ ω u) 0 T := fun ω =>
    (hf0 ω 0 ⟨le_rfl, hT⟩).trans (le_intervalSup (hbdd ω) ⟨le_rfl, hT⟩)
  have hbridge : eLpNorm (fun ω => intervalSup (fun u => 2 * ψ ω u) 0 T) (ENNReal.ofReal p) μ ≤
      eLpNorm (supOn M T) (ENNReal.ofReal p) μ := by
    have hA : eLpNorm (fun ω => intervalSup (fun u => 2 * ψ ω u) 0 T) (ENNReal.ofReal p) μ =
        (∫⁻ ω, ENNReal.ofReal ((intervalSup (fun u => 2 * ψ ω u) 0 T) ^ p) ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
      congr 1
      apply lintegral_congr
      intro ω
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hInt0 ω),
        ENNReal.ofReal_rpow_of_nonneg (hInt0 ω) hp0.le]
    have hB : eLpNorm (supOn M T) (ENNReal.ofReal p) μ =
        (∫⁻ ω, (supOn M T ω) ^ p ∂μ) ^ (1 / p) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
      simp
    have hstep : ∫⁻ ω, ENNReal.ofReal ((intervalSup (fun u => 2 * ψ ω u) 0 T) ^ p) ∂μ
        ≤ ∫⁻ ω, (supOn M T ω) ^ p ∂μ := by
      calc ∫⁻ ω, ENNReal.ofReal ((intervalSup (fun u => 2 * ψ ω u) 0 T) ^ p) ∂μ
          = ∫⁻ ω, (ENNReal.ofReal (intervalSup (fun u => 2 * ψ ω u) 0 T)) ^ p ∂μ := by
            apply lintegral_congr
            intro ω
            exact (ENNReal.ofReal_rpow_of_nonneg (hInt0 ω) hp0.le).symm
        _ ≤ ∫⁻ ω, (supOn M T ω) ^ p ∂μ :=
            lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpt ω) hp0.le
    rw [hA, hB]
    exact ENNReal.rpow_le_rpow (z := 1 / p) hstep (by positivity)
  -- (3) Doob's step
  have hDoob := eLpNorm_supOn_le hMmeas hM hM0 hT hp
  -- (4) assemble
  rw [Measure.restrict_univ] at hJN
  calc eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T) (ENNReal.ofReal p) μ
      ≤ ENNReal.ofReal (goodLambdaConstant p) *
          eLpNorm (fun ω => intervalSup (fun u => 2 * ψ ω u) 0 T) (ENNReal.ofReal p) μ := hJN
    _ ≤ ENNReal.ofReal (goodLambdaConstant p) * eLpNorm (supOn M T) (ENNReal.ofReal p) μ :=
        mul_le_mul_left' hbridge _
    _ ≤ ENNReal.ofReal (goodLambdaConstant p) *
          (ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) (ENNReal.ofReal p) μ) :=
        mul_le_mul_left' hDoob _
    _ = ENNReal.ofReal (goodLambdaConstant p * (p / (p - 1))) *
          eLpNorm (M T) (ENNReal.ofReal p) μ := by
        have hC : 0 ≤ goodLambdaConstant p := by
          unfold goodLambdaConstant
          positivity
        rw [ENNReal.ofReal_mul hC]
        ring

omit [IsFiniteMeasure μ] in
/-- An `eLpNorm` bound transfers from an interval supremum to a dyadic
supremum that dominates it pointwise. -/
theorem eLpNorm_intervalSup_le_supOn {M : ℝ → Ω → ℝ} {f : Ω → ℝ → ℝ} {T p : ℝ}
    (hT : 0 ≤ T) (hb : ∀ ω, BddAbove (f ω '' Icc 0 T))
    (hf0 : ∀ ω t, t ∈ Icc 0 T → 0 ≤ f ω t)
    (hpt : ∀ ω, ENNReal.ofReal (intervalSup (f ω) 0 T) ≤ supOn M T ω) (hp : 0 < p) :
    eLpNorm (fun ω => intervalSup (f ω) 0 T) (ENNReal.ofReal p) μ ≤
      eLpNorm (supOn M T) (ENNReal.ofReal p) μ := by
  have hP0 : ∀ ω, 0 ≤ intervalSup (f ω) 0 T := fun ω =>
    (hf0 ω 0 ⟨le_rfl, hT⟩).trans (le_intervalSup (hb ω) ⟨le_rfl, hT⟩)
  have hA : eLpNorm (fun ω => intervalSup (f ω) 0 T) (ENNReal.ofReal p) μ =
      (∫⁻ ω, ENNReal.ofReal ((intervalSup (f ω) 0 T) ^ p) ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
    congr 1
    apply lintegral_congr
    intro ω
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hP0 ω),
      ENNReal.ofReal_rpow_of_nonneg (hP0 ω) hp.le]
  have hB : eLpNorm (supOn M T) (ENNReal.ofReal p) μ =
      (∫⁻ ω, (supOn M T ω) ^ p ∂μ) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp)
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le]
    simp
  have hstep : ∫⁻ ω, ENNReal.ofReal ((intervalSup (f ω) 0 T) ^ p) ∂μ ≤
      ∫⁻ ω, (supOn M T ω) ^ p ∂μ := by
    calc ∫⁻ ω, ENNReal.ofReal ((intervalSup (f ω) 0 T) ^ p) ∂μ
        = ∫⁻ ω, (ENNReal.ofReal (intervalSup (f ω) 0 T)) ^ p ∂μ := by
          apply lintegral_congr
          intro ω
          exact (ENNReal.ofReal_rpow_of_nonneg (hP0 ω) hp.le).symm
      _ ≤ ∫⁻ ω, (supOn M T ω) ^ p ∂μ :=
          lintegral_mono fun ω => ENNReal.rpow_le_rpow (hpt ω) hp.le
  rw [hA, hB]
  exact ENNReal.rpow_le_rpow (z := 1 / p) hstep (by positivity)

/-- **`est.Smaximal`, left-hand side.**  If the sharp maximal function at the
horizon, `Ψ`, is dominated by the maximum of the path plus the maximum of a
nonnegative right-continuous martingale `N` with terminal value
`d(X_0, X_T)` — the paper's triangle-inequality step — then

  `(p-1)/(2p-1) ‖Ψ‖_p ≤ ‖sup_{t∈[0,T]} d(X_0, X_t)‖_p`.

In the paper `Ψ = X^♯_T` and `N_t = E_t d(X_0, X_T)`.  Note that `Ψ` is a
single random variable, not the terminal value of a weight process: in the
paper the weight of `est.upperbound` is `E_t X^♯_{t,T}`, whose value at `T` is
`E_T d(X_{T-}, X_T)`, not `X^♯_T`. -/
theorem estSmaximal_lower {E : Type*} [PseudoMetricSpace E]
    (X : Ω → ℝ → E) (Ψ : Ω → ℝ) (N : ℝ → Ω → ℝ) {T : ℝ} (hT : 0 ≤ T)
    (mv : ∀ u ∈ Icc 0 T, Measurable (fun ω => dist (X ω 0) (X ω u)))
    (cX : ∀ ω u, u ∈ Ico 0 T →
      ContinuousWithinAt (fun s => dist (X ω 0) (X ω s)) (Ici u) u)
    (hAb : ∀ ω, BddAbove ((fun u => dist (X ω 0) (X ω u)) '' Icc 0 T))
    (hN : Martingale N ℱ μ) (hNmeas : ∀ t, Measurable (N t)) (hN0 : ∀ t ω, 0 ≤ N t ω)
    (hNc : ∀ ω, ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s => N s ω) (Ici t) t)
    (hNb : ∀ ω, BddAbove ((fun u => N u ω) '' Icc 0 T))
    (hNT : N T =ᵐ[μ] fun ω => dist (X ω 0) (X ω T))
    (hΨ0 : ∀ ω, 0 ≤ Ψ ω)
    (hΨ : ∀ ω, Ψ ω ≤ intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T +
      intervalSup (fun u => N u ω) 0 T)
    {p : ℝ} (hp : 1 < p) :
    ENNReal.ofReal ((p - 1) / (2 * p - 1)) *
        eLpNorm Ψ (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
        (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  have hp'0 : 0 < p / (p - 1) := div_pos hp0 (by linarith)
  have hAmeas : Measurable (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T) :=
    measurable_intervalSup hT hAb mv cX
  have hBmeas : Measurable (fun ω => intervalSup (fun u => N u ω) 0 T) :=
    measurable_intervalSup hT hNb (fun u _ => hNmeas u) (fun ω u hu => hNc ω u hu)
  have hA0 : ∀ ω, 0 ≤ intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T := fun ω =>
    dist_nonneg.trans (le_intervalSup (hAb ω) ⟨le_rfl, hT⟩)
  have hB0 : ∀ ω, 0 ≤ intervalSup (fun u => N u ω) 0 T := fun ω =>
    (hN0 0 ω).trans (le_intervalSup (hNb ω) ⟨le_rfl, hT⟩)
  -- (1) pointwise domination and Minkowski
  have h1 : eLpNorm Ψ (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T +
        intervalSup (fun u => N u ω) 0 T) (ENNReal.ofReal p) μ := by
    apply eLpNorm_mono
    intro ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hΨ0 ω),
      abs_of_nonneg (add_nonneg (hA0 ω) (hB0 ω))]
    exact hΨ ω
  have h2 : eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T +
        intervalSup (fun u => N u ω) 0 T) (ENNReal.ofReal p) μ ≤
      eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
          (ENNReal.ofReal p) μ +
        eLpNorm (fun ω => intervalSup (fun u => N u ω) 0 T) (ENNReal.ofReal p) μ := by
    have h := eLpNorm_add_le (μ := μ) (p := ENNReal.ofReal p)
      (f := fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
      (g := fun ω => intervalSup (fun u => N u ω) 0 T)
      (hAmeas.aestronglyMeasurable (μ := μ)) (hBmeas.aestronglyMeasurable (μ := μ))
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le)
    simpa [Pi.add_apply] using h
  -- (2) Doob for the martingale `N`
  have h3 : eLpNorm (fun ω => intervalSup (fun u => N u ω) 0 T) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) *
        eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
          (ENNReal.ofReal p) μ := by
    refine (eLpNorm_intervalSup_le_supOn (M := fun t ω => N t ω) hT hNb (fun ω t _ => hN0 t ω) ?_ hp0).trans ?_
    · intro ω
      exact ofReal_intervalSup_le_supOn (f := fun ω t => N t ω) (M := fun t ω => N t ω)
        hT hNc (fun ω t _ => hN0 t ω) (fun _ _ _ => le_rfl) ω
    · refine (eLpNorm_supOn_le hNmeas hN hN0 hT hp).trans ?_
      rw [eLpNorm_congr_ae hNT]
      refine mul_le_mul_left' ?_ _
      apply eLpNorm_mono
      intro ω
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg dist_nonneg,
        abs_of_nonneg (hA0 ω)]
      exact le_intervalSup (hAb ω) ⟨hT, le_rfl⟩
  -- (3) the constants
  have hp1ne : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2pne : (2 * (p : ℝ) - 1) ≠ 0 := by linarith
  have hcoef_real : 1 + p / (p - 1) = (2 * p - 1) / (p - 1) := by
    field_simp
    ring
  have hcoef : (1 : ℝ≥0∞) + ENNReal.ofReal (p / (p - 1)) =
      ENNReal.ofReal ((2 * p - 1) / (p - 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hp'0.le, hcoef_real]
  have hprod : ENNReal.ofReal ((p - 1) / (2 * p - 1)) *
      ENNReal.ofReal ((2 * p - 1) / (p - 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith : (0:ℝ) ≤ p - 1)
      (by linarith : (0:ℝ) ≤ 2 * p - 1))]
    have h : (p - 1) / (2 * p - 1) * ((2 * p - 1) / (p - 1)) = 1 := by
      field_simp
    rw [h, ENNReal.ofReal_one]
  have hmain : eLpNorm Ψ (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 * p - 1) / (p - 1)) *
        eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
          (ENNReal.ofReal p) μ := by
    calc eLpNorm Ψ (ENNReal.ofReal p) μ
        ≤ eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T +
            intervalSup (fun u => N u ω) 0 T) (ENNReal.ofReal p) μ := h1
      _ ≤ eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
              (ENNReal.ofReal p) μ +
            eLpNorm (fun ω => intervalSup (fun u => N u ω) 0 T) (ENNReal.ofReal p) μ := h2
      _ ≤ eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
              (ENNReal.ofReal p) μ +
            ENNReal.ofReal (p / (p - 1)) *
              eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
                (ENNReal.ofReal p) μ := add_le_add le_rfl h3
      _ = (1 + ENNReal.ofReal (p / (p - 1))) *
            eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
              (ENNReal.ofReal p) μ := by rw [add_mul, one_mul]
      _ = ENNReal.ofReal ((2 * p - 1) / (p - 1)) *
            eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
              (ENNReal.ofReal p) μ := by rw [hcoef]
  have hfinal := mul_le_mul_left' hmain (ENNReal.ofReal ((p - 1) / (2 * p - 1)))
  rwa [← mul_assoc, hprod, one_mul] at hfinal


/-- The reverse optional sharp maximal estimate, equation (1.9). The
hypothesis is the simultaneous domination obtained from the stopped triangle
inequality and the optional section theorem. -/
theorem optionalSharp_reverse {E : Type*} [PseudoMetricSpace E]
    (X : Ω → ℝ → E) (a : Ω → ℝ → ℝ) (N : ℝ → Ω → ℝ) {T p : ℝ}
    (hT : 0 ≤ T) (hp : 1 < p) (hN : Martingale N ℱ μ)
    (hm : ∀ t, Measurable (N t)) (hn : ∀ t ω, 0 ≤ N t ω)
    (hc : ∀ ω t, t ∈ Ico 0 T → ContinuousWithinAt (fun s => N s ω) (Ici t) t)
    (hNb : ∀ ω, BddAbove ((fun t => N t ω) '' Icc 0 T))
    (hDm : Measurable (fun ω => intervalSup (fun t => dist (X ω 0) (X ω t)) 0 T))
    (hNT : N T =ᵐ[μ] fun ω => intervalSup (fun t => dist (X ω 0) (X ω t)) 0 T)
    (ha : ∀ ω t, t ∈ Icc 0 T → 0 ≤ a ω t)
    (hdom : ∀ᵐ ω ∂μ, ∀ t ∈ Icc 0 T, a ω t ≤
      intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T + N t ω) :
    eLpNorm (fun ω => intervalSup (a ω) 0 T) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal ((2 * p - 1) / (p - 1)) *
        eLpNorm (fun ω => intervalSup (fun t => dist (X ω 0) (X ω t)) 0 T)
          (ENNReal.ofReal p) μ := by
  let D ω := intervalSup (fun t => dist (X ω 0) (X ω t)) 0 T
  let M ω := intervalSup (fun t => N t ω) 0 T
  have hMm : Measurable M :=
    measurable_intervalSup hT hNb (fun t _ => hm t) hc
  have hcomp : ∀ᵐ ω ∂μ, ‖intervalSup (a ω) 0 T‖ ≤ D ω + M ω := by
    filter_upwards [hdom] with ω hω
    have hle t (ht : t ∈ Icc 0 T) : a ω t ≤ D ω + M ω :=
      (hω t ht).trans (add_le_add_left (le_intervalSup (hNb ω) ht) _)
    have hb : BddAbove (a ω '' Icc 0 T) := ⟨D ω + M ω, by
      rintro _ ⟨t, ht, rfl⟩
      exact hle t ht⟩
    have h0 := (ha ω 0 (left_mem_Icc.mpr hT)).trans
      (le_intervalSup hb (left_mem_Icc.mpr hT))
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact intervalSup_le hT hle
  have hdoob : eLpNorm M (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm D (ENNReal.ofReal p) μ :=
    (eLpNorm_intervalSup_le_supOn (M := N) hT hNb (fun ω t _ => hn t ω)
      (ofReal_intervalSup_le_supOn hT hc (fun ω t _ => hn t ω) (fun _ _ _ => le_rfl))
      (zero_lt_one.trans hp)).trans (eLpNorm_supOn_le_of_terminal hm hN hn hT hNT hp)
  exact eLpNorm_le_of_add_doob hp hDm.aestronglyMeasurable hMm.aestronglyMeasurable hcomp hdoob

end WeightedBMO
