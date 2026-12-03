import WeightedBMO.EstSmax01
import WeightedBMO.EstSmaximal
import WeightedBMO.EstX2X3
import WeightedBMO.SharpMaximalProcess

/-!
# Theorem 1.1 with the repaired sharp-process construction

The first three estimates use the normalizer `sharpNormalizer B D = B + D`.
In the paper, `B = E_t Y_{t,τ}`, where `Y` is the right-open rational sharp grid,
and `D` is the running jump supremum.  The associated BMO weight is
`sharpWeight B D ε = 2(B+D) + ε`; here the strict positivity is carried by
`hBpos`, as in the unregularized exposition.  The hypotheses `hdom`, `hdomL`,
and `hdata` are precisely the stopping-time bundle for this normalizer.

The last two estimates use a separate terminal-sharp weight `ψ`, its terminal
random variable `Ψ`, and martingales `M`, `N`.  Keeping these objects separate is
essential: `B+D` need not be a supermartingale, and the initial value of the
right-open `B` need not equal the terminal-sharp expectation used by `Smax01`.

The explicit RCLL, adaptedness, and domination properties are hypotheses.
`SharpMaximalProcess.lean` constructs the right-open grid and the jump/normalizer
objects, but mathlib does not provide the Dellacherie--Meyer RCLL modification or
continuous-time optional sampling needed to discharge the complete construction
from `X` alone.  No extra axioms or proof holes are introduced.

## Constants

The first three conjuncts have the same constants as the manuscript, with
`sharpNormalizer B D` in their normalizers.  The `Smaximal` and `Smax01`
conjuncts retain the terminal-martingale argument and its original constants.
`goodLambdaConstant p = p c_p`, `2 * goodLambdaConstant p = 2 c_p p`, and
`exponentialBound` is the manuscript's `M`.  The norm is
`eLpNorm · (ENNReal.ofReal p) μ`; unlike the manuscript's range of parameters,
`0 ≤ T` is allowed here.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace WeightedBMO

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ m}

omit [IsProbabilityMeasure μ] in
/-- `eLpNorm` of a pointwise doubled real function. -/
private theorem eLpNorm_two_mul {f : Ω → ℝ} {p : ℝ} :
    eLpNorm (fun ω => 2 * f ω) (ENNReal.ofReal p) μ =
      ENNReal.ofReal 2 * eLpNorm f (ENNReal.ofReal p) μ := by
  rw [show (fun ω => 2 * f ω) = (2 : ℝ) • f from rfl, eLpNorm_const_smul,
    Real.enorm_eq_ofReal_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]

/-- `ofReal A * (ofReal 2 * x) = ofReal (2 * A) * x`. -/
private theorem ofReal_mul_ofReal_two_mul {A : ℝ} (hA : 0 ≤ A) (x : ℝ≥0∞) :
    ENNReal.ofReal A * (ENNReal.ofReal 2 * x) = ENNReal.ofReal (2 * A) * x := by
  rw [← mul_assoc, ← ENNReal.ofReal_mul hA, mul_comm A 2]

/-- On a probability measure the `L^p` norm of the constant `1` is `1`; this is
what turns the finite-measure forms of `est.X2` and `est.X3` into the paper's
bare constants. -/
private theorem eLpNorm_one {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun _ : Ω => (1:ℝ)) (ENNReal.ofReal q) μ = 1 := by
  rw [eLpNorm_const' (1:ℝ) (ENNReal.ofReal_ne_zero_iff.mpr hq) ENNReal.ofReal_ne_top,
    measure_univ]
  simp

set_option maxHeartbeats 1200000 in
/-- **Theorem 1.1** (`cor.maximaldagger`) end to end: the five displayed
estimates, from one set of hypotheses. -/
theorem cor_maximaldagger {E : Type*} [PseudoMetricSpace E]
    (X Xl : Ω → ℝ → E) (B D ψ : Ω → ℝ → ℝ) (Ψ : Ω → ℝ) (M N : ℝ → Ω → ℝ)
    {T : ℝ} (hT : 0 ≤ T)
    (hℱ : RightContinuousFiltration ℱ)
    (hBpos : ∀ ω t, t ∈ Icc 0 T → 0 < B ω t)
    (hBmeas : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => B ω t))
    (hDnonneg : ∀ ω t, t ∈ Icc 0 T → 0 ≤ D ω t)
    (hDmeas : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => D ω t))
    (hψpos : ∀ ω t, t ∈ Icc 0 T → 0 < ψ ω t)
    (hψmeas : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => ψ ω t))
    (hdom : ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
      ∀ G : Set Ω, MeasurableSet[hS.measurableSpace] G →
        (∫ ω in G, dist (X ω (U ω)) (X ω T) ∂μ) ≤
          ∫ ω in G, sharpNormalizer B D ω (S ω) ∂μ)
    (hdomL : ∀ (S : Ω → ℝ) (hS : IsStoppingTime ℱ S),
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ T) →
      ∀ G : Set Ω, MeasurableSet[hS.measurableSpace] G →
        (∫ ω in G, dist (Xl ω (S ω)) (X ω T) ∂μ) ≤
          ∫ ω in G, sharpNormalizer B D ω (S ω) ∂μ)
    (hdata : ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
      Measurable[hS.measurableSpace] (fun ω => sharpNormalizer B D ω (S ω)) ∧
      Measurable[m] (fun ω => |dist (X ω 0) (X ω (U ω)) - dist (X ω 0) (Xl ω (S ω))|) ∧
      Integrable (fun ω => |dist (X ω 0) (X ω (U ω)) - dist (X ω 0) (Xl ω (S ω))|) μ ∧
      Integrable (fun ω => dist (X ω (U ω)) (X ω T)) μ ∧
      Integrable (fun ω => dist (Xl ω (S ω)) (X ω T)) μ ∧
      Integrable (fun ω => sharpNormalizer B D ω (S ω)) μ)
    (hdomTerminal : ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ U ω) → (∀ ω, U ω ≤ T) →
      ∀ G : Set Ω, MeasurableSet[hS.measurableSpace] G →
        (∫ ω in G, dist (X ω (U ω)) (X ω T) ∂μ) ≤ ∫ ω in G, ψ ω (S ω) ∂μ)
    (hdomLTerminal : ∀ (S : Ω → ℝ) (hS : IsStoppingTime ℱ S),
      (∀ ω, 0 ≤ S ω) → (∀ ω, S ω ≤ T) →
      ∀ G : Set Ω, MeasurableSet[hS.measurableSpace] G →
        (∫ ω in G, dist (Xl ω (S ω)) (X ω T) ∂μ) ≤ ∫ ω in G, ψ ω (S ω) ∂μ)
    (hdataTerminal : ∀ (S U : Ω → ℝ) (hS : IsStoppingTime ℱ S), IsStoppingTime ℱ U →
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
    (cB : ∀ ω u, u ∈ Ico 0 T → ContinuousWithinAt (B ω) (Ici u) u)
    (lB : ∀ ω u, u ∈ Ioc 0 T → ∃ l, Tendsto (B ω) (𝓝[<] u) (𝓝 l))
    (cD : ∀ ω u, u ∈ Ico 0 T → ContinuousWithinAt (D ω) (Ici u) u)
    (lD : ∀ ω u, u ∈ Ioc 0 T → ∃ l, Tendsto (D ω) (𝓝[<] u) (𝓝 l))
    (cw : ∀ ω u, u ∈ Ico 0 T → ContinuousWithinAt (ψ ω) (Ici u) u)
    (lw : ∀ ω u, u ∈ Ioc 0 T → ∃ l, Tendsto (ψ ω) (𝓝[<] u) (𝓝 l))
    (hψbdd : ∀ ω, BddAbove ((fun t => 2 * ψ ω t) '' Icc 0 T))
    (hψ : Supermartingale (fun t ω => ψ ω t) ℱ μ)
    (hM : Martingale M ℱ μ) (hMmeas : ∀ t, Measurable (M t)) (hM0 : ∀ t ω, 0 ≤ M t ω)
    (hMc : ∀ ω, ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s => M s ω) (Ici t) t)
    (hwt : ∀ ω t, t ∈ Icc 0 T → 2 * ψ ω t ≤ M t ω)
    (hMΨ : M T =ᵐ[μ] fun ω => 2 * Ψ ω)
    (hAb : ∀ ω, BddAbove ((fun u => dist (X ω 0) (X ω u)) '' Icc 0 T))
    (hN : Martingale N ℱ μ) (hNmeas : ∀ t, Measurable (N t)) (hN0 : ∀ t ω, 0 ≤ N t ω)
    (hNc : ∀ ω, ∀ t ∈ Ico 0 T, ContinuousWithinAt (fun s => N s ω) (Ici t) t)
    (hNb : ∀ ω, BddAbove ((fun u => N u ω) '' Icc 0 T))
    (hNT : N T =ᵐ[μ] fun ω => dist (X ω 0) (X ω T))
    (hΨ0 : ∀ ω, 0 ≤ Ψ ω)
    (hΨ : ∀ ω, Ψ ω ≤ intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T +
      intervalSup (fun u => N u ω) 0 T) :
    -- `est.upperbound`
    (∀ p : ℝ, 0 < p →
        eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
          (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (2 * goodLambdaConstant p) *
            eLpNorm (fun ω => intervalSup (fun t => sharpNormalizer B D ω t) 0 T)
              (ENNReal.ofReal p) μ) ∧
    -- `est.X2`
    (∀ (ε : ℝ), 0 < ε → ∀ p : ℝ, 0 < p →
        eLpNorm (fun ω => intervalSup (fun t => dist (X ω 0) (X ω t) /
          (ε + intervalSup (fun s => sharpNormalizer B D ω s) 0 t)) 0 T)
            (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (2 * goodLambdaConstant p)) ∧
    -- `est.X3`
    (∀ (ε rate : ℝ), 0 < ε → rate ≤ (2 * Real.exp 3)⁻¹ →
        (∫⁻ ω, ENNReal.ofReal (Real.exp (rate * intervalSup (fun t =>
          dist (X ω 0) (X ω t) /
            (ε + intervalSup (fun s => sharpNormalizer B D ω s) 0 t)) 0 T)) ∂μ) ≤
          ENNReal.ofReal exponentialBound) ∧
    -- `est.Smaximal`, lower bound
    (∀ p : ℝ, 1 < p → ENNReal.ofReal ((p - 1) / (2 * p - 1)) *
        eLpNorm Ψ (ENNReal.ofReal p) μ ≤
          eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
            (ENNReal.ofReal p) μ) ∧
    -- `est.Smaximal`, upper bound
    (∀ p : ℝ, 1 < p →
        eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
          (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (2 * goodLambdaConstant p * (p / (p - 1))) *
            eLpNorm Ψ (ENNReal.ofReal p) μ) ∧
    -- `est.Smax01`
    (∀ p : ℝ, 0 < p → p < 1 →
        eLpNorm (fun ω => intervalSup (fun u => dist (X ω 0) (X ω u)) 0 T)
          (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal (2 * goodLambdaConstant p * (1 - p) ^ (-(1 / p))) *
            eLpNorm (fun ω => ψ ω 0) (ENNReal.ofReal p) μ) := by
  have hχpos : ∀ ω t, t ∈ Icc 0 T → 0 < sharpNormalizer B D ω t := by
    intro ω t ht
    exact add_pos_of_pos_of_nonneg (hBpos ω t ht) (hDnonneg ω t ht)
  have hχmeas : ∀ t ∈ Icc 0 T, Measurable[ℱ t] (fun ω => sharpNormalizer B D ω t) := by
    intro t ht
    exact (hBmeas t ht).add (hDmeas t ht)
  have hcχ : ∀ ω u, u ∈ Ico 0 T →
      ContinuousWithinAt (sharpNormalizer B D ω) (Ici u) u := by
    intro ω u hu
    exact (cB ω u hu).add (cD ω u hu)
  have hlχ : ∀ ω u, u ∈ Ioc 0 T →
      ∃ l, Tendsto (sharpNormalizer B D ω) (𝓝[<] u) (𝓝 l) := by
    intro ω u hu
    obtain ⟨b, hb⟩ := lB ω u hu
    obtain ⟨d, hd⟩ := lD ω u hu
    exact ⟨b + d, hb.add hd⟩
  have hχbdd : ∀ ω, BddAbove ((fun t => 2 * sharpNormalizer B D ω t) '' Icc 0 T) := by
    intro ω
    obtain ⟨d, hd⟩ := cadlag_bounded (hcχ ω) (hlχ ω)
    refine ⟨2 * d, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self (sharpNormalizer B D ω u)).trans (hd (mem_image_of_mem _ hu))) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact estUpperbound X Xl (sharpNormalizer B D) hT hℱ hχpos hχmeas hdom hdomL hdata
      mv cX lX hcχ hlχ hχbdd hp
  · intro ε hε p hp
    refine (estX2 X Xl (sharpNormalizer B D) hT hℱ hχpos hχmeas hdom hdomL hdata
      mv cX lX hcχ hlχ hε hp).trans (le_of_eq ?_)
    rw [eLpNorm_one hp, mul_one]
  · intro ε rate hε hrate
    refine (estX3 X Xl (sharpNormalizer B D) hT hℱ hχpos hχmeas hdom hdomL hdata
      mv cX lX hcχ hlχ hε hrate).trans (le_of_eq ?_)
    rw [measure_univ, mul_one]
  · intro p hp
    exact estSmaximal_lower X Ψ N hT (fun u hu => (mv u hu).mono (ℱ.le u) le_rfl)
      (fun ω u hu => continuousWithinAt_const.dist (cX ω u hu)) hAb hN hNmeas hN0 hNc hNb hNT
      hΨ0 hΨ hp
  · intro p hp
    have hupper := estSmaximal_upper X Xl ψ M hT hℱ hψpos hψmeas
      hdomTerminal hdomLTerminal hdataTerminal mv cX lX cw lw hM hMmeas hM0 hMc hwt hp
    have hMT' : eLpNorm (M T) (ENNReal.ofReal p) μ =
        ENNReal.ofReal 2 * eLpNorm Ψ (ENNReal.ofReal p) μ := by
      rw [eLpNorm_congr_ae hMΨ, eLpNorm_two_mul]
    rw [hMT'] at hupper
    have hA : (0:ℝ) ≤ goodLambdaConstant p * (p / (p - 1)) := by
      have h0 : (0:ℝ) ≤ goodLambdaConstant p := by
        unfold goodLambdaConstant
        positivity
      exact mul_nonneg h0 (div_nonneg (by linarith) (by linarith))
    refine hupper.trans (le_of_eq ?_)
    rw [ofReal_mul_ofReal_two_mul hA,
      show 2 * (goodLambdaConstant p * (p / (p - 1))) =
        2 * goodLambdaConstant p * (p / (p - 1)) from by ring]
  · intro p hp hp1
    exact estSmax01 X Xl ψ hT hℱ hψpos hψmeas hdomTerminal hdomLTerminal hdataTerminal
      mv cX lX cw lw hψbdd hψ hp hp1

end WeightedBMO
