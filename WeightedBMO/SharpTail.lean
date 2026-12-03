import Mathlib

/-!
# The sharp tail of the largest-jump ratio: the deterministic optimisation

This file formalises the deterministic part of Theorem 1.7 (`thm.sharp`) of
Khoa Lê, *Maximal inequalities, weighted BMO processes and the largest-jump
normaliser* (arXiv:2211.15550): part (i) of the theorem together with all three
items of Lemma 5.3 (`lem.saddle`).

What is proved here, for `u > 1`:

* `xu`: there is exactly one `x > 0` with `e ^ x = 1 + u x`, and it satisfies
  `log u < x_u` (`XuRoot`, `existsUnique_xuRoot`, `log_lt_xu`).
* `au = x_u - 1 + 1/u` is positive (`au_pos`) and `u (1 + a_u) = e ^ (x_u)`.
* `Fu_lambdaU`, `Fu_le` — `lem.saddle`(i): for `a > 0`, the map `λ ↦ F_u(λ,a)`
  is maximised at `λ_u(a) = (u(1+a)-1)/a`, where it equals `I_u(a)`.
* `Iu_lt_of_lt_au`, `Iu_lt_of_au_lt` — `lem.saddle`(ii): `I_u` is strictly
  decreasing on `(0, a_u]` and strictly increasing on `[a_u, ∞)`, with
  `g_u(z) = z - 1 - u log z` changing sign at `z = u (1 + a_u)` (`gu_neg`,
  `gu_pos`) and `I_u' = g_u(u(1+a))/a²` (`Iu_hasDerivAt`).
* `Iu_au` — `I_u(a_u) = u x_u`, so `min I_u = u x_u` (`Iu_le_au`).
* `thm_sharp_value`, `thm_sharp_unique` — part (i) of `thm.sharp`: `a_u > 0`
  is the *unique* minimiser of `I_u` on `(0, ∞)` and `I_u(a_u) = u x_u`.
* `Fu_lambdaU_ge` — `lem.saddle`(iii): for `0 < a ≤ c ≤ a_u` one has
  `I_u(c) ≤ F_u(λ_u(c), a)`. This is the comparison that makes the upper and
  lower bounds of `thm.sharp` meet; it is proved by the sign analysis of
  `q_λ(a) = -log(1+λa) + λa(1+a)/(1+λa)` (`qu_antitoneOn`, `qu_monotoneOn`,
  `qu_nonpos`) together with `q_{λ_u(c)}(c) = g_u(u(1+c))/u`
  (`qu_lambdaU_apply`), and the mean value theorem.

Part (ii) is in progress. Present in this file are the discrete costs and the
supermartingale of `lem.supermart`:

* `Scost`, `Jmax` — the partial sums `S_k` and the running largest jump `J_k`,
  with `Jmax_nonneg`, `le_Jmax`, `Scost_eq_zero_of_Jmax_eq_zero`.
* `Wlam`, `Wlam_pos`, `log_Wlam` — the supermartingale
  `W^λ_k = e^{-λ B_k} ∏_{j<k} (1 + λ ξ_j)` and its logarithm.
* `chord_log` — the concavity step `log(1+λx) ≥ (x/J) log(1+λJ)` for `0 ≤ x ≤ J`,
  from the strict concavity of `log` on `(1, 1+λJ]`.
* `log_Wlam_gt_Fu` — `lem.supermart`: on the crossing `u(1+J_k) < S_k`, with unit
  budget, `F_u(λ, J_k) < log W^λ_k`.

* `Fu_lambdaU_au_ge` — `lem.saddle`(iii) at `c = a_u` for *every* `a > 0`, by the
  paper's route: `q_{λ_u(a_u)}(a_u) = g_u(u(1+a_u))/u = 0` (`qu_lambdaU_apply`),
  `q` is strictly increasing when `λ ≤ 2` (`qu_strictMonoOn_of_le_two`), which
  `q(a_u) = q(0) = 0` excludes, so `λ > 2` and the trough `t_0 = (λ-2)/λ` lies
  below `a_u` because `q < 0` on `(0, t_0]` (`qu_strictAntiOn`); hence `q ≥ 0` on
  `[a_u, ∞)` (`qu_strictMonoOn`, `qu_nonneg_of_au_le`), and MVT on
  `[a_u, a]` gives `F_u(λ_u(a_u), a) ≥ F_u(λ_u(a_u), a_u) = u x_u`.
* `Fu_lambdaU_au_ge_bose` — the same statement by an independent route: with
  `σ = log (1 + λ_u(a_u) a)` it becomes `g σ ≥ g x_u` for `g σ = σ + λ σ/(e^σ - 1)`,
  which follows from the convexity of `m σ = σ/(e^σ - 1)` (`md_monotoneOn` via
  `bfun_nonneg`), `bose_xu` (`m(x_u) = 1/u`), `one_add_lambdaU_md_xu`
  (`1 + λ_u(a_u) m'(x_u) = 0`, i.e. `g'(x_u) = 0`, equivalently `u a_u = u x_u - u + 1`)
  and `gfun_le` (MVT).

Still missing for (ii): the supermartingale property of `W^λ` itself (the
one-step estimate `μ[W_{k+1} | ℱ k] ≤ W_k`, then
`supermartingale_of_condExp_sub_nonneg_nat`), the equivalence
`Z_n > u ⟺ ∃ k ≤ n, u(1+J_k) < S_k`, measurability, and the final event-tested
bound through `supermartingale_max_le_of_measurableSet_zero` (in
`WeightedBMO/SupermartingaleWeakType.lean`).

The file imports only Mathlib, so it can be checked on its own with
`lake env lean WeightedBMO/SharpTail.lean`.
-/

noncomputable section
attribute [local instance] Classical.propDecidable

namespace WeightedBMO

open Set

/-! ## The elementary functions of the sharp tail -/

/-- `ψ z = z log z - z + 1`. -/
def psi (z : ℝ) : ℝ := z * Real.log z - z + 1

/-- `I_u(a) = ψ (u (1 + a)) / a`, the exponent of `thm.sharp`. -/
def Iu (u a : ℝ) : ℝ := psi (u * (1 + a)) / a

/-- The saddle function `F_u(λ,a) = u (1+a)/a · log (1 + λ a) - λ`. -/
def Fu (u lam a : ℝ) : ℝ := u * ((1 + a) / a) * Real.log (1 + lam * a) - lam

/-- `λ_u(a) = (u (1 + a) - 1) / a`, the maximiser in `λ`. -/
def lambdaU (u a : ℝ) : ℝ := (u * (1 + a) - 1) / a

/-- `g_u z = z - 1 - u log z`, the numerator of the derivative of `I_u` on the scale `z = u (1+a)`. -/
def gu (u z : ℝ) : ℝ := z - 1 - u * Real.log z

/-- The derivative numerator of `a ↦ F_u(λ,a)`. -/
def qu (lam a : ℝ) : ℝ := -Real.log (1 + lam * a) + lam * a * (1 + a) / (1 + lam * a)

/-- `h_u x = e ^ x - 1 - u x`, whose unique positive zero is `x_u`. -/
def expRoot (u x : ℝ) : ℝ := Real.exp x - 1 - u * x

/-- `x` is the positive root of `e ^ x = 1 + u x`. -/
def XuRoot (u x : ℝ) : Prop := 0 < x ∧ Real.exp x = 1 + u * x

/-! ## The root `x_u` -/

theorem expRoot_hasDerivAt (u x : ℝ) :
    HasDerivAt (expRoot u) (Real.exp x - u) x := by
  have h1 : HasDerivAt (fun y : ℝ => Real.exp y - 1) (Real.exp x) x :=
    (Real.hasDerivAt_exp x).sub_const 1
  have h2 : HasDerivAt (fun y : ℝ => u * y) u x := by
    simpa using (hasDerivAt_id x).const_mul u
  have h := h1.sub h2
  have hfun : expRoot u = fun y : ℝ => (Real.exp y - 1) - u * y := by
    funext y; simp only [expRoot]
  rw [hfun]
  exact h

theorem expRoot_strictAntiOn {u : ℝ} (hu : 0 < u) :
    StrictAntiOn (expRoot u) (Iic (Real.log u)) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic _) ?_ ?_
  · intro x _
    exact (expRoot_hasDerivAt u x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Iic] at hx
    rw [(expRoot_hasDerivAt u x).deriv]
    rw [← Real.exp_log hu]
    have := Real.exp_lt_exp.mpr hx
    linarith

theorem expRoot_strictMonoOn {u : ℝ} (hu : 0 < u) :
    StrictMonoOn (expRoot u) (Ici (Real.log u)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro x _
    exact (expRoot_hasDerivAt u x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    rw [(expRoot_hasDerivAt u x).deriv]
    rw [← Real.exp_log hu]
    have := Real.exp_lt_exp.mpr hx
    linarith

theorem expRoot_zero : ∀ u : ℝ, expRoot u 0 = 0 := by
  intro u; norm_num [expRoot]

/-- `e ^ u ≥ 1 + u ^ 2` for `u ≥ 0`, from the first four terms of the exponential series. -/
theorem one_add_sq_le_exp {u : ℝ} (hu : 0 ≤ u) : 1 + u ^ 2 ≤ Real.exp u := by
  have h : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    simpa [Finset.sum_range_succ, Nat.factorial] using Real.sum_le_exp_of_nonneg hu 4
  nlinarith [sq_nonneg (u - 3 / 2)]

theorem exists_xuRoot {u : ℝ} (hu : 1 < u) : ∃ x, XuRoot u x := by
  have hu0 : 0 < u := by linarith
  have hlogpos : 0 < Real.log u := Real.log_pos hu
  have hloglt : Real.log u < u := by
    have h := Real.log_lt_sub_one_of_pos hu0 (by linarith : u ≠ 1)
    linarith
  have hleft : expRoot u (Real.log u) < 0 := by
    have h := (expRoot_strictAntiOn hu0)
      (mem_Iic.2 (le_of_lt hlogpos))
      (mem_Iic.2 (le_rfl : Real.log u ≤ Real.log u))
      hlogpos
    rwa [expRoot_zero] at h
  have hright : 0 ≤ expRoot u u := by
    have h := one_add_sq_le_exp (le_of_lt hu0)
    simp only [expRoot]
    linarith
  have hcont : ContinuousOn (expRoot u) (Icc (Real.log u) u) := fun x _ =>
    (expRoot_hasDerivAt u x).continuousAt.continuousWithinAt
  have himg := intermediate_value_Icc (le_of_lt hloglt) hcont
    (show (0 : ℝ) ∈ Icc (expRoot u (Real.log u)) (expRoot u u) from ⟨le_of_lt hleft, hright⟩)
  obtain ⟨x, hx, hx0⟩ := himg
  refine ⟨x, ?_, ?_⟩
  · have : 0 < Real.log u := hlogpos
    exact lt_of_lt_of_le this hx.1
  · simp only [expRoot] at hx0
    linarith

theorem xuRoot_unique {u : ℝ} (hu : 1 < u) {x y : ℝ}
    (hx : XuRoot u x) (hy : XuRoot u y) : x = y := by
  have hu0 : 0 < u := by linarith
  have hxZ : expRoot u x = 0 := by
    simp only [expRoot]; linarith [hx.2]
  have hyZ : expRoot u y = 0 := by
    simp only [expRoot]; linarith [hy.2]
  rcases lt_trichotomy x y with h | h | h
  · by_cases hxle : x ≤ Real.log u
    · have h := (expRoot_strictAntiOn hu0)
        (mem_Iic.2 (le_of_lt (Real.log_pos hu)))
        (mem_Iic.2 hxle) hx.1
      rw [expRoot_zero] at h
      linarith
    · push_neg at hxle
      have hmem1 : x ∈ Ici (Real.log u) := mem_Ici.2 (le_of_lt hxle)
      have hmem2 : y ∈ Ici (Real.log u) := mem_Ici.2 (le_of_lt (hxle.trans h))
      have := (expRoot_strictMonoOn hu0) hmem1 hmem2 h
      linarith
  · exact h
  · by_cases hyle : y ≤ Real.log u
    · have h' := (expRoot_strictAntiOn hu0)
        (mem_Iic.2 (le_of_lt (Real.log_pos hu)))
        (mem_Iic.2 hyle) hy.1
      rw [expRoot_zero] at h'
      linarith
    · push_neg at hyle
      have hmem1 : y ∈ Ici (Real.log u) := mem_Ici.2 (le_of_lt hyle)
      have hmem2 : x ∈ Ici (Real.log u) := mem_Ici.2 (le_of_lt (hyle.trans h))
      have h'' := (expRoot_strictMonoOn hu0) hmem1 hmem2 h
      linarith

theorem existsUnique_xuRoot {u : ℝ} (hu : 1 < u) : ∃! x, XuRoot u x := by
  obtain ⟨x, hx⟩ := exists_xuRoot hu
  exact ⟨x, hx, fun y hy => xuRoot_unique hu hy hx⟩

/-- `x_u`: the positive root of `e ^ x = 1 + u x`. -/
def xu (u : ℝ) : ℝ := if h : ∃! x, XuRoot u x then h.choose else 0

theorem xu_spec {u : ℝ} (hu : 1 < u) : XuRoot u (xu u) := by
  have h := existsUnique_xuRoot hu
  unfold xu
  rw [dif_pos h]
  exact h.choose_spec.1

theorem xu_pos {u : ℝ} (hu : 1 < u) : 0 < xu u := (xu_spec hu).1

theorem exp_xu {u : ℝ} (hu : 1 < u) : Real.exp (xu u) = 1 + u * xu u := (xu_spec hu).2

theorem log_lt_xu {u : ℝ} (hu : 1 < u) : Real.log u < xu u := by
  have hu0 : 0 < u := by linarith
  have hx := xu_spec hu
  by_contra hle
  push_neg at hle
  have hxZ : expRoot u (xu u) = 0 := by
    simp only [expRoot]; linarith [hx.2]
  have h := (expRoot_strictAntiOn hu0)
    (mem_Iic.2 (le_of_lt (Real.log_pos hu)))
    (mem_Iic.2 hle) hx.1
  rw [expRoot_zero] at h
  linarith

/-- `a_u = x_u - 1 + 1/u`, the optimal cost size. -/
def au (u : ℝ) : ℝ := xu u - 1 + u⁻¹

theorem au_pos {u : ℝ} (hu : 1 < u) : 0 < au u := by
  have hu0 : 0 < u := by linarith
  have h1 : 1 - u⁻¹ ≤ Real.log u := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 hu0)
    rw [Real.log_inv] at h
    linarith
  have h2 := log_lt_xu hu
  simp only [au]
  linarith

theorem u_mul_one_add_au {u : ℝ} (hu : 1 < u) :
    u * (1 + au u) = Real.exp (xu u) := by
  have hu0 : 0 < u := by linarith
  have h := exp_xu hu
  have halg : u * (1 + (xu u - 1 + u⁻¹)) = u * xu u + 1 := by
    field_simp
    ring
  simp only [au]
  rw [halg, h]
  ring

theorem psi_exp_xu {u : ℝ} (hu : 1 < u) : psi (Real.exp (xu u)) = u * xu u * au u := by
  have h := exp_xu hu
  simp only [psi, au, Real.log_exp]
  rw [h]
  field_simp
  ring

theorem Iu_au {u : ℝ} (hu : 1 < u) : Iu u (au u) = u * xu u := by
  have hne : au u ≠ 0 := ne_of_gt (au_pos hu)
  have h := psi_exp_xu hu
  simp only [Iu]
  rw [u_mul_one_add_au hu, h]
  field_simp

/-! ## The saddle lemma -/

theorem one_add_lambdaU_mul {u a : ℝ} (ha : a ≠ 0) :
    1 + lambdaU u a * a = u * (1 + a) := by
  simp only [lambdaU]
  field_simp

theorem Fu_lambdaU {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : 0 < a) :
    Fu u (lambdaU u a) a = Iu u a := by
  have hane : a ≠ 0 := ne_of_gt ha
  have h1 := one_add_lambdaU_mul (u := u) hane
  have h2 : 0 < u * (1 + a) := by positivity
  simp only [Fu, Iu, psi, lambdaU, h1]
  field_simp
  ring

theorem lambdaU_pos {u a : ℝ} (hu : 1 < u) (ha : 0 < a) : 0 < lambdaU u a := by
  have hu0 : 0 < u := by linarith
  have h1 : 0 < u * (1 + a) - 1 := by nlinarith
  simp only [lambdaU]
  exact div_pos h1 ha

theorem Fu_le {u : ℝ} (hu : 1 < u) {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    Fu u lam a ≤ Iu u a := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hu0 : 0 < u := by linarith
  set L := lambdaU u a with hL
  have hLval : L = (u * (1 + a) - 1) / a := rfl
  have h1 : 1 + L * a = u * (1 + a) := by
    rw [hLval]
    field_simp
  have h1' : u * ((1 + a) / a) = (1 + L * a) / a := by
    rw [hLval]
    field_simp
  have hpos1 : 0 < 1 + L * a := by rw [h1]; positivity
  have hpos2 : 0 < 1 + lam * a := by positivity
  have ht : 0 < (1 + lam * a) / (1 + L * a) := by positivity
  have hlog := Real.log_le_sub_one_of_pos ht
  have hkey : Fu u lam a - Fu u L a
      = ((1 + L * a) / a) * (Real.log ((1 + lam * a) / (1 + L * a))
          - ((1 + lam * a) / (1 + L * a) - 1)) := by
    simp only [Fu]
    rw [h1']
    rw [Real.log_div (ne_of_gt hpos2) (ne_of_gt hpos1)]
    field_simp
    ring
  have hpre : 0 ≤ (1 + L * a) / a := by positivity
  have hprod : ((1 + L * a) / a) * (Real.log ((1 + lam * a) / (1 + L * a))
      - ((1 + lam * a) / (1 + L * a) - 1)) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos hpre ?_
    linarith
  have hnonpos : Fu u lam a - Fu u L a ≤ 0 := by rw [hkey]; exact hprod
  have hmax : Fu u L a = Iu u a := by rw [hL]; exact Fu_lambdaU hu ha
  linarith

/-! ## The derivative of `I_u` and the monotonicity of the saddle lemma -/

theorem psi_hasDerivAt {z : ℝ} (hz : 0 < z) : HasDerivAt psi (Real.log z) z := by
  have h1 : HasDerivAt (fun y : ℝ => y * Real.log y - y) (Real.log z) z := by
    have h := ((hasDerivAt_id z).mul (Real.hasDerivAt_log (ne_of_gt hz))).sub (hasDerivAt_id z)
    have hder : (1 : ℝ) * Real.log z + id z * z⁻¹ - 1 = Real.log z := by
      rw [one_mul, show id z = z from rfl, mul_inv_cancel₀ (ne_of_gt hz)]
      ring
    rw [hder] at h
    exact h
  have h2 : HasDerivAt (fun y : ℝ => y * Real.log y - y + 1) (Real.log z) z := by
    have h := h1.add_const 1
    simpa using h
  have hfun : psi = fun y : ℝ => y * Real.log y - y + 1 := by
    funext y; simp only [psi]
  rw [hfun]
  exact h2

theorem Iu_hasDerivAt {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (Iu u) (gu u (u * (1 + a)) / a ^ 2) a := by
  have hu0 : 0 < u := by linarith
  have hane : a ≠ 0 := ne_of_gt ha
  have hz : 0 < u * (1 + a) := by positivity
  have hin : HasDerivAt (fun a : ℝ => u * (1 + a)) u a := by
    have h := ((hasDerivAt_id a).const_add 1).const_mul u
    simpa using h
  have hpsi : HasDerivAt (fun a : ℝ => psi (u * (1 + a)))
      (Real.log (u * (1 + a)) * u) a := by
    have h := (psi_hasDerivAt hz).comp a hin
    have hfun : ((fun y : ℝ => psi y) ∘ fun a : ℝ => u * (1 + a))
        = fun a : ℝ => psi (u * (1 + a)) := rfl
    rw [hfun] at h
    exact h
  have hquot := hpsi.div (hasDerivAt_id a) hane
  have hfun : Iu u = fun a : ℝ => psi (u * (1 + a)) / a := rfl
  rw [hfun]
  have hder : (Real.log (u * (1 + a)) * u * id a - psi (u * (1 + a)) * 1) / id a ^ 2
      = gu u (u * (1 + a)) / a ^ 2 := by
    simp only [id_eq, gu, psi]
    field_simp
    ring
  rw [hder] at hquot
  exact hquot

/-! ## The sign of `g_u` around the saddle point `u (1 + a_u)` -/

theorem gu_hasDerivAt {u x : ℝ} (hx : x ≠ 0) : HasDerivAt (gu u) (1 - u / x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have h2 : HasDerivAt (fun y : ℝ => u * Real.log y) (u * x⁻¹) x :=
    (Real.hasDerivAt_log hx).const_mul u
  have h := h1.sub h2
  have hfun : gu u = fun y : ℝ => (y - 1) - u * Real.log y := by
    funext y; simp only [gu]
  rw [hfun]
  exact h

theorem gu_strictMonoOn {u : ℝ} (hu : 0 < u) : StrictMonoOn (gu u) (Ici u) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici u) ?_ ?_
  · intro x hx
    have hux : u ≤ x := hx
    exact (gu_hasDerivAt (by linarith : x ≠ 0)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hux : u < x := hx
    rw [(gu_hasDerivAt (by linarith : x ≠ 0)).deriv]
    have hx0 : 0 < x := by linarith
    have hdiv : u / x < 1 := by
      rw [div_lt_iff₀ hx0]
      linarith
    linarith

theorem gu_star {u : ℝ} (hu : 1 < u) : gu u (u * (1 + au u)) = 0 := by
  have h1 := u_mul_one_add_au hu
  have h2 := exp_xu hu
  simp only [gu]
  rw [h1, Real.log_exp, h2]
  ring

theorem u_lt_star {u : ℝ} (hu : 1 < u) : u < u * (1 + au u) := by
  have hu0 : 0 < u := by linarith
  have h := Real.exp_lt_exp.mpr (log_lt_xu hu)
  rw [Real.exp_log hu0] at h
  rw [u_mul_one_add_au hu]
  exact h

theorem gu_neg {u : ℝ} (hu : 1 < u) {z : ℝ} (hz1 : u < z) (hz2 : z < u * (1 + au u)) :
    gu u z < 0 := by
  have hmono := gu_strictMonoOn (u := u) (by linarith : 0 < u)
  have h := hmono (mem_Ici.2 (le_of_lt hz1)) (mem_Ici.2 (le_of_lt (u_lt_star hu))) hz2
  rwa [gu_star hu] at h

theorem gu_pos {u : ℝ} (hu : 1 < u) {z : ℝ} (hz : u * (1 + au u) < z) : 0 < gu u z := by
  have hmono := gu_strictMonoOn (u := u) (by linarith : 0 < u)
  have hz1 := u_lt_star hu
  have h := hmono (mem_Ici.2 (le_of_lt hz1))
    (mem_Ici.2 (le_trans (le_of_lt hz1) (le_of_lt hz))) hz
  rwa [gu_star hu] at h

/-! ## `I_u` decreases then increases, with minimum at `a_u` -/

theorem Iu_le_of_le_au {u : ℝ} (hu : 1 < u) {a c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ au u) : Iu u c ≤ Iu u a := by
  rcases lt_or_eq_of_le hac with hlt | heq
  · have hcont : ContinuousOn (Iu u) (Icc a c) := fun x hx =>
      (Iu_hasDerivAt hu (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (Iu u) (Ioo a c) := fun x hx =>
      (Iu_hasDerivAt hu (lt_of_lt_of_le ha (le_of_lt hx.1))).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope (Iu u) hlt hcont hdiff
    have ht0 : 0 < t := lt_trans ha ht.1
    have ht_lt : t < au u := lt_of_lt_of_le ht.2 hc
    have hz1 : u < u * (1 + t) := by
      have h1 : (1 : ℝ) < 1 + t := by linarith
      calc u = u * 1 := by ring
        _ < u * (1 + t) := mul_lt_mul_of_pos_left h1 (by linarith)
    have hz2 : u * (1 + t) < u * (1 + au u) := by
      have h1 : 1 + t < 1 + au u := by linarith [ht.2]
      exact mul_lt_mul_of_pos_left h1 (by linarith)
    have hneg := gu_neg hu hz1 hz2
    have ht2 : (0 : ℝ) < t ^ 2 := by positivity
    have hval : deriv (Iu u) t = gu u (u * (1 + t)) / t ^ 2 :=
      (Iu_hasDerivAt hu ht0).deriv
    have hnonpos : deriv (Iu u) t ≤ 0 := by
      rw [hval, div_le_iff₀ ht2]
      simpa using (le_of_lt hneg)
    have hca : 0 < c - a := by linarith
    rw [hder, div_le_iff₀ hca] at hnonpos
    linarith
  · rw [heq]

theorem Iu_lt_of_lt_au {u : ℝ} (hu : 1 < u) {a c : ℝ}
    (ha : 0 < a) (hac : a < c) (hc : c ≤ au u) : Iu u c < Iu u a := by
  have hcont : ContinuousOn (Iu u) (Icc a c) := fun x hx =>
    (Iu_hasDerivAt hu (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (Iu u) (Ioo a c) := fun x hx =>
    (Iu_hasDerivAt hu (lt_of_lt_of_le ha (le_of_lt hx.1))).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope (Iu u) hac hcont hdiff
  have ht0 : 0 < t := lt_trans ha ht.1
  have hz1 : u < u * (1 + t) := by
    have h1 : (1 : ℝ) < 1 + t := by linarith
    calc u = u * 1 := by ring
      _ < u * (1 + t) := mul_lt_mul_of_pos_left h1 (by linarith)
  have hz2 : u * (1 + t) < u * (1 + au u) := by
    have h1 : 1 + t < 1 + au u := by linarith [ht.2, hc]
    exact mul_lt_mul_of_pos_left h1 (by linarith)
  have hneg := gu_neg hu hz1 hz2
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  have hval : deriv (Iu u) t = gu u (u * (1 + t)) / t ^ 2 :=
    (Iu_hasDerivAt hu ht0).deriv
  have hq : (Iu u c - Iu u a) / (c - a) < 0 := by
    rw [← hder, hval]
    exact div_neg_of_neg_of_pos hneg ht2
  have hca : 0 < c - a := by linarith
  have hkey : (Iu u c - Iu u a) / (c - a) * (c - a) = Iu u c - Iu u a :=
    div_mul_cancel₀ _ (ne_of_gt hca)
  nlinarith [hq, hca, hkey]

theorem Iu_lt_of_au_lt {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : au u < a) :
    Iu u (au u) < Iu u a := by
  have hau : 0 < au u := au_pos hu
  have hcont : ContinuousOn (Iu u) (Icc (au u) a) := fun x hx =>
    (Iu_hasDerivAt hu (lt_of_lt_of_le hau hx.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (Iu u) (Ioo (au u) a) := fun x hx =>
    (Iu_hasDerivAt hu (lt_of_lt_of_le hau (le_of_lt hx.1))).differentiableAt.differentiableWithinAt
  obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope (Iu u) ha hcont hdiff
  have ht0 : 0 < t := lt_of_lt_of_le hau (le_of_lt ht.1)
  have hz : u * (1 + au u) < u * (1 + t) := by
    have h1 : 1 + au u < 1 + t := by linarith [ht.1]
    exact mul_lt_mul_of_pos_left h1 (by linarith)
  have hpos := gu_pos hu hz
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  have hval : deriv (Iu u) t = gu u (u * (1 + t)) / t ^ 2 :=
    (Iu_hasDerivAt hu ht0).deriv
  have hq : 0 < (Iu u a - Iu u (au u)) / (a - au u) := by
    rw [← hder, hval]
    exact div_pos hpos ht2
  have hpa : 0 < a - au u := by linarith
  have hkey : (Iu u a - Iu u (au u)) / (a - au u) * (a - au u) = Iu u a - Iu u (au u) :=
    div_mul_cancel₀ _ (ne_of_gt hpa)
  nlinarith [hq, hpa, hkey]

theorem Iu_le_of_au_le {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : au u ≤ a) :
    Iu u (au u) ≤ Iu u a := by
  rcases lt_or_eq_of_le ha with hlt | heq
  · exact le_of_lt (Iu_lt_of_au_lt hu hlt)
  · rw [heq]

/-- The minimum of `I_u` on `(0, c]`, for `c ≤ a_u`, is attained at `c`. -/
theorem Iu_min_on_Ioc {u : ℝ} (hu : 1 < u) {a c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ au u) : Iu u c ≤ Iu u a :=
  Iu_le_of_le_au hu ha hac hc

/-- The minimum of `I_u` over `(0, ∞)` is attained at `a_u`. -/
theorem Iu_le_au {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : 0 < a) : Iu u (au u) ≤ Iu u a := by
  by_cases h : a ≤ au u
  · exact Iu_le_of_le_au hu ha h le_rfl
  · push_neg at h
    exact Iu_le_of_au_le hu (le_of_lt h)

/-- **Theorem 1.7(i)** (`thm.sharp`(i)): for `u > 1` the function `I_u` attains its
minimum at `a_u = x_u - 1 + 1/u`, and the minimum equals `u x_u`. -/
theorem thm_sharp_value {u : ℝ} (hu : 1 < u) :
    0 < au u ∧ Iu u (au u) = u * xu u ∧ ∀ a : ℝ, 0 < a → Iu u (au u) ≤ Iu u a :=
  ⟨au_pos hu, Iu_au hu, fun a ha => Iu_le_au hu (a := a) ha⟩

/-- **Theorem 1.7(i)**, uniqueness of the minimiser. -/
theorem thm_sharp_unique {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : 0 < a)
    (hmin : ∀ b : ℝ, 0 < b → Iu u a ≤ Iu u b) : a = au u := by
  have h1 : Iu u a ≤ Iu u (au u) := hmin (au u) (au_pos hu)
  rcases lt_trichotomy a (au u) with hlt | heq | hgt
  · have hs := Iu_lt_of_lt_au hu ha hlt le_rfl
    linarith
  · exact heq
  · have hs := Iu_lt_of_au_lt hu hgt
    linarith

/-! ## The `q`-function comparison: `lem.saddle`(iii) -/

theorem qu_zero {lam : ℝ} : qu lam 0 = 0 := by
  simp [qu]

theorem qu_hasDerivAt {lam t : ℝ} (ht : 0 < 1 + lam * t) :
    HasDerivAt (qu lam) (lam * t * (2 - lam + lam * t) / (1 + lam * t) ^ 2) t := by
  have hin : HasDerivAt (fun s : ℝ => 1 + lam * s) lam t := by
    simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + lam * s)) (lam / (1 + lam * t)) t := by
    have h := (Real.hasDerivAt_log (ne_of_gt ht)).comp t hin
    have hfun : Real.log ∘ (fun s : ℝ => 1 + lam * s) = fun s : ℝ => Real.log (1 + lam * s) := rfl
    rw [hfun] at h
    have hval : (1 + lam * t)⁻¹ * lam = lam / (1 + lam * t) := by ring
    rw [hval] at h
    exact h
  have hnum : HasDerivAt (fun s : ℝ => lam * s * (1 + s)) (lam * (1 + 2 * t)) t := by
    have ha : HasDerivAt (fun s : ℝ => lam * s) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have hb : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h := ha.mul hb
    have hval : lam * (1 + t) + lam * t * 1 = lam * (1 + 2 * t) := by ring
    rw [hval] at h
    exact h
  have hquot : HasDerivAt (fun s : ℝ => lam * s * (1 + s) / (1 + lam * s))
      (((lam * (1 + 2 * t)) * (1 + lam * t) - lam * t * (1 + t) * lam) / (1 + lam * t) ^ 2) t :=
    hnum.div hin (ne_of_gt ht)
  have hsum := hlog.neg.add hquot
  have hval : -(lam / (1 + lam * t)) +
      ((lam * (1 + 2 * t)) * (1 + lam * t) - lam * t * (1 + t) * lam) / (1 + lam * t) ^ 2
      = lam * t * (2 - lam + lam * t) / (1 + lam * t) ^ 2 := by
    field_simp
    ring
  rw [hval] at hsum
  exact hsum

theorem qu_monotoneOn_of_le_two {lam : ℝ} (hlam : 0 < lam) (h2 : lam ≤ 2) :
    MonotoneOn (qu lam) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := hx
    exact (qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).continuousAt.continuousWithinAt
  · intro x hx
    have hx0 : 0 ≤ x := interior_subset hx
    exact ((qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).deriv]
    have hden : 0 < (1 + lam * x) ^ 2 := by positivity
    apply div_nonneg _ (le_of_lt hden)
    have h2' : 0 ≤ 2 - lam + lam * x := by nlinarith
    exact mul_nonneg (mul_nonneg (le_of_lt hlam) (le_of_lt hx0)) h2'

theorem qu_antitoneOn {lam : ℝ} (hlam : 2 < lam) :
    AntitoneOn (qu lam) (Icc 0 ((lam - 2) / lam)) := by
  have hlam0 : 0 < lam := by linarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    exact (qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : (0:ℝ) ≤ x := le_of_lt hx.1
    exact ((qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : 0 < x := hx.1
    have hx2 : x < (lam - 2) / lam := hx.2
    have hxlam : lam * x < lam - 2 := by
      have := (lt_div_iff₀ hlam0).mp hx2
      linarith
    rw [(qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).deriv]
    have hden : 0 < (1 + lam * x) ^ 2 := by positivity
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hden)
    have h1 : (0:ℝ) < lam * x := by positivity
    have h2 : 2 - lam + lam * x < 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) (le_of_lt h2)

theorem qu_monotoneOn {lam : ℝ} (hlam : 2 < lam) :
    MonotoneOn (qu lam) (Ici ((lam - 2) / lam)) := by
  have hlam0 : 0 < lam := by linarith
  have ht0 : 0 < (lam - 2) / lam := div_pos (by linarith) hlam0
  have ht0nn : 0 ≤ (lam - 2) / lam := le_of_lt ht0
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := le_trans ht0nn hx
    exact (qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := le_trans ht0nn (le_of_lt hx)
    exact ((qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).differentiableAt).differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := lt_trans ht0 hx
    have hxlam : lam - 2 < lam * x := by
      have := (div_lt_iff₀ hlam0).mp hx
      linarith
    rw [(qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).deriv]
    have hden : 0 < (1 + lam * x) ^ 2 := by positivity
    apply div_nonneg _ (le_of_lt hden)
    have h1 : (0:ℝ) ≤ lam * x := le_of_lt (by positivity : (0:ℝ) < lam * x)
    have h2 : 0 ≤ 2 - lam + lam * x := by linarith
    exact mul_nonneg (mul_nonneg (le_of_lt hlam0) (le_of_lt hx0)) h2

theorem qu_strictMonoOn_of_le_two {lam : ℝ} (hlam : 0 < lam) (h2 : lam ≤ 2) :
    StrictMonoOn (qu lam) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := hx
    exact (qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx0 : 0 < x := hx
    rw [(qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).deriv]
    have hden : 0 < (1 + lam * x) ^ 2 := by positivity
    have h3 : 0 < 2 - lam + lam * x := by nlinarith
    exact div_pos (mul_pos (mul_pos hlam hx0) h3) hden

theorem qu_strictAntiOn {lam : ℝ} (hlam : 2 < lam) :
    StrictAntiOn (qu lam) (Icc 0 ((lam - 2) / lam)) := by
  have hlam0 : 0 < lam := by linarith
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := hx.1
    exact (qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx1 : 0 < x := hx.1
    have hxlam : lam * x < lam - 2 := by
      have h := (lt_div_iff₀ hlam0).mp hx.2
      linarith
    rw [(qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).deriv]
    have hden : 0 < (1 + lam * x) ^ 2 := by positivity
    refine div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hlam0 hx1) ?_) hden
    linarith

theorem qu_strictMonoOn {lam : ℝ} (hlam : 2 < lam) :
    StrictMonoOn (qu lam) (Ici ((lam - 2) / lam)) := by
  have hlam0 : 0 < lam := by linarith
  have ht0 : 0 < (lam - 2) / lam := div_pos (by linarith) hlam0
  refine strictMonoOn_of_deriv_pos (convex_Ici _) ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := le_trans ht0.le hx
    exact (qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx1 : 0 < x := lt_trans ht0 hx
    have hxlam : lam - 2 < lam * x := by
      have h := (div_lt_iff₀ hlam0).mp hx
      linarith
    rw [(qu_hasDerivAt (by nlinarith : 0 < 1 + lam * x)).deriv]
    have hden : 0 < (1 + lam * x) ^ 2 := by positivity
    refine div_pos (mul_pos (mul_pos hlam0 hx1) ?_) hden
    linarith

/-- `q` is nonpositive on `[0, c]` once it is at `c`, under the hypothesis `c ≤ a_u`. -/
theorem qu_nonpos {lam t c : ℝ} (hlam : 0 < lam) (hqc : qu lam c ≤ 0)
    (ht0 : 0 ≤ t) (htc : t ≤ c) : qu lam t ≤ 0 := by
  rcases le_or_lt lam 2 with h2 | h2
  · have hmono := qu_monotoneOn_of_le_two hlam h2
    exact (hmono (mem_Ici.2 ht0) (mem_Ici.2 (le_trans ht0 htc)) htc).trans hqc
  · set t0 := (lam - 2) / lam with ht0def
    have ht0pos : 0 < t0 := by
      rw [ht0def]
      exact div_pos (by linarith) hlam
    rcases le_or_lt t t0 with h | h
    · rcases eq_or_lt_of_le ht0 with hzero | hpos
      · rw [← hzero, qu_zero]
      · have h0mem : (0 : ℝ) ∈ Icc 0 t0 := mem_Icc.2 ⟨le_rfl, le_of_lt ht0pos⟩
        have htmem : t ∈ Icc 0 t0 := mem_Icc.2 ⟨ht0, h⟩
        have hres := qu_antitoneOn h2 h0mem htmem ht0
        rwa [qu_zero] at hres
    · have hmono := qu_monotoneOn h2
      have htmem : t ∈ Ici t0 := mem_Ici.2 (le_of_lt h)
      have hcmem : c ∈ Ici t0 := mem_Ici.2 (le_trans (le_of_lt h) htc)
      exact (hmono htmem hcmem htc).trans hqc

theorem qu_lambdaU_apply {u c : ℝ} (hu : 1 < u) (hc0 : 0 < c) :
    qu (lambdaU u c) c = gu u (u * (1 + c)) / u := by
  have hu0 : 0 < u := by linarith
  have hcne : c ≠ 0 := ne_of_gt hc0
  have h1 : 1 + lambdaU u c * c = u * (1 + c) := one_add_lambdaU_mul hcne
  have hS : 0 < u * (1 + c) := by positivity
  have h2 : lambdaU u c * c = u * (1 + c) - 1 := by linarith
  have h3 : Real.log (u * (1 + c)) = Real.log u + Real.log (1 + c) :=
    Real.log_mul (ne_of_gt hu0) (by linarith : (1:ℝ) + c ≠ 0)
  simp only [qu, gu]
  rw [h1, h2, h3]
  field_simp
  ring

theorem gu_nonpos_of_le_star {u : ℝ} (hu : 1 < u) {z : ℝ} (hz1 : u < z)
    (hz2 : z ≤ u * (1 + au u)) : gu u z ≤ 0 := by
  rcases lt_or_eq_of_le hz2 with h | h
  · exact le_of_lt (gu_neg hu hz1 h)
  · rw [h, gu_star hu]

/-- `q_{λ_u(a_u)}` is nonnegative on `[a_u, ∞)`: the second branch of `lem.saddle`(iii). -/
theorem qu_nonneg_of_au_le {u a : ℝ} (hu : 1 < u) (hau : au u ≤ a) :
    0 ≤ qu (lambdaU u (au u)) a := by
  have hA : 0 < au u := au_pos hu
  have hlam : 0 < lambdaU u (au u) := by
    have h1 : 0 < u * (1 + au u) - 1 := by
      have h := u_mul_one_add_au hu
      have h2 : 1 < Real.exp (xu u) := by
        have h3 := xu_pos hu
        nlinarith [exp_xu hu]
      linarith
    simp only [lambdaU]
    exact div_pos h1 hA
  have hqau : qu (lambdaU u (au u)) (au u) = 0 := by
    rw [qu_lambdaU_apply hu hA, gu_star hu]
    simp
  rcases le_or_lt (lambdaU u (au u)) 2 with h2 | h2
  · have hmono := qu_strictMonoOn_of_le_two hlam h2
    rcases lt_or_eq_of_le hau with hlt | heq
    · have h := hmono (mem_Ici.2 hA.le) (mem_Ici.2 (le_of_lt (lt_trans hA hlt))) hlt
      linarith
    · rw [← heq, hqau]
  · set t0 := (lambdaU u (au u) - 2) / lambdaU u (au u) with ht0def
    have ht0pos : 0 < t0 := by
      rw [ht0def]
      exact div_pos (by linarith) hlam
    have hlt_au : t0 < au u := by
      rcases le_or_lt (au u) t0 with hle | hlt
      · exfalso
        have hanti := qu_strictAntiOn h2
        have hmem0 : (0:ℝ) ∈ Icc 0 t0 := mem_Icc.2 ⟨le_rfl, ht0pos.le⟩
        have hmemau : au u ∈ Icc 0 t0 := mem_Icc.2 ⟨hA.le, hle⟩
        have h := hanti hmem0 hmemau hA
        rw [qu_zero] at h
        linarith
      · exact hlt
    have hmono := qu_strictMonoOn (lam := lambdaU u (au u)) h2
    rcases lt_or_eq_of_le hau with hlt | heq
    · have h := hmono (mem_Ici.2 hlt_au.le) (mem_Ici.2 (le_trans hlt_au.le hau)) hlt
      linarith
    · rw [← heq, hqau]

theorem Fu_hasDerivAt {u lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => Fu u lam s) (u * qu lam t / t ^ 2) t := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hinv : HasDerivAt (fun s : ℝ => u * ((1 + s) / s)) (-(u / t ^ 2)) t := by
    have h1 : HasDerivAt (fun s : ℝ => (1 + s) / s) (-(1 / t ^ 2)) t := by
      have hn : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      have hd : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
      have h := hn.div hd htne
      have hval : (1 * t - (1 + t) * 1) / t ^ 2 = -(1 / t ^ 2) := by
        field_simp
      rw [hval] at h
      exact h
    have h := h1.const_mul u
    have hval : u * -(1 / t ^ 2) = -(u / t ^ 2) := by ring
    rw [hval] at h
    exact h
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + lam * s)) (lam / (1 + lam * t)) t := by
    have hin : HasDerivAt (fun s : ℝ => 1 + lam * s) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
    have h := (Real.hasDerivAt_log (by nlinarith : 1 + lam * t ≠ 0)).comp t hin
    have hfun : Real.log ∘ (fun s : ℝ => 1 + lam * s) = fun s : ℝ => Real.log (1 + lam * s) := rfl
    rw [hfun] at h
    have hval : (1 + lam * t)⁻¹ * lam = lam / (1 + lam * t) := by ring
    rw [hval] at h
    exact h
  have hprod := hinv.mul hlog
  have hsub := hprod.sub_const lam
  have hval : (-(u / t ^ 2)) * Real.log (1 + lam * t) + u * ((1 + t) / t) * (lam / (1 + lam * t))
      = u * qu lam t / t ^ 2 := by
    simp only [qu]
    field_simp
    ring
  rw [hval] at hsub
  exact hsub

/-- **`lem.saddle`(iii)**: for `0 < c ≤ a_u` the function `F_u(λ_u(c), ·)` lies above `I_u(c)`
on `(0, c]`. -/
theorem Fu_lambdaU_ge {u : ℝ} (hu : 1 < u) {a c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ au u) : Iu u c ≤ Fu u (lambdaU u c) a := by
  have hu0 : 0 < u := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le ha hac
  have hlam : 0 < lambdaU u c := by
    have h1 : 0 < u * (1 + c) - 1 := by nlinarith
    simp only [lambdaU]
    exact div_pos h1 hc0
  have hqc : qu (lambdaU u c) c ≤ 0 := by
    rw [qu_lambdaU_apply hu hc0]
    apply div_nonpos_of_nonpos_of_nonneg _ (le_of_lt hu0)
    apply gu_nonpos_of_le_star hu (by nlinarith)
    have h1 : u * (1 + c) ≤ u * (1 + au u) := by nlinarith
    exact h1
  rcases lt_or_eq_of_le hac with hlt | heq
  · have hcont : ContinuousOn (fun s : ℝ => Fu u (lambdaU u c) s) (Icc a c) := fun x hx =>
      (Fu_hasDerivAt hlam (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun s : ℝ => Fu u (lambdaU u c) s) (Ioo a c) := fun x hx =>
      (Fu_hasDerivAt hlam (lt_of_lt_of_le ha (le_of_lt hx.1))).differentiableAt.differentiableWithinAt
    obtain ⟨s, hs, hder⟩ := exists_deriv_eq_slope (fun s : ℝ => Fu u (lambdaU u c) s) hlt hcont hdiff
    have hs0 : 0 < s := lt_trans ha hs.1
    have hsc : s < c := hs.2
    have hqs : qu (lambdaU u c) s ≤ 0 := qu_nonpos hlam hqc (le_of_lt hs0) (le_of_lt hsc)
    have hs2 : (0 : ℝ) < s ^ 2 := by positivity
    have hval : deriv (fun s : ℝ => Fu u (lambdaU u c) s) s = u * qu (lambdaU u c) s / s ^ 2 :=
      (Fu_hasDerivAt hlam hs0).deriv
    have hq : (Fu u (lambdaU u c) c - Fu u (lambdaU u c) a) / (c - a) ≤ 0 := by
      rw [← hder, hval]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hu0) hqs
      · exact le_of_lt hs2
    have hca : 0 < c - a := by linarith
    have hkey : (Fu u (lambdaU u c) c - Fu u (lambdaU u c) a) / (c - a) * (c - a)
        = Fu u (lambdaU u c) c - Fu u (lambdaU u c) a :=
      div_mul_cancel₀ _ (ne_of_gt hca)
    have hle : Fu u (lambdaU u c) c - Fu u (lambdaU u c) a ≤ 0 := by nlinarith [hq, hca, hkey]
    have hcval : Fu u (lambdaU u c) c = Iu u c := Fu_lambdaU hu hc0
    linarith
  · rw [heq, Fu_lambdaU hu hc0]

/-- **`lem.saddle`(iii) at `c = a_u`, for every `a > 0`** (the paper's route): the sign of
`q = q_{λ_u(a_u)}` on `[a_u, ∞)`. -/
theorem Fu_lambdaU_au_ge {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : 0 < a) :
    Iu u (au u) ≤ Fu u (lambdaU u (au u)) a := by
  have hu0 : 0 < u := by linarith
  have hA : 0 < au u := au_pos hu
  have hlam : 0 < lambdaU u (au u) := by
    have h1 : 0 < u * (1 + au u) - 1 := by
      have h := u_mul_one_add_au hu
      have h2 : 1 < Real.exp (xu u) := by
        have h3 := xu_pos hu
        nlinarith [exp_xu hu]
      linarith
    simp only [lambdaU]
    exact div_pos h1 hA
  rcases le_or_lt a (au u) with h | h
  · exact Fu_lambdaU_ge hu ha h le_rfl
  · have hcont : ContinuousOn (fun t : ℝ => Fu u (lambdaU u (au u)) t) (Set.Icc (au u) a) :=
      fun t ht => (Fu_hasDerivAt hlam (lt_of_lt_of_le hA ht.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun t : ℝ => Fu u (lambdaU u (au u)) t)
        (Set.Ioo (au u) a) := fun t ht =>
      (Fu_hasDerivAt hlam (lt_trans hA ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope (fun t : ℝ => Fu u (lambdaU u (au u)) t)
      h hcont hdiff
    have ht0 : 0 < t := lt_trans hA ht.1
    have hqt : 0 ≤ qu (lambdaU u (au u)) t := qu_nonneg_of_au_le hu ht.1.le
    have ht2 : (0 : ℝ) < t ^ 2 := by positivity
    have hval : deriv (fun s : ℝ => Fu u (lambdaU u (au u)) s) t
        = u * qu (lambdaU u (au u)) t / t ^ 2 := (Fu_hasDerivAt hlam ht0).deriv
    have hnn : 0 ≤ deriv (fun s : ℝ => Fu u (lambdaU u (au u)) s) t := by
      rw [hval]
      exact div_nonneg (mul_nonneg hu0.le hqt) ht2.le
    have hpa : 0 < a - au u := by linarith
    rw [hder, le_div_iff₀ hpa] at hnn
    have hc : Fu u (lambdaU u (au u)) (au u) = Iu u (au u) := Fu_lambdaU hu hA
    linarith

/-! ## Costs, the largest-jump normaliser and the exponential supermartingale

This is the start of part (ii) of `thm.sharp`: the discrete costs `ξ`, their partial
sums `S`, their running maximum `J`, and the supermartingale
`W^λ_k = exp(-λ B_k) ∏_{j<k} (1 + λ ξ_j)` of `lem.supermart`. -/

section Costs

variable {Ω : Type*}

/-- `S k = ξ_1 + ⋯ + ξ_k`, the partial sums of the costs (`Scost 0 = 0`). -/
noncomputable def Scost (ξ : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range k, ξ j ω

/-- `J k = max{ξ_j : j < k}`, the running largest jump (`Jmax 0 = 0`). -/
noncomputable def Jmax (ξ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun _ => 0
  | (k + 1) => fun ω => max (Jmax ξ k ω) (ξ k ω)

theorem Jmax_zero (ξ : ℕ → Ω → ℝ) : Jmax ξ 0 = fun _ => 0 := rfl

theorem Jmax_succ (ξ : ℕ → Ω → ℝ) (k : ℕ) :
    Jmax ξ (k + 1) = fun ω => max (Jmax ξ k ω) (ξ k ω) := rfl

theorem Jmax_nonneg {ξ : ℕ → Ω → ℝ} :
    ∀ k ω, 0 ≤ Jmax ξ k ω := by
  intro k
  induction k with
  | zero => intro ω; exact le_rfl
  | succ k ih =>
    intro ω
    rw [Jmax_succ]
    exact le_max_of_le_left (ih ω)

theorem le_Jmax {ξ : ℕ → Ω → ℝ} : ∀ k ω, ∀ j < k, ξ j ω ≤ Jmax ξ k ω := by
  intro k
  induction k with
  | zero => intro ω j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro ω j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
    · rw [Jmax_succ]
      exact le_trans (ih ω j h) (le_max_left _ _)
    · subst h
      rw [Jmax_succ]
      exact le_max_right _ _

theorem Jmax_le_of_le {ζ : ℕ → Ω → ℝ} {c : ℝ} {k : ℕ} {ω : Ω}
    (h : ∀ j < k, ζ j ω ≤ c) (h0 : 0 ≤ c) : Jmax ζ k ω ≤ c := by
  induction k with
  | zero => rw [Jmax_zero]; simpa using h0
  | succ k ih =>
    rw [Jmax_succ]
    exact max_le (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem Scost_eq_zero_of_Jmax_eq_zero {ξ : ℕ → Ω → ℝ} (hξ : ∀ k ω, 0 ≤ ξ k ω)
    {k : ℕ} {ω : Ω} (h : Jmax ξ k ω = 0) : Scost ξ k ω = 0 := by
  simp only [Scost]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' : j < k := Finset.mem_range.mp hj
  have h1 : ξ j ω ≤ Jmax ξ k ω := le_Jmax k ω j hj'
  have h2 : (0:ℝ) ≤ ξ j ω := hξ j ω
  rw [h] at h1
  linarith

/-- `W^λ_k = e^{-λ B_k} ∏_{j<k} (1 + λ ξ_j)`. -/
noncomputable def Wlam (ξ b : ℕ → Ω → ℝ) (lam : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  Real.exp (-(lam * ∑ j ∈ Finset.range k, b j ω)) *
    ∏ j ∈ Finset.range k, (1 + lam * ξ j ω)

theorem Wlam_zero (ξ b : ℕ → Ω → ℝ) (lam : ℝ) :
    Wlam ξ b lam 0 = fun _ => 1 := by
  funext ω
  simp [Wlam]

theorem Wlam_pos {ξ b : ℕ → Ω → ℝ} {lam : ℝ} (hξ : ∀ k ω, 0 ≤ ξ k ω) (hlam : 0 ≤ lam)
    (k : ℕ) (ω : Ω) : 0 < Wlam ξ b lam k ω := by
  simp only [Wlam]
  have h1 : 0 < ∏ j ∈ Finset.range k, (1 + lam * ξ j ω) := by
    apply Finset.prod_pos
    intro j _
    have := hξ j ω
    nlinarith
  positivity

theorem log_Wlam {ξ b : ℕ → Ω → ℝ} {lam : ℝ} (hξ : ∀ k ω, 0 ≤ ξ k ω) (hlam : 0 < lam)
    (k : ℕ) (ω : Ω) :
    Real.log (Wlam ξ b lam k ω)
      = -(lam * ∑ j ∈ Finset.range k, b j ω)
        + ∑ j ∈ Finset.range k, Real.log (1 + lam * ξ j ω) := by
  simp only [Wlam]
  rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos ?_).ne', Real.log_exp, Real.log_prod]
  · intro j _; have := hξ j ω; nlinarith
  · intro j _; have := hξ j ω; nlinarith

/-- The chord bound behind `lem.supermart`: for `0 ≤ x ≤ J` and `λ ≥ 0`,
`log (1 + λ x) ≥ (x/J) log (1 + λ J)`. This is the concavity of `log` applied on the
interval `[1, 1 + λJ]`. -/
theorem chord_log {lam J x : ℝ} (hlam : 0 ≤ lam) (hJ : 0 < J) (hx : 0 ≤ x) (hxJ : x ≤ J) :
    (x / J) * Real.log (1 + lam * J) ≤ Real.log (1 + lam * x) := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · rw [← hx0]; simp
  rcases lt_or_eq_of_le hxJ with hlt | heq
  · rcases eq_or_lt_of_le hlam with hl0 | hl0
    · rw [← hl0]; simp
    set t := x / J with ht
    have ht0 : 0 < t := div_pos hxpos hJ
    have ht1 : t < 1 := (div_lt_one hJ).2 hlt
    have ha : 0 < 1 - t := by linarith
    have hP : (1:ℝ) ∈ Set.Ioi (0:ℝ) := by norm_num
    have hQ : 1 + lam * J ∈ Set.Ioi (0:ℝ) := by
      have := mul_nonneg hlam hJ.le
      simp only [Set.mem_Ioi]; linarith
    have hne : (1:ℝ) ≠ 1 + lam * J := by
      intro h
      have : lam * J = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · linarith
      · linarith
    have hjensen := _root_.strictConcaveOn_log_Ioi.2 hP hQ hne ha ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hjensen
    have harg : (1 - t) * 1 + t * (1 + lam * J) = 1 + lam * x := by
      rw [ht]
      field_simp
      ring
    rw [harg] at hjensen
    rw [ht] at hjensen
    exact le_of_lt hjensen
  · rw [heq, div_self hJ.ne', one_mul]

/-- `lem.supermart`, the deterministic half: if the ratio crosses the barrier `u (1 + J_k)`
at step `k` with costs in `[0, J_k]` and unit budget `B_k ≤ 1`, then the logarithm of the
supermartingale exceeds `F_u(λ, J_k)`. -/
theorem log_Wlam_gt_Fu {u lam : ℝ} (hu : 1 < u) (hlam : 0 < lam)
    {ξ b : ℕ → Ω → ℝ} (hξ : ∀ k ω, 0 ≤ ξ k ω) {k : ℕ} {ω : Ω}
    (hbudget : ∑ j ∈ Finset.range k, b j ω ≤ 1)
    (hcross : u * (1 + Jmax ξ k ω) < Scost ξ k ω) :
    Fu u lam (Jmax ξ k ω) < Real.log (Wlam ξ b lam k ω) := by
  set J := Jmax ξ k ω with hJdef
  set S := Scost ξ k ω with hSdef
  set L := Real.log (1 + lam * J) with hLdef
  have hu0 : 0 < u := by linarith
  have hJnn : 0 ≤ J := Jmax_nonneg k ω
  have hJpos : 0 < J := by
    rcases eq_or_lt_of_le hJnn with h | h
    · exfalso
      have hS0 : S = 0 := Scost_eq_zero_of_Jmax_eq_zero hξ (hJdef.symm.trans h.symm)
      rw [← h, hS0] at hcross
      nlinarith
    · exact h
  have hLpos : 0 < L := by
    rw [hLdef]
    exact Real.log_pos (by nlinarith)
  have hterm : ∀ j ∈ Finset.range k, (ξ j ω / J) * L ≤ Real.log (1 + lam * ξ j ω) := by
    intro j hj
    rw [hLdef]
    exact chord_log hlam.le hJpos (hξ j ω) (le_Jmax k ω j (Finset.mem_range.mp hj))
  have hsum : (S / J) * L ≤ ∑ j ∈ Finset.range k, Real.log (1 + lam * ξ j ω) := by
    have h1 : ∑ j ∈ Finset.range k, (ξ j ω / J) * L
        ≤ ∑ j ∈ Finset.range k, Real.log (1 + lam * ξ j ω) := Finset.sum_le_sum hterm
    have h2 : ∑ j ∈ Finset.range k, (ξ j ω / J) * L = (S / J) * L := by
      rw [← Finset.sum_mul]
      congr 1
      rw [hSdef, Scost, Finset.sum_div]
    rw [← h2]
    exact h1
  have hbud : -lam ≤ -(lam * ∑ j ∈ Finset.range k, b j ω) := by
    have h1 : lam * ∑ j ∈ Finset.range k, b j ω ≤ lam * 1 :=
      mul_le_mul_of_nonneg_left hbudget hlam.le
    linarith
  have hkey : u * (1 + J) / J * L < S / J * L := by
    have hcr : u * (1 + J) < S := by
      rw [hJdef, hSdef] at hcross
      exact hcross
    have h1 : u * (1 + J) / J < S / J := div_lt_div_of_pos_right hcr hJpos
    exact mul_lt_mul_of_pos_right h1 hLpos
  have hFu : Fu u lam J = u * (1 + J) / J * L - lam := by
    rw [hLdef]
    simp only [Fu]
    ring
  rw [log_Wlam hξ hlam k ω, hFu]
  linarith

end Costs

/-! ## The supermartingale `W^λ`

Here `ζ k` is the cost entering `W^λ` at step `k`, so it is only required to be
`ℱ (k+1)`-measurable, and `b k = μ[ζ k | ℱ k]` is its `ℱ k`-conditional mean. (In the
application `ζ k = ξ (k+1)`, so this is the paper's `b_k = E_{k-1} ξ_k`.) Note that `λ`
is a reserved token in Lean 4, so the paper's `λ` is called `lam` here.

The integrability of `W^λ_k` is a hypothesis of the supermartingale statement: mathlib's
pull-out lemma `condExp_mul_of_stronglyMeasurable_left` needs `Integrable (f * g)` as an
input, so it cannot be used to establish the integrability of the product. -/

section Supermartingale

open MeasureTheory Set Filter

variable {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m}

noncomputable def bcond (μ : Measure Ω) (ℱ : Filtration ℕ m) (ζ : ℕ → Ω → ℝ) (k : ℕ) : Ω → ℝ :=
  μ[ζ k | ℱ k]

omit [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_bcond (ζ : ℕ → Ω → ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (bcond μ ℱ ζ k) :=
  stronglyMeasurable_condExp

omit [IsProbabilityMeasure μ] in
theorem bcond_nonneg {ζ : ℕ → Ω → ℝ} (hζ : ∀ k ω, 0 ≤ ζ k ω) (k : ℕ) :
    0 ≤ᵐ[μ] bcond μ ℱ ζ k :=
  condExp_nonneg (Eventually.of_forall (hζ k))

omit [IsProbabilityMeasure μ] in
theorem stronglyMeasurable_Wlam {ζ : ℕ → Ω → ℝ} {lam : ℝ}
    (hζm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ζ k)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (Wlam ζ (bcond μ ℱ ζ) lam k) := by
  have hsum : StronglyMeasurable[ℱ k] (fun ω => ∑ j ∈ Finset.range k, bcond μ ℱ ζ j ω) := by
    refine Finset.stronglyMeasurable_sum _ ?_
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    exact (stronglyMeasurable_bcond ζ j).mono (ℱ.mono hjk.le)
  have hprod : StronglyMeasurable[ℱ k] (fun ω => ∏ j ∈ Finset.range k, (1 + lam * ζ j ω)) := by
    refine Finset.stronglyMeasurable_prod _ ?_
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have h1 : StronglyMeasurable[ℱ k] (ζ j) :=
      (hζm j).mono (ℱ.mono (Nat.succ_le_of_lt hjk))
    exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul h1)
  have h2 : StronglyMeasurable[ℱ k] (fun ω => -(lam * ∑ j ∈ Finset.range k, bcond μ ℱ ζ j ω)) :=
    (stronglyMeasurable_const.mul hsum).neg
  have h1 : StronglyMeasurable[ℱ k] (fun ω => Real.exp (-(lam * ∑ j ∈ Finset.range k, bcond μ ℱ ζ j ω))) :=
    Real.continuous_exp.comp_stronglyMeasurable h2
  simpa only [Wlam] using h1.mul hprod

omit m in
theorem Wlam_succ {ζ b : ℕ → Ω → ℝ} {lam : ℝ} (k : ℕ) :
    Wlam ζ b lam (k + 1)
      = fun ω => Wlam ζ b lam k ω * (Real.exp (-(lam * b k ω)) * (1 + lam * ζ k ω)) := by
  funext ω
  have hsum : ∑ j ∈ Finset.range (k + 1), b j ω = (∑ j ∈ Finset.range k, b j ω) + b k ω :=
    Finset.sum_range_succ (fun j => b j ω) k
  have hprod : ∏ j ∈ Finset.range (k + 1), (1 + lam * ζ j ω)
      = (∏ j ∈ Finset.range k, (1 + lam * ζ j ω)) * (1 + lam * ζ k ω) :=
    Finset.prod_range_succ (fun j => 1 + lam * ζ j ω) k
  simp only [Wlam, hsum, hprod]
  have hexp : Real.exp (-(lam * ((∑ j ∈ Finset.range k, b j ω) + b k ω)))
      = Real.exp (-(lam * ∑ j ∈ Finset.range k, b j ω)) * Real.exp (-(lam * b k ω)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

theorem condExp_Wlam_succ_le {ζ : ℕ → Ω → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hζ0 : ∀ k ω, 0 ≤ ζ k ω)
    (hζm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ζ k))
    (hζi : ∀ k, Integrable (ζ k) μ)
    (hWint : ∀ k, Integrable (Wlam ζ (bcond μ ℱ ζ) lam k) μ) (k : ℕ) :
    μ[Wlam ζ (bcond μ ℱ ζ) lam (k + 1) | ℱ k] ≤ᵐ[μ] Wlam ζ (bcond μ ℱ ζ) lam k := by
  have hWsm : StronglyMeasurable[ℱ k] (Wlam ζ (bcond μ ℱ ζ) lam k) :=
    stronglyMeasurable_Wlam hζm k
  have hb_sm : StronglyMeasurable[ℱ k] (bcond μ ℱ ζ k) := stronglyMeasurable_bcond ζ k
  have hb0 : 0 ≤ᵐ[μ] bcond μ ℱ ζ k := bcond_nonneg hζ0 k
  set E : Ω → ℝ := fun ω => Real.exp (-(lam * bcond μ ℱ ζ k ω)) with hE
  set A : Ω → ℝ := fun ω => 1 + lam * ζ k ω with hA
  set Gg : Ω → ℝ := fun ω => lam * ζ k ω with hG
  have hAeq : A = (fun _ => (1:ℝ)) + Gg := by
    rw [hA, hG]
    funext ω
    simp only [Pi.add_apply]
  have hA_nonneg : ∀ ω, 0 ≤ A ω := by
    rw [hA]
    intro ω
    show 0 ≤ 1 + lam * ζ k ω
    have h1 := mul_nonneg hlam (hζ0 k ω)
    linarith
  have hG_int : Integrable Gg μ := by
    rw [hG]
    exact (hζi k).const_mul lam
  have hG_cond : μ[Gg | ℱ k] =ᵐ[μ] fun ω => lam * bcond μ ℱ ζ k ω := by
    have h := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) (μ := μ)
      (f := fun _ => lam) (g := ζ k) stronglyMeasurable_const hG_int (hζi k)
    have hG' : Gg = (fun _ => lam) * ζ k := by rw [hG]; rfl
    rw [← hG'] at h
    filter_upwards [h] with ω hω
    simpa only [Pi.mul_apply] using hω
  have hA_cond : μ[A | ℱ k] =ᵐ[μ] fun ω => 1 + lam * bcond μ ℱ ζ k ω := by
    have hone' : Integrable (fun _ => (1:ℝ)) μ := integrable_const 1
    have hadd := condExp_add hone' hG_int (ℱ k)
    have hconst := condExp_const (μ := μ) (ℱ.le k) (1:ℝ)
    rw [hAeq]
    filter_upwards [hadd, hG_cond] with ω h1 h2
    have h1' : (μ[(fun _ => (1:ℝ)) + Gg | ℱ k]) ω
        = (μ[(fun _ => (1:ℝ)) | ℱ k]) ω + (μ[Gg | ℱ k]) ω := by
      simpa only [Pi.add_apply] using h1
    have hc : (μ[(fun _ => (1:ℝ)) | ℱ k]) ω = 1 := by rw [hconst]
    rw [h1', hc, h2]
  have hA_int : Integrable A μ := by
    rw [hAeq]
    exact (integrable_const (1:ℝ)).add hG_int
  have hE_sm : StronglyMeasurable[ℱ k] E := by
    rw [hE]
    exact Real.continuous_exp.comp_stronglyMeasurable ((stronglyMeasurable_const.mul hb_sm).neg)
  have hE_le : ∀ᵐ ω ∂μ, E ω ≤ 1 := by
    rw [hE]
    filter_upwards [hb0] with ω hω
    rw [← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    have := mul_nonneg hlam hω
    linarith
  have hEA_sm : AEStronglyMeasurable (E * A) μ := by
    have hb' : StronglyMeasurable (bcond μ ℱ ζ k) := hb_sm.mono (ℱ.le k)
    have hz' : StronglyMeasurable (ζ k) := (hζm k).mono (ℱ.le (k + 1))
    have hE' : StronglyMeasurable E := by
      rw [hE]
      exact Real.continuous_exp.comp_stronglyMeasurable ((stronglyMeasurable_const.mul hb').neg)
    have hA' : StronglyMeasurable A := by
      rw [hA]
      exact stronglyMeasurable_const.add (stronglyMeasurable_const.mul hz')
    exact (hE'.mul hA').aestronglyMeasurable
  have hEA_int : Integrable (E * A) μ := by
    refine Integrable.mono' hA_int hEA_sm ?_
    filter_upwards [hE_le] with ω hω
    have hE0 : 0 ≤ E ω := by
      rw [hE]
      exact (Real.exp_pos _).le
    have hA0 : 0 ≤ A ω := hA_nonneg ω
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hE0 hA0)]
    nlinarith
  have hprod_int : Integrable (Wlam ζ (bcond μ ℱ ζ) lam k * (E * A)) μ := by
    have h := hWint (k + 1)
    rw [Wlam_succ k] at h
    refine h.congr ?_
    filter_upwards with ω
    simp only [hE, hA, Pi.mul_apply]
  -- the pull-out and the assembly
  have hstep : μ[Wlam ζ (bcond μ ℱ ζ) lam k * (E * A) | ℱ k]
      =ᵐ[μ] Wlam ζ (bcond μ ℱ ζ) lam k * μ[E * A | ℱ k] :=
    condExp_mul_of_stronglyMeasurable_left hWsm hprod_int hEA_int
  have hinner : μ[E * A | ℱ k]
      =ᵐ[μ] E * (fun ω => 1 + lam * bcond μ ℱ ζ k ω) := by
    have hout := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) (μ := μ)
      (f := E) (g := A) hE_sm hEA_int hA_int
    filter_upwards [hout, hA_cond] with ω h1 h2
    have h1' : (μ[E * A | ℱ k]) ω = E ω * (μ[A | ℱ k]) ω := h1
    simp only [Pi.mul_apply]
    rw [h1', h2]
  have hle : Wlam ζ (bcond μ ℱ ζ) lam k * (E * (fun ω => 1 + lam * bcond μ ℱ ζ k ω))
      ≤ᵐ[μ] Wlam ζ (bcond μ ℱ ζ) lam k := by
    filter_upwards with ω
    have hW0 : 0 ≤ Wlam ζ (bcond μ ℱ ζ) lam k ω := (Wlam_pos hζ0 hlam k ω).le
    have hE0 : 0 ≤ E ω := by rw [hE]; exact (Real.exp_pos _).le
    have h1 : (1 + lam * bcond μ ℱ ζ k ω) ≤ Real.exp (lam * bcond μ ℱ ζ k ω) := by
      have h := Real.add_one_le_exp (lam * bcond μ ℱ ζ k ω)
      linarith
    have h2 : E ω * (1 + lam * bcond μ ℱ ζ k ω)
        ≤ E ω * Real.exp (lam * bcond μ ℱ ζ k ω) := mul_le_mul_of_nonneg_left h1 hE0
    have h3 : E ω * Real.exp (lam * bcond μ ℱ ζ k ω) = 1 := by
      rw [hE]
      rw [← Real.exp_add]
      ring_nf
      simp
    rw [h3] at h2
    simp only [Pi.mul_apply]
    exact mul_le_of_le_one_right hW0 h2
  have h1 : μ[Wlam ζ (bcond μ ℱ ζ) lam (k + 1) | ℱ k]
      =ᵐ[μ] Wlam ζ (bcond μ ℱ ζ) lam k * μ[E * A | ℱ k] := by
    have hs : Wlam ζ (bcond μ ℱ ζ) lam (k + 1)
        = Wlam ζ (bcond μ ℱ ζ) lam k * (E * A) := by
      rw [Wlam_succ k]
      funext ω
      simp only [hE, hA, Pi.mul_apply]
    rw [hs]
    exact hstep
  filter_upwards [h1, hinner, hle] with ω h1 h2 h3
  simp only [Pi.mul_apply] at h1 h3 ⊢
  rw [h1, h2]
  exact h3

/-- `W^λ` is a nonnegative supermartingale; the integrability of `W^λ_k` is the hypothesis
discussed in the module note above. -/
theorem Wlam_supermartingale {ζ : ℕ → Ω → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hζ0 : ∀ k ω, 0 ≤ ζ k ω)
    (hζm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (ζ k))
    (hζi : ∀ k, Integrable (ζ k) μ)
    (hWint : ∀ k, Integrable (Wlam ζ (bcond μ ℱ ζ) lam k) μ) :
    Supermartingale (Wlam ζ (bcond μ ℱ ζ) lam) ℱ μ := by
  refine supermartingale_of_condExp_sub_nonneg_nat (fun k => stronglyMeasurable_Wlam hζm k) hWint ?_
  intro k
  have hsub : μ[Wlam ζ (bcond μ ℱ ζ) lam k - Wlam ζ (bcond μ ℱ ζ) lam (k + 1) | ℱ k]
      =ᵐ[μ] μ[Wlam ζ (bcond μ ℱ ζ) lam k | ℱ k]
        - μ[Wlam ζ (bcond μ ℱ ζ) lam (k + 1) | ℱ k] :=
    condExp_sub (hWint k) (hWint (k + 1)) (ℱ k)
  filter_upwards [hsub, condExp_Wlam_succ_le hlam hζ0 hζm hζi hWint k] with ω h1 h3
  simp only [Pi.sub_apply, Pi.zero_apply] at h1 ⊢
  have h2 : (μ[Wlam ζ (bcond μ ℱ ζ) lam k | ℱ k]) ω = Wlam ζ (bcond μ ℱ ζ) lam k ω := by
    rw [condExp_of_stronglyMeasurable (ℱ.le k) (stronglyMeasurable_Wlam hζm k) (hWint k)]
  rw [h1, h2]
  linarith

end Supermartingale



/-! ## `lem.saddle`(iii) at `c = a_u` for every `a > 0`

The paper obtains this from `q(c) = 0 = q(0)` and "`q` is not monotone". The inference
does not follow as stated, so we prove the statement directly. With
`σ = log (1 + λ a)` and `λ = λ_u(a_u)` the inequality `F_u(λ,a) ≥ u x_u` becomes

  `g σ ≥ g x_u`,  `g σ = σ + λ σ/(e^σ - 1)`,

so it suffices that `m σ = σ/(e^σ - 1)` is convex on `(0,∞)` (then `g' = 1 + λ m'` is
increasing and vanishes at `x_u`, since `1 + λ_u(a_u) m'(x_u) = 0` is exactly
`u a_u = u x_u - u + 1`). -/

section SaddleAll

/-- `m σ = σ / (e ^ σ - 1)`. -/
noncomputable def bose (s : ℝ) : ℝ := s / (Real.exp s - 1)

/-- The derivative of `m`. -/
noncomputable def md (s : ℝ) : ℝ := (Real.exp s - 1 - s * Real.exp s) / (Real.exp s - 1) ^ 2

/-- `g σ = σ + λ m σ`. -/
noncomputable def gfun (lam s : ℝ) : ℝ := s + lam * bose s

/-- The auxiliary function whose nonnegativity gives the convexity of `m`. -/
noncomputable def bfun (s : ℝ) : ℝ := s * Real.exp s + s - 2 * Real.exp s + 2

theorem exp_sub_one_pos {s : ℝ} (hs : 0 < s) : 0 < Real.exp s - 1 := by
  have h : Real.exp 0 < Real.exp s := Real.exp_lt_exp.mpr hs
  simpa using h

theorem bose_hasDerivAt {s : ℝ} (hs : 0 < s) : HasDerivAt bose (md s) s := by
  have hne : Real.exp s - 1 ≠ 0 := (exp_sub_one_pos hs).ne'
  have hE : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp s) s :=
    (Real.hasDerivAt_exp s).sub_const 1
  have h := (hasDerivAt_id s).div hE hne
  have hfun : bose = fun t : ℝ => t / (Real.exp t - 1) := rfl
  rw [hfun]
  convert h using 1
  simp only [md, id]
  ring

theorem bfun_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ bfun s := by
  have hb' : ∀ t ∈ Set.Ioi (0:ℝ),
      HasDerivAt (fun u : ℝ => u * Real.exp u - Real.exp u + 1) (t * Real.exp t) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => u * Real.exp u) (Real.exp t + t * Real.exp t) t := by
      have h := (hasDerivAt_id t).mul (Real.hasDerivAt_exp t)
      simpa [id_eq, one_mul] using h
    have h2 : HasDerivAt (fun u : ℝ => Real.exp u) (Real.exp t) t := Real.hasDerivAt_exp t
    have h := (h1.sub h2).add_const 1
    convert h using 1
    ring
  have hb'' : ∀ t ∈ Set.Ioi (0:ℝ),
      HasDerivAt bfun (t * Real.exp t - Real.exp t + 1) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => u * Real.exp u) (Real.exp t + t * Real.exp t) t := by
      have h := (hasDerivAt_id t).mul (Real.hasDerivAt_exp t)
      simpa [id_eq, one_mul] using h
    have h2 : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun u : ℝ => 2 * Real.exp u) (2 * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul 2
    have h := ((h1.add h2).sub h3).add_const 2
    have hfun : bfun = fun u : ℝ => u * Real.exp u + u - 2 * Real.exp u + 2 := rfl
    rw [hfun]
    convert h using 1
    ring
  have hcont1 : Continuous fun u : ℝ => u * Real.exp u - Real.exp u + 1 :=
    ((continuous_id.mul Real.continuous_exp).sub Real.continuous_exp).add continuous_const
  have hcont2 : Continuous bfun := by
    have h : Continuous fun u : ℝ => u * Real.exp u + u - 2 * Real.exp u + 2 :=
      (((continuous_id.mul Real.continuous_exp).add continuous_id).sub
        (continuous_const.mul Real.continuous_exp)).add continuous_const
    simpa only [bfun] using h
  have hmono1 : MonotoneOn (fun u : ℝ => u * Real.exp u - Real.exp u + 1) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont1.continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      exact (hb' t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hb' t ht).deriv]
      exact mul_nonneg (le_of_lt ht) (Real.exp_pos t).le
  have hmono2 : MonotoneOn bfun (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont2.continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      exact (hb'' t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hb'' t ht).deriv]
      have h1 := hmono1 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht.le
      have h0 : (fun u : ℝ => u * Real.exp u - Real.exp u + 1) 0 = 0 := by simp
      rw [h0] at h1
      exact h1
  have h0 : bfun 0 = 0 := by simp [bfun]
  have hfin := hmono2 (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
  rwa [h0] at hfin

theorem md_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt md (Real.exp s * bfun s / (Real.exp s - 1) ^ 3) s := by
  have hne : Real.exp s - 1 ≠ 0 := (exp_sub_one_pos hs).ne'
  have hN : HasDerivAt (fun t : ℝ => Real.exp t - 1 - t * Real.exp t) (-(s * Real.exp s)) s := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp s) s :=
      (Real.hasDerivAt_exp s).sub_const 1
    have h2 : HasDerivAt (fun t : ℝ => t * Real.exp t) (Real.exp s + s * Real.exp s) s := by
      have h := (hasDerivAt_id s).mul (Real.hasDerivAt_exp s)
      simpa [id_eq, one_mul] using h
    have h := h1.sub h2
    have hval : Real.exp s - (Real.exp s + s * Real.exp s) = -(s * Real.exp s) := by ring
    rw [hval] at h
    exact h
  have hD : HasDerivAt (fun t : ℝ => (Real.exp t - 1) ^ 2)
      (2 * (Real.exp s - 1) * Real.exp s) s := by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp s) s :=
      (Real.hasDerivAt_exp s).sub_const 1
    have h := h1.pow 2
    simpa using h
  have h := hN.div hD (pow_ne_zero 2 hne)
  have hfun : md = fun t : ℝ => (Real.exp t - 1 - t * Real.exp t) / (Real.exp t - 1) ^ 2 := rfl
  rw [hfun]
  convert h using 1
  simp only [bfun]
  field_simp
  ring

theorem md_monotoneOn : MonotoneOn md (Set.Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro t ht
    exact (md_hasDerivAt ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (md_hasDerivAt (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    have ht0 : 0 < t := interior_subset ht
    rw [(md_hasDerivAt ht0).deriv]
    have hD3 : 0 < (Real.exp t - 1) ^ 3 := by
      have := exp_sub_one_pos ht0
      positivity
    exact div_nonneg (mul_nonneg (Real.exp_pos t).le (bfun_nonneg ht0.le)) hD3.le

theorem gfun_hasDerivAt {lam s : ℝ} (hs : 0 < s) :
    HasDerivAt (gfun lam) (1 + lam * md s) s := by
  have h := (bose_hasDerivAt hs).const_mul lam
  have h2 : HasDerivAt (fun t : ℝ => t) 1 s := hasDerivAt_id s
  have h3 := h2.add h
  have hfun : gfun lam = fun t : ℝ => t + lam * bose t := rfl
  rw [hfun]
  exact h3

/-- `m (x_u) = 1/u`. -/
theorem bose_xu {u : ℝ} (hu : 1 < u) : bose (xu u) = 1 / u := by
  have hu0 : 0 < u := by linarith
  have hx : xu u ≠ 0 := (xu_pos hu).ne'
  have hexp : Real.exp (xu u) = 1 + u * xu u := exp_xu hu
  simp only [bose, hexp]
  field_simp
  ring

/-- The optimality identity `1 + λ_u(a_u) m'(x_u) = 0`, equivalently `g'(x_u) = 0`. -/
theorem one_add_lambdaU_md_xu {u : ℝ} (hu : 1 < u) :
    1 + lambdaU u (au u) * md (xu u) = 0 := by
  have hu0 : 0 < u := by linarith
  have hx : xu u ≠ 0 := (xu_pos hu).ne'
  have hAne : au u ≠ 0 := (au_pos hu).ne'
  have hexp : Real.exp (xu u) = 1 + u * xu u := exp_xu hu
  have hkey : u * au u = u * xu u - u + 1 := by
    simp only [au, one_div]
    field_simp
    ring
  have h1 : u * (1 + au u) - 1 = u * xu u := by
    have h := u_mul_one_add_au hu
    rw [h, hexp]
    ring
  have h2 : (1 : ℝ) + u * xu u - 1 = u * xu u := by ring
  simp only [md, lambdaU, hexp, h1, h2]
  field_simp
  nlinarith [hkey]

/-- `g` is minimal at `x_u`. -/
theorem gfun_le {lam x s : ℝ} (hlam : 0 < lam) (hx : 0 < x)
    (hgx : 1 + lam * md x = 0) (hs : 0 < s) : gfun lam x ≤ gfun lam s := by
  rcases lt_trichotomy s x with hlt | heq | hgt
  · have hcont : ContinuousOn (gfun lam) (Set.Icc s x) := fun t ht =>
      (gfun_hasDerivAt (lt_of_lt_of_le hs ht.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (gfun lam) (Set.Ioo s x) := fun t ht =>
      (gfun_hasDerivAt (lt_trans hs ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope (gfun lam) hlt hcont hdiff
    have ht0 : 0 < t := lt_trans hs ht.1
    have hmd : md t ≤ md x := md_monotoneOn ht0 hx ht.2.le
    have hgd : deriv (gfun lam) t = 1 + lam * md t := (gfun_hasDerivAt ht0).deriv
    have hnonpos : deriv (gfun lam) t ≤ 0 := by
      rw [hgd]; nlinarith
    have hpos : 0 < x - s := by linarith
    rw [hder, div_le_iff₀ hpos] at hnonpos
    linarith
  · rw [heq]
  · have hcont : ContinuousOn (gfun lam) (Set.Icc x s) := fun t ht =>
      (gfun_hasDerivAt (lt_of_lt_of_le hx ht.1)).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (gfun lam) (Set.Ioo x s) := fun t ht =>
      (gfun_hasDerivAt (lt_trans hx ht.1)).differentiableAt.differentiableWithinAt
    obtain ⟨t, ht, hder⟩ := exists_deriv_eq_slope (gfun lam) hgt hcont hdiff
    have ht0 : 0 < t := lt_trans hx ht.1
    have hmd : md x ≤ md t := md_monotoneOn hx ht0 ht.1.le
    have hgd : deriv (gfun lam) t = 1 + lam * md t := (gfun_hasDerivAt ht0).deriv
    have hnonneg : 0 ≤ deriv (gfun lam) t := by
      rw [hgd]; nlinarith
    have hpos : 0 < s - x := by linarith
    rw [hder, le_div_iff₀ hpos] at hnonneg
    linarith

/-- **`lem.saddle`(iii) at `c = a_u`, for every `a > 0`**, by the convexity of
`m σ = σ/(e^σ - 1)`. The paper proves the same statement with the `q` function; see
`Fu_lambdaU_au_ge` for that route. -/
theorem Fu_lambdaU_au_ge_bose {u : ℝ} (hu : 1 < u) {a : ℝ} (ha : 0 < a) :
    Iu u (au u) ≤ Fu u (lambdaU u (au u)) a := by
  have hu0 : 0 < u := by linarith
  have hx : 0 < xu u := xu_pos hu
  have hA : 0 < au u := au_pos hu
  have hexp := exp_xu hu
  have hexp1 : 1 < Real.exp (xu u) := by nlinarith
  have huA := u_mul_one_add_au hu
  have hlam : 0 < lambdaU u (au u) := by
    simp only [lambdaU]
    apply div_pos _ hA
    rw [huA]
    linarith
  set lam := lambdaU u (au u) with hlamdef
  have hlam' : 0 < lam := by rw [hlamdef]; exact hlam
  set sg := Real.log (1 + lam * a) with hsgdef
  have harg : 0 < 1 + lam * a := by nlinarith
  have hexpsg : Real.exp sg = 1 + lam * a := Real.exp_log harg
  have hsgpos : 0 < sg := by
    rw [hsgdef]
    exact Real.log_pos (by nlinarith)
  have hgx0 : 1 + lam * md (xu u) = 0 := by
    rw [hlamdef]
    exact one_add_lambdaU_md_xu hu
  have hgle : gfun lam (xu u) ≤ gfun lam sg := gfun_le hlam' hx hgx0 hsgpos
  have hgx : gfun lam (xu u) = xu u + lam / u := by
    simp only [gfun, bose_xu hu]
    field_simp
  have hla : lam * a = Real.exp sg - 1 := by rw [hexpsg]; ring
  have hmain : ((1 + a) / a) * sg = gfun lam sg := by
    have h1a : 1 / a = lam / (Real.exp sg - 1) := by
      rw [← hla]
      field_simp
    have hbose : bose sg = sg / (Real.exp sg - 1) := by simp only [bose, hexpsg]
    have hdiv : (1 + a) / a = 1 + 1 / a := by
      field_simp
      ring
    rw [hdiv, h1a]
    simp only [gfun, hbose]
    field_simp
    ring
  have hFu : Fu u lam a = u * gfun lam sg - lam := by
    have hmain' : ((1 + a) / a) * Real.log (1 + lam * a) = gfun lam sg := hmain
    simp only [Fu]
    rw [mul_assoc, hmain']
  have h2 : u * gfun lam (xu u) ≤ u * gfun lam sg :=
    mul_le_mul_of_nonneg_left hgle hu0.le
  have h3 : u * gfun lam (xu u) = u * xu u + lam := by
    rw [hgx]
    field_simp
    ring
  rw [hFu, Iu_au hu]
  linarith

end SaddleAll

end WeightedBMO
