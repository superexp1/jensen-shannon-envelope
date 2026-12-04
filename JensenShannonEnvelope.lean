import Mathlib

/-!
# Sharp 3D Universal Jensen-Shannon–Hellinger–Triangular Lower Envelope

For every pair of finite nonnegative weight functions `p, q : ι → ℝ` (in particular, every pair
of probability distributions `P, Q`),
```
  D_JS(P, Q) ≥ (2 * log 2 - 1) * H²(P, Q) + (1 - log 2) * Δ(P, Q),
```
where `D_JS` is the Jensen-Shannon divergence (in nats), `H²` is squared Hellinger divergence,
and `Δ` is Le Cam / triangular discrimination.

This bound **simultaneously dominates** both of Topsøe's classical lower bounds
(`Δ(P, Q) / 2` and `(log 2) * H²(P, Q)`), attaining exact equality both at `P = Q`
(matching the 2nd-order Fisher-information quadratic) and at `P ⊥ Q` (disjoint supports).

This module proves:
- `js_ge_hellinger_add_triangular_scalar`: Scalar inequality on `r ∈ [0, 1]` via an exact
  one-sign-change convex/concave split of `f''(r)`.
- `js_ge_hellinger_add_triangular_finset`: Universal finite-space form.
- `js_envelope_dominates_half_triangular`: Dominance over Topsøe's `Δ(P, Q) / 2` bound.
- `js_envelope_dominates_log2_hellinger`: Dominance over Topsøe's `(log 2) * H²(P, Q)` bound.
-/

namespace JensenShannonEnvelope

/-! ### Part 1: Information Theory — Universal 3D $f$-Divergence Envelopes -/

/-- The scalar Jensen-Shannon–Hellinger–Triangular residual on `r ∈ [0, 1]`:
`φ_JS(r) - (2 ln 2 - 1)(1 - √(1 - r²)) - (1 - ln 2) r²`. -/
private noncomputable def jsGap (r : ℝ) : ℝ :=
  ((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)) / 2 -
    (2 * Real.log 2 - 1) * (1 - Real.sqrt (1 - r ^ 2)) -
    (1 - Real.log 2) * r ^ 2

/-- Derivative of `jsGap` on `[0, 1)`. -/
private noncomputable def jsGap' (r : ℝ) : ℝ :=
  (Real.log (1 + r) - Real.log (1 - r)) / 2 -
    (2 * Real.log 2 - 1) * (r / Real.sqrt (1 - r ^ 2)) -
    2 * (1 - Real.log 2) * r

/-- Second derivative of `jsGap` on `[0, 1)`. -/
private noncomputable def jsGap'' (r : ℝ) : ℝ :=
  1 / (1 - r ^ 2) - (2 * Real.log 2 - 1) / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2)) -
    2 * (1 - Real.log 2)

private lemma hasDerivAt_jsGap {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt jsGap (jsGap' r) r := by
  have h1p : 0 < 1 + r := by linarith
  have h1m : 0 < 1 - r := by linarith
  have h1sq : 0 < 1 - r ^ 2 := by nlinarith
  have hd1 : HasDerivAt (fun x => (1 + x) * Real.log (1 + x)) (Real.log (1 + r) + 1) r := by
    have hlin : HasDerivAt (fun x : ℝ => 1 + x) 1 r := (hasDerivAt_id r).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + r)) r := hlin.log (ne_of_gt h1p)
    refine (hlin.mul hlog).congr_deriv ?_
    have hne : 1 + r ≠ 0 := ne_of_gt h1p
    field_simp
  have hd2 : HasDerivAt (fun x => (1 - x) * Real.log (1 - x)) (-(Real.log (1 - r) + 1)) r := by
    have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := (hasDerivAt_id r).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - r)) r := hlin.log (ne_of_gt h1m)
    refine (hlin.mul hlog).congr_deriv ?_
    have hne : 1 - r ≠ 0 := ne_of_gt h1m
    field_simp
    ring
  have hd_js : HasDerivAt (fun x => ((1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x)) / 2)
      ((Real.log (1 + r) - Real.log (1 - r)) / 2) r := by
    refine ((hd1.add hd2).div_const 2).congr_deriv ?_
    ring
  have hd_sqrt : HasDerivAt (fun x => Real.sqrt (1 - x ^ 2)) (-(r / Real.sqrt (1 - r ^ 2))) r := by
    have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r)
      refine (hsq.const_sub (1 : ℝ)).congr_deriv ?_
      ring
    refine (hinner.sqrt (ne_of_gt h1sq)).congr_deriv ?_
    ring
  have hd_hel : HasDerivAt (fun x => (2 * Real.log 2 - 1) * (1 - Real.sqrt (1 - x ^ 2)))
      ((2 * Real.log 2 - 1) * (r / Real.sqrt (1 - r ^ 2))) r := by
    refine ((hd_sqrt.const_sub (1 : ℝ)).const_mul (2 * Real.log 2 - 1)).congr_deriv ?_
    ring
  have hd_tri : HasDerivAt (fun x => (1 - Real.log 2) * x ^ 2) (2 * (1 - Real.log 2) * r) r := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r)
    refine (hsq.const_mul (1 - Real.log 2)).congr_deriv ?_
    ring
  unfold jsGap jsGap'
  exact (hd_js.sub hd_hel).sub hd_tri

private lemma hasDerivAt_jsGap' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasDerivAt jsGap' (jsGap'' r) r := by
  have h1p : 0 < 1 + r := by linarith
  have h1m : 0 < 1 - r := by linarith
  have h1sq : 0 < 1 - r ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr h1sq
  have hd_log : HasDerivAt (fun x => (Real.log (1 + x) - Real.log (1 - x)) / 2)
      (1 / (1 - r ^ 2)) r := by
    have h1 : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + r)) r :=
      ((hasDerivAt_id r).const_add (1 : ℝ)).log (ne_of_gt h1p)
    have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - r)) r :=
      ((hasDerivAt_id r).const_sub (1 : ℝ)).log (ne_of_gt h1m)
    refine ((h1.sub h2).div_const 2).congr_deriv ?_
    have h1pne : 1 + r ≠ 0 := ne_of_gt h1p
    have h1mne : 1 - r ≠ 0 := ne_of_gt h1m
    have h1sqne : 1 - r ^ 2 ≠ 0 := ne_of_gt h1sq
    field_simp
    ring
  have hd_frac : HasDerivAt (fun x => x / Real.sqrt (1 - x ^ 2))
      (1 / ((1 - r ^ 2) * Real.sqrt (1 - r ^ 2))) r := by
    have hd_sqrt : HasDerivAt (fun x => Real.sqrt (1 - x ^ 2)) (-(r / Real.sqrt (1 - r ^ 2))) r := by
      have hinner : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * r) r := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
          simpa using (hasDerivAt_pow 2 r)
        refine (hsq.const_sub (1 : ℝ)).congr_deriv ?_
        ring
      refine (hinner.sqrt (ne_of_gt h1sq)).congr_deriv ?_
      ring
    refine ((hasDerivAt_id r).div hd_sqrt (ne_of_gt hsq_pos)).congr_deriv ?_
    simp only [id_eq]
    have hsq_sq : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt (le_of_lt h1sq)
    have hsq_ne : Real.sqrt (1 - r ^ 2) ≠ 0 := ne_of_gt hsq_pos
    have h1sqne : 1 - r ^ 2 ≠ 0 := ne_of_gt h1sq
    field_simp
    rw [hsq_sq]
    ring
  have hd_lin : HasDerivAt (fun x : ℝ => 2 * (1 - Real.log 2) * x) (2 * (1 - Real.log 2)) r := by
    refine ((hasDerivAt_id r).const_mul (2 * (1 - Real.log 2))).congr_deriv ?_
    ring
  unfold jsGap' jsGap''
  refine ((hd_log.sub (hd_frac.const_mul (2 * Real.log 2 - 1))).sub hd_lin).congr_deriv ?_
  ring

private lemma continuousOn_jsGap : ContinuousOn jsGap (Set.Icc 0 1) := by
  unfold jsGap
  have h1 : Continuous (fun x : ℝ => (1 + x) * Real.log (1 + x)) :=
    Real.continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  have h3 : Continuous (fun x : ℝ => Real.sqrt (1 - x ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have h4 : Continuous (fun x : ℝ => (1 - Real.log 2) * x ^ 2) :=
    continuous_const.mul (continuous_pow 2)
  exact (((h1.add h2).div_const 2).sub (continuous_const.mul (continuous_const.sub h3))).sub h4
    |>.continuousOn

/-- **Scalar Sharp 3D Jensen-Shannon–Hellinger–Triangular Lower Envelope:**
For every `r ∈ [0, 1]`,
```
  ((1 + r) * log (1 + r) + (1 - r) * log (1 - r)) / 2
    ≥ (2 * log 2 - 1) * (1 - √(1 - r²)) + (1 - log 2) * r².
``` -/
theorem js_ge_hellinger_add_triangular_scalar {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (2 * Real.log 2 - 1) * (1 - Real.sqrt (1 - r ^ 2)) + (1 - Real.log 2) * r ^ 2 ≤
      ((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)) / 2 := by
  suffices h : 0 ≤ jsGap r by unfold jsGap at h; linarith
  have hlog_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  set a := 2 * Real.log 2 - 1
  set b := 2 * Real.log 2 - 2
  have ha : 0 < a := by linarith
  have hb : b < 0 := by linarith
  have hQ1 : a + 2 * b < 0 := by linarith
  have hdisc : 0 < b ^ 2 - 4 * a * b := by nlinarith
  set s0 := (-b + Real.sqrt (b ^ 2 - 4 * a * b)) / (2 * a)
  set s1 := (-b - Real.sqrt (b ^ 2 - 4 * a * b)) / (2 * a)
  have hsq_disc : Real.sqrt (b ^ 2 - 4 * a * b) ^ 2 = b ^ 2 - 4 * a * b :=
    Real.sq_sqrt (le_of_lt hdisc)
  have hQ_fact : ∀ s : ℝ, a * s ^ 2 + b * s + b = a * (s - s0) * (s - s1) := by
    intro s
    have hane : a ≠ 0 := ne_of_gt ha
    have h1 : a * (s - s0) * (s - s1) =
        (4 * a ^ 2 * s ^ 2 + 4 * a * b * s + b ^ 2 - Real.sqrt (b ^ 2 - 4 * a * b) ^ 2) / (4 * a) := by
      simp only [s0, s1]
      field_simp
      ring
    rw [h1, hsq_disc]
    field_simp
    ring
  have hs1_neg : s1 < 0 := by
    have hlt : -b < Real.sqrt (b ^ 2 - 4 * a * b) := by
      have : (-b) ^ 2 < Real.sqrt (b ^ 2 - 4 * a * b) ^ 2 := by rw [hsq_disc]; nlinarith
      nlinarith [Real.sqrt_nonneg (b ^ 2 - 4 * a * b)]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hs0_gt1 : 1 < s0 := by
    have h1 := hQ_fact 1
    have h1s1 : 0 < 1 - s1 := by linarith
    have hpos : 0 < a * (1 - s1) := mul_pos ha h1s1
    have hneg : a * (1 - s1) * (1 - s0) < 0 := by linarith
    have : 1 - s0 < 0 := by nlinarith
    linarith
  set r0 := Real.sqrt (1 - 1 / s0 ^ 2)
  have hs0_sq_gt1 : 1 < s0 ^ 2 := by nlinarith
  have hr0_inner_pos : 0 < 1 - 1 / s0 ^ 2 := by
    have : 1 / s0 ^ 2 < 1 := (div_lt_one (by positivity)).mpr hs0_sq_gt1
    linarith
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr hr0_inner_pos
  have hr0_lt1 : r0 < 1 := by
    have hsq : r0 ^ 2 < 1 ^ 2 := by
      rw [Real.sq_sqrt (le_of_lt hr0_inner_pos)]
      have : 0 < 1 / s0 ^ 2 := by positivity
      linarith
    nlinarith [Real.sqrt_nonneg (1 - 1 / s0 ^ 2)]
  -- Express `jsGap'' x` via `s = (1 - x²)^(-1/2)`
  have hdd_eq : ∀ x : ℝ, 0 ≤ x → x < 1 →
      let s := (Real.sqrt (1 - x ^ 2))⁻¹
      jsGap'' x = -(s - 1) * (a * (s - s0) * (s - s1)) := by
    intro x hx0 hx1 s
    have h1sq : 0 < 1 - x ^ 2 := by nlinarith
    have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1sq
    have hs_sq : s ^ 2 = (1 - x ^ 2)⁻¹ := by
      simp only [s, inv_pow, Real.sq_sqrt (le_of_lt h1sq)]
    have hs_cube : s ^ 3 = ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2))⁻¹ := by
      rw [pow_succ, hs_sq, ← mul_inv]
    rw [← hQ_fact s]
    unfold jsGap''
    have hstep : 1 / (1 - x ^ 2) - a / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) + b =
        s ^ 2 - a * s ^ 3 + b := by
      rw [hs_sq, hs_cube]; ring
    have hab : a - b = 1 := by simp only [a, b]; ring
    have hlin : -2 * (1 - Real.log 2) = b := by simp only [b]; ring
    calc 1 / (1 - x ^ 2) - (2 * Real.log 2 - 1) / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) -
            2 * (1 - Real.log 2)
        = 1 / (1 - x ^ 2) - a / ((1 - x ^ 2) * Real.sqrt (1 - x ^ 2)) + b := by
          simp only [a, b]; ring
      _ = s ^ 2 - a * s ^ 3 + b := hstep
      _ = -(s - 1) * (a * s ^ 2 + b * s + b) := by nlinarith [hab]
  -- Evaluate endpoints: `jsGap 0 = 0`, `jsGap 1 = 0`, `jsGap' 0 = 0`
  have h0 : jsGap 0 = 0 := by unfold jsGap; norm_num
  have h1 : jsGap 1 = 0 := by unfold jsGap; norm_num; ring
  have hd0 : jsGap' 0 = 0 := by unfold jsGap'; norm_num
  -- Monotonicity of `jsGap'` on `[0, r0]` -> `jsGap' ≥ 0` on `[0, r0]` -> `jsGap ≥ 0` on `[0, r0]`
  have hmono_d : MonotoneOn jsGap' (Set.Icc 0 r0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r0) ?_ ?_ ?_
    · intro x hx
      exact (hasDerivAt_jsGap' hx.1 (lt_of_le_of_lt hx.2 hr0_lt1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_jsGap' (le_of_lt hx.1) (lt_trans hx.2 hr0_lt1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := le_of_lt hx.1
      have hx1 : x < 1 := lt_trans hx.2 hr0_lt1
      rw [(hasDerivAt_jsGap' hx0 hx1).deriv, hdd_eq x hx0 hx1]
      set s := (Real.sqrt (1 - x ^ 2))⁻¹
      have h1sq : 0 < 1 - x ^ 2 := by nlinarith
      have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1sq
      have hsq_le1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_one]; nlinarith
      have hs_ge1 : 1 ≤ s := one_le_inv₀ hsq_pos |>.mpr hsq_le1
      have hx_le_r0 : x ≤ r0 := le_of_lt hx.2
      have hsq_ge : 1 / s0 ≤ Real.sqrt (1 - x ^ 2) := by
        have h1 : 1 / s0 ^ 2 ≤ 1 - x ^ 2 := by
          have hxsq : x ^ 2 ≤ r0 ^ 2 := pow_le_pow_left₀ hx0 hx_le_r0 2
          rw [Real.sq_sqrt (le_of_lt hr0_inner_pos)] at hxsq
          linarith only [hxsq]
        have h2 : (1 / s0) ^ 2 ≤ Real.sqrt (1 - x ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt h1sq), div_pow, one_pow]
          exact h1
        exact (sq_le_sq₀ (div_nonneg zero_le_one (le_of_lt (lt_trans zero_lt_one hs0_gt1))) (le_of_lt hsq_pos)).mp h2
      have hs_le_s0 : s ≤ s0 := by
        rw [show s = 1 / Real.sqrt (1 - x ^ 2) by simp [s, one_div]]
        rw [div_le_iff₀ hsq_pos]
        have := (div_le_iff₀ (lt_trans zero_lt_one hs0_gt1)).mp hsq_ge
        linarith only [this]
      have hs_sub_s1 : 0 < s - s1 := by linarith only [hs_ge1, hs1_neg]
      have hprod : a * (s - s0) * (s - s1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) (sub_nonpos.mpr hs_le_s0)) (le_of_lt hs_sub_s1)
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hs_ge1]) hprod
  have hmono_f : MonotoneOn jsGap (Set.Icc 0 r0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r0)
      (continuousOn_jsGap.mono (Set.Icc_subset_Icc_right (le_of_lt hr0_lt1))) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_jsGap (le_of_lt hx.1) (lt_trans hx.2 hr0_lt1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_jsGap (le_of_lt hx.1) (lt_trans hx.2 hr0_lt1)).deriv]
      have := hmono_d ⟨le_rfl, le_of_lt hr0_pos⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ (le_of_lt hx.1)
      linarith
  have hr0_nn : 0 ≤ jsGap r0 := by
    have := hmono_f ⟨le_rfl, le_of_lt hr0_pos⟩ ⟨le_of_lt hr0_pos, le_rfl⟩ (le_of_lt hr0_pos)
    linarith
  -- Split `r ≤ r0` vs `r0 < r`
  rcases le_or_gt r r0 with hr_le | hr_gt
  · have := hmono_f ⟨le_rfl, le_of_lt hr0_pos⟩ ⟨hr0, hr_le⟩ hr0
    linarith
  · rcases eq_or_lt_of_le hr1 with rfl | hr_lt1
    · linarith
    · -- Antitonicity of `jsGap'` on `[r0, 1)` + MVT on `[r0, r]` and `[r, 1]`
      have hanti_d : AntitoneOn jsGap' (Set.Ico r0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ico r0 1) ?_ ?_ ?_
        · intro x hx
          exact (hasDerivAt_jsGap' (le_trans (le_of_lt hr0_pos) hx.1) hx.2).continuousAt.continuousWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          exact (hasDerivAt_jsGap' (le_trans (le_of_lt hr0_pos) (le_of_lt hx.1)) hx.2).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Ico] at hx
          have hx0 : 0 ≤ x := le_trans (le_of_lt hr0_pos) (le_of_lt hx.1)
          rw [(hasDerivAt_jsGap' hx0 hx.2).deriv, hdd_eq x hx0 hx.2]
          set s := (Real.sqrt (1 - x ^ 2))⁻¹
          have hx_lt1 : x < 1 := hx.2
          have h1sq : 0 < 1 - x ^ 2 := by nlinarith only [hx0, hx_lt1]
          have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1sq
          have hsq_le1 : Real.sqrt (1 - x ^ 2) ≤ 1 := by rw [Real.sqrt_le_one]; linarith only [sq_nonneg x]
          have hs_ge1 : 1 ≤ s := one_le_inv₀ hsq_pos |>.mpr hsq_le1
          have hsq_le : Real.sqrt (1 - x ^ 2) ≤ 1 / s0 := by
            have h1 : 1 - x ^ 2 ≤ 1 / s0 ^ 2 := by
              have hxsq : r0 ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (le_of_lt hr0_pos) (le_of_lt hx.1) 2
              rw [Real.sq_sqrt (le_of_lt hr0_inner_pos)] at hxsq
              linarith only [hxsq]
            have h2 : Real.sqrt (1 - x ^ 2) ^ 2 ≤ (1 / s0) ^ 2 := by
              rw [Real.sq_sqrt (le_of_lt h1sq), div_pow, one_pow]
              exact h1
            exact (sq_le_sq₀ (le_of_lt hsq_pos) (div_nonneg zero_le_one (le_of_lt (lt_trans zero_lt_one hs0_gt1)))).mp h2
          have hs_ge_s0 : s0 ≤ s := by
            rw [show s = 1 / Real.sqrt (1 - x ^ 2) by simp [s, one_div]]
            rw [le_div_iff₀ hsq_pos]
            have := (le_div_iff₀ (lt_trans zero_lt_one hs0_gt1)).mp hsq_le
            linarith only [this]
          have hs_sub_s1 : 0 < s - s1 := by linarith only [hs_ge1, hs1_neg]
          have hprod : 0 ≤ a * (s - s0) * (s - s1) :=
            mul_nonneg (mul_nonneg (le_of_lt ha) (sub_nonneg.mpr hs_ge_s0)) (le_of_lt hs_sub_s1)
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hs_ge1]) hprod
      have ⟨c1, hc1_mem, hc1_eq⟩ := exists_hasDerivAt_eq_slope jsGap jsGap' hr_gt
        (continuousOn_jsGap.mono (Set.Icc_subset_Icc (le_of_lt hr0_pos) hr1))
        (fun x hx => hasDerivAt_jsGap (le_trans (le_of_lt hr0_pos) (le_of_lt hx.1)) (lt_trans hx.2 hr_lt1))
      have ⟨c2, hc2_mem, hc2_eq⟩ := exists_hasDerivAt_eq_slope jsGap jsGap' hr_lt1
        (continuousOn_jsGap.mono (Set.Icc_subset_Icc hr0 le_rfl))
        (fun x hx => hasDerivAt_jsGap (le_trans hr0 (le_of_lt hx.1)) hx.2)
      have hc1_le_c2 : c1 ≤ c2 := le_of_lt (lt_trans hc1_mem.2 hc2_mem.1)
      have hslope_le : jsGap' c2 ≤ jsGap' c1 :=
        hanti_d ⟨le_of_lt hc1_mem.1, lt_trans hc1_mem.2 hr_lt1⟩
          ⟨le_of_lt (lt_trans hr_gt hc2_mem.1), hc2_mem.2⟩ hc1_le_c2
      rw [hc1_eq, hc2_eq, h1] at hslope_le
      have hden1 : 0 < r - r0 := by linarith
      have hden2 : 0 < 1 - r := by linarith
      have hcross : (0 - jsGap r) * (r - r0) ≤ (jsGap r - jsGap r0) * (1 - r) := by
        have := (div_le_div_iff₀ hden2 hden1).mp hslope_le
        linarith
      nlinarith

/-- **Universal Finite-Space Form of the Sharp 3D Jensen-Shannon–Hellinger–Triangular Lower Envelope:**
For ANY finite index set `S` and ANY nonnegative weights `p, q : ι → ℝ` (not even requiring `∑ p = 1`!),
```
  (2 * log 2 - 1) * ∑ ((p_i + q_i)/2 - √(p_i * q_i))
    + (1 - log 2) * ∑ (p_i - q_i)² / (2 * (p_i + q_i))
  ≤ ∑ (p_i * log (2 * p_i / (p_i + q_i)) + q_i * log (2 * q_i / (p_i + q_i))) / 2.
```
When `∑ p_i = ∑ q_i = 1`, this is exactly
`D_JS(P, Q) ≥ (2 * log 2 - 1) * H²(P, Q) + (1 - log 2) * Δ(P, Q)`. -/
theorem js_ge_hellinger_add_triangular_finset {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i) :
    (2 * Real.log 2 - 1) * (∑ i ∈ S, ((p i + q i) / 2 - Real.sqrt (p i * q i))) +
      (1 - Real.log 2) * (∑ i ∈ S, (p i - q i) ^ 2 / (2 * (p i + q i))) ≤
      ∑ i ∈ S, (p i * Real.log (2 * p i / (p i + q i)) +
        q i * Real.log (2 * q i / (p i + q i))) / 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hpi := hp i hi
  have hqi := hq i hi
  rcases eq_or_lt_of_le (add_nonneg hpi hqi) with hsum0 | hsum_pos
  · have hpi0 : p i = 0 := by linarith
    have hqi0 : q i = 0 := by linarith
    simp [hpi0, hqi0]
  · set m := (p i + q i) / 2
    have hm_pos : 0 < m := by positivity
    set r := |p i - q i| / (p i + q i)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r ≤ 1 := by
      rw [div_le_one hsum_pos, abs_le]
      constructor <;> linarith
    have hsc := js_ge_hellinger_add_triangular_scalar hr0 hr1
    have hmul := mul_le_mul_of_nonneg_left hsc (le_of_lt hm_pos)
    -- Match each of the three terms to `m * φ(r)`!
    have h1r_sq : 1 - r ^ 2 = 4 * p i * q i / (p i + q i) ^ 2 := by
      have hne : p i + q i ≠ 0 := ne_of_gt hsum_pos
      simp only [r, div_pow, sq_abs]
      field_simp
      ring
    have hhel : m * (1 - Real.sqrt (1 - r ^ 2)) = (p i + q i) / 2 - Real.sqrt (p i * q i) := by
      rw [h1r_sq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hsum_pos)]
      have h4 : Real.sqrt (4 * p i * q i) = 2 * Real.sqrt (p i * q i) := by
        rw [show 4 * p i * q i = (2 : ℝ) ^ 2 * (p i * q i) by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      rw [h4]
      simp only [m]
      have hne : p i + q i ≠ 0 := ne_of_gt hsum_pos
      field_simp
    have htri : m * r ^ 2 = (p i - q i) ^ 2 / (2 * (p i + q i)) := by
      simp only [m, r, div_pow, sq_abs]
      have hne : p i + q i ≠ 0 := ne_of_gt hsum_pos
      field_simp
    have hjs : m * (((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)) / 2) =
        (p i * Real.log (2 * p i / (p i + q i)) + q i * Real.log (2 * q i / (p i + q i))) / 2 := by
      have hne : p i + q i ≠ 0 := ne_of_gt hsum_pos
      rcases le_total (q i) (p i) with hqp | hpq
      · have habs : |p i - q i| = p i - q i := abs_of_nonneg (by linarith)
        have h1p : 1 + r = 2 * p i / (p i + q i) := by simp only [r, habs]; field_simp; ring
        have h1m : 1 - r = 2 * q i / (p i + q i) := by simp only [r, habs]; field_simp; ring
        rw [h1p, h1m]
        simp only [m]
        field_simp
      · have habs : |p i - q i| = q i - p i := by
          rw [abs_of_nonpos (by linarith)]; ring
        have h1p : 1 + r = 2 * q i / (p i + q i) := by simp only [r, habs]; field_simp; ring
        have h1m : 1 - r = 2 * p i / (p i + q i) := by simp only [r, habs]; field_simp; ring
        rw [h1p, h1m]
        simp only [m]
        field_simp
        ring
    have hlhs : m * ((2 * Real.log 2 - 1) * (1 - Real.sqrt (1 - r ^ 2)) + (1 - Real.log 2) * r ^ 2) =
        (2 * Real.log 2 - 1) * ((p i + q i) / 2 - Real.sqrt (p i * q i)) +
        (1 - Real.log 2) * ((p i - q i) ^ 2 / (2 * (p i + q i))) := by
      rw [mul_add, ← mul_assoc, mul_comm m (2 * Real.log 2 - 1), mul_assoc, hhel,
          ← mul_assoc, mul_comm m (1 - Real.log 2), mul_assoc, htri]
    rw [hlhs, hjs] at hmul
    exact hmul
/-- Our 3D lower envelope dominates Topsøe's classical `Δ(P, Q) / 2` lower bound everywhere
(since `H²(P, Q) ≥ Δ(P, Q) / 2` and `2 * log 2 - 1 > 0`). -/
theorem js_envelope_dominates_half_triangular {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i) :
    (∑ i ∈ S, (p i - q i) ^ 2 / (2 * (p i + q i))) / 2 ≤
      (2 * Real.log 2 - 1) * (∑ i ∈ S, ((p i + q i) / 2 - Real.sqrt (p i * q i))) +
      (1 - Real.log 2) * (∑ i ∈ S, (p i - q i) ^ 2 / (2 * (p i + q i))) := by
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hhel_ge : (∑ i ∈ S, (p i - q i) ^ 2 / (2 * (p i + q i))) / 2 ≤
      ∑ i ∈ S, ((p i + q i) / 2 - Real.sqrt (p i * q i)) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    have hpi := hp i hi
    have hqi := hq i hi
    rcases eq_or_lt_of_le (add_nonneg hpi hqi) with hsum0 | hsum_pos
    · have hpi0 : p i = 0 := by linarith
      have hqi0 : q i = 0 := by linarith
      simp [hpi0, hqi0]
    · have hsq_nn : 0 ≤ (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := sq_nonneg _
      have hsq_p : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt hpi
      have hsq_q : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt hqi
      have hsq_pq : Real.sqrt (p i) * Real.sqrt (q i) = Real.sqrt (p i * q i) :=
        (Real.sqrt_mul hpi (q i)).symm
      have h2ge : 0 ≤ (p i + q i) / 2 - Real.sqrt (p i * q i) := by nlinarith
      -- `2 * ((p+q)/2 - √(pq)) = (√p - √q)² = (p-q)² / (√p + √q)² ≥ (p-q)² / (2*(p+q))`
      have hmul : (p i - q i) ^ 2 ≤ 2 * (p i + q i) * ((p i + q i) - 2 * Real.sqrt (p i * q i)) := by
        have h1 : (p i + q i) - 2 * Real.sqrt (p i * q i) = (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
          nlinarith [hsq_p, hsq_q, hsq_pq]
        have h2 : (p i - q i) ^ 2 = (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 *
            (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 := by
          have : p i - q i = (Real.sqrt (p i) - Real.sqrt (q i)) * (Real.sqrt (p i) + Real.sqrt (q i)) := by
            nlinarith [hsq_p, hsq_q]
          rw [this, mul_pow]
        have h3 : (Real.sqrt (p i) + Real.sqrt (q i)) ^ 2 ≤ 2 * (p i + q i) := by
          nlinarith [hsq_p, hsq_q, sq_nonneg (Real.sqrt (p i) - Real.sqrt (q i))]
        rw [h1, h2]
        nlinarith
      have hden : 0 < 2 * (p i + q i) := by positivity
      rw [div_div, div_le_iff₀ (by positivity : 0 < 2 * (p i + q i) * 2)]
      linarith
  nlinarith

/-- Our 3D lower envelope also dominates Topsøe's classical `(log 2) * H²(P, Q)` lower bound
everywhere (since `H²(P, Q) ≤ Δ(P, Q)` and `1 - log 2 > 0`). -/
theorem js_envelope_dominates_log2_hellinger {ι : Type*} (S : Finset ι) (p q : ι → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i) :
    Real.log 2 * (∑ i ∈ S, ((p i + q i) / 2 - Real.sqrt (p i * q i))) ≤
      (2 * Real.log 2 - 1) * (∑ i ∈ S, ((p i + q i) / 2 - Real.sqrt (p i * q i))) +
      (1 - Real.log 2) * (∑ i ∈ S, (p i - q i) ^ 2 / (2 * (p i + q i))) := by
  have hlog : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hhel_le : ∑ i ∈ S, ((p i + q i) / 2 - Real.sqrt (p i * q i)) ≤
      ∑ i ∈ S, (p i - q i) ^ 2 / (2 * (p i + q i)) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hpi := hp i hi
    have hqi := hq i hi
    rcases eq_or_lt_of_le (add_nonneg hpi hqi) with hsum0 | hsum_pos
    · have hpi0 : p i = 0 := by linarith
      have hqi0 : q i = 0 := by linarith
      simp [hpi0, hqi0]
    · have hsq_pq : Real.sqrt (p i * q i) ^ 2 = p i * q i := Real.sq_sqrt (mul_nonneg hpi hqi)
      have hden : 0 < 2 * (p i + q i) := by positivity
      rw [le_div_iff₀ hden]
      have hmul : ((p i + q i) / 2 - Real.sqrt (p i * q i)) * (2 * (p i + q i)) =
          (p i + q i) ^ 2 - 2 * (p i + q i) * Real.sqrt (p i * q i) := by ring
      rw [hmul]
      -- `(p+q)² - 2(p+q)√(pq) ≤ (p-q)² ⟺ 4pq ≤ 2(p+q)√(pq) ⟺ 2√(pq) ≤ p + q`!
      have ham : 2 * Real.sqrt (p i * q i) ≤ p i + q i := by
        have : (2 * Real.sqrt (p i * q i)) ^ 2 ≤ (p i + q i) ^ 2 := by
          rw [mul_pow, hsq_pq]; nlinarith [sq_nonneg (p i - q i)]
        nlinarith [Real.sqrt_nonneg (p i * q i)]
      have : 4 * (p i * q i) ≤ 2 * (p i + q i) * Real.sqrt (p i * q i) := by
        have h1 : 4 * (p i * q i) = (2 * Real.sqrt (p i * q i)) * (2 * Real.sqrt (p i * q i)) := by
          nlinarith [hsq_pq]
        have h2 : (2 * Real.sqrt (p i * q i)) * (2 * Real.sqrt (p i * q i)) ≤
            (p i + q i) * (2 * Real.sqrt (p i * q i)) :=
          mul_le_mul_of_nonneg_right ham (mul_nonneg (by norm_num) (Real.sqrt_nonneg (p i * q i)))
        linarith
      linarith
  nlinarith

end JensenShannonEnvelope
