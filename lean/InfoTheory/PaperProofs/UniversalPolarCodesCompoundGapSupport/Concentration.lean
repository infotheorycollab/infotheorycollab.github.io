import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.Charge
import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.CitedInputs

/-!
# Extrinsic concentration and transfer to `W_{1/2}` (Lemma 6)

* `var_bound`: by codeword symmetry and the Efron–Stein inequality (cited),
  `a_i (1 - a_i) ≤ Σ_{j ≠ i} E[(m_i - α_ij)²]`, where `a_i = E[m_i²]`;
* `softness_bound`: on the flagged mixture `W_θ`, `θ ∈ [1/4, 3/4]`,
  `a_i (1 - a_i) ≤ M A(θ)`;
* `secondMoment_deriv`: `|a_i'(θ)| ≤ M A(θ)`;
* `lemma6`: `a_i(1/2) (1 - a_i(1/2)) ≤ 3 M Δ / κ` with `Δ = H_S - H_E`, the
  code mutual-information gap `I(X; Y_E) - I(X; Y_S)` (nats).

The transfer uses the mean value theorem and the monotonicity of
`a_i ± (M/κ) H` instead of integrals.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Concentration

open CodeModel Interp LocalPair PairSlice Charge BinaryF Classical

variable {ℓ : ℕ} {K : Type} [Fintype K]

set_option linter.unusedSectionVars false

variable {r ν : K → ℝ}

/-! ### Averages -/

theorem expectAt_one (hν : LawOK ν) (x : Word ℓ) : expectAt ν r x (fun _ => 1) = 1 := by
  unfold expectAt; simp only [mul_one]; exact sum_lw_lik hν r ∅ x

theorem expect_shift_inv (C : Submodule (ZMod 2) (Word ℓ)) {F : Obs ℓ K → ℝ}
    (hF : ∀ x ∈ C, ∀ ω, F (shift x ω) = F ω) : expect ν r C F = expectAt ν r 0 F := by
  rw [expect_eq_avg]
  have h : ∀ c : C, expectAt ν r c F = expectAt ν r 0 F := fun c => by
    rw [expectAt_eq_zero_shift]; congr 1; funext ω; exact hF c c.2 ω
  rw [Finset.sum_congr rfl fun c _ => h c, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [(card_code_pos C).ne']

theorem expect_one (hν : LawOK ν) (C : Submodule (ZMod 2) (Word ℓ)) :
    expect ν r C (fun _ => 1) = 1 := by
  rw [expect_shift_inv C (fun _ _ _ => rfl), expectAt_one hν]

theorem post_sgn_shift (E : Finset (Fin ℓ)) (C : Submodule (ZMod 2) (Word ℓ)) {x : Word ℓ}
    (hx : x ∈ C) (i : Fin ℓ) (ω : Obs ℓ K) :
    post r E C (shift x ω) (fun c => sgn (c i)) = sgn (x i) * post r E C ω (fun c => sgn (c i)) := by
  rw [post_shift r _ C hx]
  unfold post
  simp only [Pi.add_apply, sgn_add]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem alpha2_shift (C : Submodule (ZMod 2) (Word ℓ)) {x : Word ℓ} (hx : x ∈ C) (i j : Fin ℓ)
    (ω : Obs ℓ K) : alpha2 r C i j (shift x ω) = sgn (x i) * alpha2 r C i j ω :=
  post_sgn_shift _ C hx i ω

theorem sq_shift_inv (C : Submodule (ZMod 2) (Word ℓ)) (i j : Fin ℓ) :
    ∀ x ∈ C, ∀ ω : Obs ℓ K, (ext r C i (shift x ω) - alpha2 r C i j (shift x ω)) ^ 2 =
      (ext r C i ω - alpha2 r C i j ω) ^ 2 := by
  intro x hx ω
  rw [ext_shift r C hx, alpha2_shift C hx, ← mul_sub, mul_pow, sgn_sq, one_mul]

theorem extsq_shift_inv (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ) :
    ∀ x ∈ C, ∀ ω : Obs ℓ K, ext r C i (shift x ω) ^ 2 = ext r C i ω ^ 2 := by
  intro x hx ω
  rw [ext_shift r C hx, mul_pow, sgn_sq, one_mul]

/-- Marginalizing coordinate `i` under the code mass. -/
theorem sum_mass_blind (hν : LawOK ν) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ)
    {F : Obs ℓ K → ℝ} (hF : Blind i F) :
    ∑ ω, lw ν ω * mass r ∅ C ω * F ω = ∑ ω, lw ν ω * mass r {i} C ω * F ω := by
  unfold mass
  have e (E : Finset (Fin ℓ)) : ∑ ω, lw ν ω * (∑ c : C, lik r E ω c) * F ω =
      ∑ c : C, ∑ ω, lw ν ω * lik r E ω c * F ω := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [e, e]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sum_lik_blind hν r ∅ i c hF, show insert i (∅ : Finset (Fin ℓ)) = {i} by simp]

theorem ext_blind (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ) : Blind i (ext r C i) :=
  fun ω o => ext_update r C i ω o

/-- **Tower property:** `E[(-1)^{X_i} m_i] = E[m_i²]`, written over codewords. -/
theorem tower (hν : LawOK ν) (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ) :
    ∑ c : C, sgn ((c : Word ℓ) i) * expectAt ν r c (ext r C i) =
      Fintype.card C * expect ν r C (fun ω => ext r C i ω ^ 2) := by
  have h1 : ∀ c : C, expectAt ν r c (ext r C i) =
      ∑ ω, lw ν ω * lik r {i} ω c * ext r C i ω := by
    intro c
    unfold expectAt
    rw [sum_lik_blind hν r ∅ i c (ext_blind C i), show insert i (∅ : Finset (Fin ℓ)) = {i} by simp]
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ ω, ∑ c : C, sgn ((c : Word ℓ) i) * (lw ν ω * lik r {i} ω c * ext r C i ω) =
      lw ν ω * mass r {i} C ω * ext r C i ω ^ 2 := by
    intro ω
    have := sum_mul_lik_eq hr {i} C ω (fun c => sgn (c i))
    have e : ∑ c : C, sgn ((c : Word ℓ) i) * (lw ν ω * lik r {i} ω c * ext r C i ω) =
        lw ν ω * ext r C i ω * ∑ c : C, sgn ((c : Word ℓ) i) * lik r {i} ω c := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    rw [e, this]
    unfold ext; ring
  rw [Finset.sum_congr rfl fun ω _ => h2 ω]
  have hb : Blind i (fun ω => ext r C i ω ^ 2) := fun ω o => by beta_reduce; rw [ext_update]
  rw [← sum_mass_blind hν C i hb]
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  field_simp [(card_code_pos C).ne']

/-- `E[m_i | X = 0] = a_i`. -/
theorem expectAt_zero_ext (hν : LawOK ν) (hr : RelOK r) (C : Submodule (ZMod 2) (Word ℓ))
    (i : Fin ℓ) : expectAt ν r 0 (ext r C i) = expect ν r C (fun ω => ext r C i ω ^ 2) := by
  have h := tower hν hr C i
  have hx : ∀ c : C, sgn ((c : Word ℓ) i) * expectAt ν r c (ext r C i) =
      expectAt ν r 0 (ext r C i) := by
    intro c
    rw [expectAt_eq_zero_shift]
    have : (fun ω => ext r C i (shift (c : Word ℓ) ω)) =
        fun ω => sgn ((c : Word ℓ) i) * ext r C i ω := funext fun ω => ext_shift r C c.2 i ω
    rw [this]
    unfold expectAt
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have := sgn_mul_self ((c : Word ℓ) i)
    linear_combination (lw ν ω * lik r ∅ ω 0 * ext r C i ω) * this
  rw [Finset.sum_congr rfl fun c _ => hx c, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at h
  exact mul_left_cancel₀ (card_code_pos C).ne' h

/-! ### Efron–Stein step -/

theorem expectAt_sq_dev (ν r : K → ℝ) (F : Obs ℓ K → ℝ) (a : ℝ) :
    expectAt ν r 0 (fun ω => (F ω - a) ^ 2) =
      expectAt ν r 0 (fun ω => F ω ^ 2) - 2 * a * expectAt ν r 0 F +
        a ^ 2 * expectAt ν r 0 (fun _ : Obs ℓ K => 1) := by
  unfold expectAt
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- **Efron–Stein for the extrinsic mean.** -/
theorem var_bound (hES : EfronStein) (hν : LawOK ν) (hr : RelOK r)
    (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ) :
    expect ν r C (fun ω => ext r C i ω ^ 2) - expect ν r C (fun ω => ext r C i ω ^ 2) ^ 2 ≤
      ∑ j, if j = i then 0 else
        expect ν r C (fun ω => (ext r C i ω - alpha2 r C i j ω) ^ 2) := by
  set a := expect ν r C (fun ω => ext r C i ω ^ 2)
  have hp0 : ∀ (k : Fin ℓ) (o : K × ZMod 2), 0 ≤ ν o.1 * bsw (r o.1) (o.2 + 0) :=
    fun _ o => mul_nonneg (hν.1 _) (bsw_nonneg (hr _).1 (hr _).2 _)
  have hp1 : ∀ k : Fin ℓ, ∑ o : K × ZMod 2, ν o.1 * bsw (r o.1) (o.2 + 0) = 1 :=
    fun _ => sum_label_bsw hν r 0
  have hblind : ∀ (j : Fin ℓ) (ω : Obs ℓ K) (o : K × ZMod 2),
      (fun j => if j = i then ext r C i else alpha2 r C i j) j (Function.update ω j o) =
        (fun j => if j = i then ext r C i else alpha2 r C i j) j ω := by
    intro j ω o
    by_cases h : j = i
    · subst h; simp only [if_true]; exact ext_update r C j ω o
    · simp only [h, if_false]; exact alpha2_blind_j C ω o
  have hE := hES ℓ (K × ZMod 2) (fun _ o => ν o.1 * bsw (r o.1) (o.2 + 0)) hp0 hp1
    (ext r C i) (fun j => if j = i then ext r C i else alpha2 r C i j) hblind
  have hP : ∀ ω : Obs ℓ K, ∏ k, ν (ω k).1 * bsw (r (ω k).1) ((ω k).2 + 0) =
      lw ν ω * lik r ∅ ω 0 := by
    intro ω
    unfold lw lik rel
    rw [← Finset.prod_mul_distrib]
    simp
  simp only [hP] at hE
  have hm : ∑ ω', lw ν ω' * lik r ∅ ω' 0 * ext r C i ω' = a := expectAt_zero_ext hν hr C i
  rw [hm] at hE
  have hL : ∑ ω, lw ν ω * lik r ∅ ω 0 * (ext r C i ω - a) ^ 2 = a - a ^ 2 := by
    have := expectAt_sq_dev ν r (ext r C i) a
    unfold expectAt at this
    rw [this]
    have h1 := expectAt_one (r := r) hν (0 : Word ℓ)
    have h2 := expectAt_zero_ext hν hr C i
    have h3 : expectAt ν r 0 (fun ω => ext r C i ω ^ 2) = a :=
      (expect_shift_inv C (extsq_shift_inv C i)).symm
    unfold expectAt at h1 h2 h3
    rw [h1, h2, h3]
    ring
  rw [hL] at hE
  refine hE.trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
  by_cases h : j = i
  · simp [h]
  · simp only [h, if_false]
    exact (expect_shift_inv C (sq_shift_inv C i j)).symm

/-! ### The concrete flagged mixture -/

variable {t u : ℝ}

/-- The Lemma 6 constant `M = 16 / (c (1 - t) t² (1 - u)²)`. -/
noncomputable def Mconst (t u : ℝ) : ℝ := 16 / (cst t * (1 - t) * t ^ 2 * (1 - u) ^ 2)

theorem cst_pos (hp : Params t u) : 0 < cst t := by
  unfold cst
  have := hp.t_pos; have := hp.t_lt_u; have := hp.u_lt_one
  have : 0 < (1 - t) / (1 + t) := div_pos (by linarith) (by linarith)
  positivity

theorem cprime_pos (hp : Params t u) : 0 < cst t * (1 - t) * t ^ 2 := by
  have := cst_pos hp; have := hp.t_pos; have : 0 < 1 - t := by linarith [hp.t_lt_u, hp.u_lt_one]
  positivity

theorem Mconst_pos (hp : Params t u) : 0 < Mconst t u := by
  unfold Mconst
  have := cprime_pos hp; have : 0 < 1 - u := by linarith [hp.u_lt_one]
  positivity

theorem lawW_ok (hp : Params t u) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : LawOK (lawW t u θ) :=
  mix_lawOK lawS_ok (lawQ_ok hp) hθ

theorem lawW_zero (θ : ℝ) : lawW t u θ 0 = 1 - θ := by
  simp [lawW, mix, lawS, lawQ]; ring

theorem supp_lawS (hp : Params t u) : ∀ a, lawS a ≠ 0 → rel4 t u a ≤ u := by
  intro a ha
  have hu := hp.t_pos.trans hp.t_lt_u
  fin_cases a <;> simp [lawS, rel4] at ha ⊢
  all_goals linarith [hp.t_pos, hp.t_lt_u]

theorem supp_lawQ (hp : Params t u) : ∀ a, lawQ t u a ≠ 0 → rel4 t u a ≤ u := by
  intro a ha
  have hu := hp.t_pos.trans hp.t_lt_u
  fin_cases a <;> simp [lawQ, rel4] at ha ⊢
  all_goals linarith [hp.t_pos, hp.t_lt_u]

theorem supp_lawW (hp : Params t u) (θ : ℝ) : ∀ a, lawW t u θ a ≠ 0 → rel4 t u a ≤ u := by
  intro a ha
  have hu := hp.t_pos.trans hp.t_lt_u
  fin_cases a <;> simp [lawW, mix, lawS, lawQ, rel4] at ha ⊢
  all_goals linarith [hp.t_pos, hp.t_lt_u]

/-- The charge of `j` against `i`: `E[(m_i - α_ij)²] ≤ M E[m_j² (1 - m_j²)]`, and the
same bound for the derivative term, through `T_ij`. -/
theorem covT_le (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) {i j : Fin ℓ} (hij : i ≠ j) (o₀ : Fin 4 × ZMod 2) :
    u ^ 2 / (1 - u) * covT (lawW t u θ) (rel4 t u) C i j o₀ ≤
      Mconst t u * expect (lawW t u θ) (rel4 t u) C (fun ω => g (ext (rel4 t u) C j ω)) := by
  have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hl := lawW_ok hp hθ'
  have hr := rel4_ok hp
  have hcl := charge_lower hij hl hr (a₀ := 0) (t := t) rfl hp.t_pos
    (by linarith [hp.t_lt_u, hp.u_lt_one]) C o₀
  rw [lawW_zero] at hcl
  have hT := covT_nonneg (i := i) (j := j) hl hr C o₀
  set T := covT (lawW t u θ) (rel4 t u) C i j o₀
  set G := expect (lawW t u θ) (rel4 t u) C (fun ω => g (ext (rel4 t u) C j ω))
  have hc := cprime_pos hp
  have hu0 : 0 < 1 - u := by linarith [hp.u_lt_one]
  have h1 : cst t * (1 - t) * t ^ 2 / 16 * T ≤ G := by
    have : cst t * (1 - t) * t ^ 2 / 16 * T ≤ (1 - θ) * (cst t * (1 - t) * t ^ 2 / 4) * T := by
      have : cst t * (1 - t) * t ^ 2 / 16 ≤ (1 - θ) * (cst t * (1 - t) * t ^ 2 / 4) := by
        nlinarith [hθ.2]
      exact mul_le_mul_of_nonneg_right this hT
    linarith
  have hu2 : u ^ 2 * (1 - u) ≤ 1 := by
    have := hp.u_lt_one; have := hp.t_pos.trans hp.t_lt_u
    have : u ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hM : u ^ 2 / (1 - u) ≤ Mconst t u * (cst t * (1 - t) * t ^ 2 / 16) := by
    have e : Mconst t u * (cst t * (1 - t) * t ^ 2 / 16) = 1 / (1 - u) ^ 2 := by
      unfold Mconst
      field_simp [hc.ne', hu0.ne']
      exact div_self (mul_pos (mul_pos (cst_pos hp) hp.t_pos)
        (by linarith [hp.t_lt_u, hp.u_lt_one])).ne'
    rw [e, div_le_div_iff₀ hu0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hu2 hu0.le]
  calc u ^ 2 / (1 - u) * T ≤ Mconst t u * (cst t * (1 - t) * t ^ 2 / 16) * T :=
        mul_le_mul_of_nonneg_right hM hT
    _ = Mconst t u * (cst t * (1 - t) * t ^ 2 / 16 * T) := by ring
    _ ≤ Mconst t u * G := mul_le_mul_of_nonneg_left h1 (Mconst_pos hp).le

theorem expect_g_nonneg (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (j : Fin ℓ) :
    0 ≤ expect (lawW t u θ) (rel4 t u) C (fun ω => g (ext (rel4 t u) C j ω)) := by
  have := expect_le (lawW_ok hp hθ) (rel4_ok hp) C (F := fun _ => 0)
    (G := fun ω => g (ext (rel4 t u) C j ω)) fun ω => g_nonneg_of_abs (abs_ext_le (rel4_ok hp) C j ω)
  unfold expect at this ⊢
  simpa using this

theorem soft_eq (ν r : K → ℝ) (C : Submodule (ZMod 2) (Word ℓ)) :
    soft ν r C = ∑ j, expect ν r C (fun ω => g (ext r C j ω)) := rfl

/-- **Lemma 6, first inequality.** -/
theorem softness_bound (hES : EfronStein) (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ))
    {θ : ℝ} (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) (i : Fin ℓ) :
    expect (lawW t u θ) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2) *
        (1 - expect (lawW t u θ) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2)) ≤
      Mconst t u * soft (lawW t u θ) (rel4 t u) C := by
  have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hl := lawW_ok hp hθ'
  have hr := rel4_ok hp
  have hv := var_bound hES hl hr C i
  obtain ⟨o₀⟩ := nonempty_obs hl
  rw [soft_eq, Finset.mul_sum]
  refine le_trans (by nlinarith [hv]) (hv.trans (Finset.sum_le_sum fun j _ => ?_))
  by_cases h : j = i
  · rw [if_pos h]
    exact mul_nonneg (Mconst_pos hp).le (expect_g_nonneg hp C hθ' j)
  · rw [if_neg h]
    have hij : i ≠ j := Ne.symm h
    have hu : u < 1 := hp.u_lt_one
    exact (charge_upper hij hl hr hu (supp_lawW hp θ) C o₀).trans (covT_le hp C hθ hij o₀)

/-- **Lemma 6, derivative bound.** -/
theorem secondMoment_deriv (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    ∃ a', HasDerivAt (fun θ => expect (lawW t u θ) (rel4 t u) C
        (fun ω => ext (rel4 t u) C i ω ^ 2)) a' θ ∧
      |a'| ≤ Mconst t u * soft (lawW t u θ) (rel4 t u) C := by
  have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hl := lawW_ok hp hθ'
  have hr := rel4_ok hp
  obtain ⟨o₀⟩ := nonempty_obs hl
  have e : (fun θ => expect (lawW t u θ) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2)) =
      fun θ => ∑ ω, lw (mix lawS (lawQ t u) θ) ω *
        (mass (rel4 t u) ∅ C ω / Fintype.card C * ext (rel4 t u) C i ω ^ 2) := by
    funext θ; unfold expect lawW; simp only [mul_assoc]
  rw [e]
  refine ⟨_, hasDerivAt_sum_lw lawS (lawQ t u) _ θ, ?_⟩
  have hd : ∑ a, (lawQ t u a - lawS a) = 0 := by
    rw [Finset.sum_sub_distrib, (lawQ_ok hp).2, lawS_ok.2, sub_self]
  rw [soft_eq, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  by_cases h : j = i
  · subst h
    have := deriv_term_self (ν := lawW t u θ) hl hr (fun a => lawQ t u a - lawS a) hd C j
    have h0 : ∑ ω, (lawQ t u (ω j).1 - lawS (ω j).1) * lwRest (mix lawS (lawQ t u) θ) j ω *
        (mass (rel4 t u) ∅ C ω / Fintype.card C * ext (rel4 t u) C j ω ^ 2) = 0 := this
    rw [h0, abs_zero]
    exact mul_nonneg (Mconst_pos hp).le (expect_g_nonneg hp C hθ' j)
  · have hij : i ≠ j := Ne.symm h
    exact (deriv_term_abs hij (ν := lawW t u θ) hl hr hp.u_lt_one (supp_lawS hp) (supp_lawQ hp)
      lawS_ok (lawQ_ok hp) C o₀).trans (covT_le hp C hθ hij o₀)

/-! ### Transfer to the common channel `W_{1/2}` -/

theorem expect_sq_mem (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ)) (i : Fin ℓ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ expect (lawW t u θ) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2) ∧
      expect (lawW t u θ) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2) ≤ 1 := by
  have hl := lawW_ok hp hθ
  have hr := rel4_ok hp
  constructor
  · have := expect_le hl hr C (F := fun _ => 0) (G := fun ω => ext (rel4 t u) C i ω ^ 2)
      fun ω => sq_nonneg _
    unfold expect at this ⊢; simpa using this
  · have := expect_le hl hr C (F := fun ω => ext (rel4 t u) C i ω ^ 2) (G := fun _ => 1)
      fun ω => ext_sq_le_one hr C i ω
    rwa [expect_one hl] at this

/-- **Lemma 6 (transfer).** With `Δ = H_S - H_E` the code mutual-information gap
`I(X; Y_E) - I(X; Y_S)` in nats, `a_i(1/2)(1 - a_i(1/2)) ≤ 3 M Δ / κ`. -/
theorem lemma6 (hES : EfronStein) (hp : Params t u) (C : Submodule (ZMod 2) (Word ℓ))
    (i : Fin ℓ) :
    expect (lawW t u (1 / 2)) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2) *
        (1 - expect (lawW t u (1 / 2)) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2)) ≤
      3 * Mconst t u * (condEnt lawS (rel4 t u) C - condEnt (lawE t) (rel4 t u) C) /
        kappa t u := by
  set H : ℝ → ℝ := fun θ => condEnt (lawW t u θ) (rel4 t u) C
  set A : ℝ → ℝ := fun θ => soft (lawW t u θ) (rel4 t u) C
  set a : ℝ → ℝ := fun θ => expect (lawW t u θ) (rel4 t u) C (fun ω => ext (rel4 t u) C i ω ^ 2)
  set M := Mconst t u
  set κ := kappa t u
  set Δ := condEnt lawS (rel4 t u) C - condEnt (lawE t) (rel4 t u) C
  have hκ : 0 < κ := hp.kappa_pos
  have hM : 0 < M := Mconst_pos hp
  have hr := rel4_ok hp
  -- derivative of `H`
  set H' : ℝ → ℝ := fun θ => -∑ j, expect (mix lawS (lawQ t u) θ) (rel4 t u) C
    (fun ω => gainFn (fun a => lawQ t u a - lawS a) (rel4 t u) (ext (rel4 t u) C j ω))
  have hHd : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' θ) θ := fun θ hθ =>
    hasDerivAt_condEnt lawS_ok (lawQ_ok hp) hr C hθ
  have hHle : ∀ θ ∈ Set.Icc (0 : ℝ) 1, H' θ ≤ -(κ * A θ) := fun θ hθ =>
    deriv_le_neg_soft lawS_ok (lawQ_ok hp) hr C hθ fun _ hm => gain_SQ_ge hp hm
  have hIcc : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), θ ∈ Set.Icc (0 : ℝ) 1 := fun θ hθ =>
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  -- derivative of `a`
  have hda : ∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∃ a', HasDerivAt a a' θ ∧ |a'| ≤ M * A θ :=
    fun θ hθ => secondMoment_deriv hp C i hθ
  choose! a' ha'd ha'le using hda
  -- ordering of the entropies
  have hord := fun θ hθ => lemma5_order (ℓ := ℓ) hp C (θ := θ) hθ
  have hHanti : AntitoneOn H (Set.Icc 0 1) := condEnt_W_antitone hp C
  have q1 : (1 / 4 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨le_refl _, by norm_num⟩
  have q3 : (3 / 4 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, le_refl _⟩
  have q2 : (1 / 2 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by norm_num, by norm_num⟩
  have hspan : H (1 / 4) - H (3 / 4) ≤ Δ := by
    have h1 := (hord (1 / 4) (hIcc _ q1)).2
    have h3 := (hord (3 / 4) (hIcc _ q3)).1
    simp only [H, Δ]; linarith
  have hHbd : ∀ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∀ y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      x ≤ y → 0 ≤ H x - H y ∧ H x - H y ≤ Δ := by
    intro x hx y hy hxy
    have h1 := hHanti (hIcc _ hx) (hIcc _ hy) hxy
    have h2 := hHanti (hIcc _ q1) (hIcc _ hx) hx.1
    have h3 := hHanti (hIcc _ hy) (hIcc _ q3) hy.2
    constructor <;> linarith
  -- mean value theorem: a good parameter with small softness
  have hcontH : ContinuousOn H (Set.Icc (1 / 4) (3 / 4)) := fun θ hθ =>
    (hHd θ (hIcc θ hθ)).continuousAt.continuousWithinAt
  obtain ⟨θs, hθs, hslope⟩ := exists_hasDerivAt_eq_slope H H' (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    hcontH fun θ hθ => hHd θ (hIcc θ (Set.Ioo_subset_Icc_self hθ))
  have hθs' : θs ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := Set.Ioo_subset_Icc_self hθs
  have hAs : A θs ≤ 2 * Δ / κ := by
    have h1 := hHle θs (hIcc _ hθs')
    rw [hslope] at h1
    rw [le_div_iff₀ hκ]
    have : (H (3 / 4) - H (1 / 4)) / (3 / 4 - 1 / 4) = 2 * (H (3 / 4) - H (1 / 4)) := by ring
    rw [this] at h1
    linarith
  -- monotone combinations
  have hcont : ∀ f : ℝ → ℝ, (∀ θ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4), ∃ f', HasDerivAt f f' θ) →
      ContinuousOn f (Set.Icc (1 / 4) (3 / 4)) := by
    intro f hf θ hθ
    obtain ⟨f', hf'⟩ := hf θ hθ
    exact hf'.continuousAt.continuousWithinAt
  have hplus : AntitoneOn (fun θ => a θ + M / κ * H θ) (Set.Icc (1 / 4) (3 / 4)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun θ => a' θ + M / κ * H' θ)
      (hcont _ fun θ hθ => ⟨_, (ha'd θ hθ).add ((hHd θ (hIcc θ hθ)).const_mul (M / κ))⟩)
      (fun θ hθ => ?_) (fun θ hθ => ?_)
    · rw [interior_Icc] at hθ
      have hθ' := Set.Ioo_subset_Icc_self hθ
      exact ((ha'd θ hθ').add ((hHd θ (hIcc θ hθ')).const_mul (M / κ))).hasDerivWithinAt
    · rw [interior_Icc] at hθ
      have hθ' := Set.Ioo_subset_Icc_self hθ
      have h1 := (abs_le.mp (ha'le θ hθ')).2
      have h2 := hHle θ (hIcc θ hθ')
      have h3 : M / κ * H' θ ≤ M / κ * (-(κ * A θ)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hM.le hκ.le)
      have h4 : M / κ * (-(κ * A θ)) = -(M * A θ) := by field_simp
      linarith
  have hminus : MonotoneOn (fun θ => a θ - M / κ * H θ) (Set.Icc (1 / 4) (3 / 4)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun θ => a' θ - M / κ * H' θ)
      (hcont _ fun θ hθ => ⟨_, (ha'd θ hθ).sub ((hHd θ (hIcc θ hθ)).const_mul (M / κ))⟩)
      (fun θ hθ => ?_) (fun θ hθ => ?_)
    · rw [interior_Icc] at hθ
      have hθ' := Set.Ioo_subset_Icc_self hθ
      exact ((ha'd θ hθ').sub ((hHd θ (hIcc θ hθ')).const_mul (M / κ))).hasDerivWithinAt
    · rw [interior_Icc] at hθ
      have hθ' := Set.Ioo_subset_Icc_self hθ
      have h1 := (abs_le.mp (ha'le θ hθ')).1
      have h2 := hHle θ (hIcc θ hθ')
      have h3 : M / κ * H' θ ≤ M / κ * (-(κ * A θ)) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg hM.le hκ.le)
      have h4 : M / κ * (-(κ * A θ)) = -(M * A θ) := by field_simp
      linarith
  -- `a` moves by at most `(M/κ) Δ` between `θs` and `1/2`
  have hMk : 0 ≤ M / κ := div_nonneg hM.le hκ.le
  have hmove : |a (1 / 2) - a θs| ≤ M / κ * Δ := by
    rw [abs_le]
    rcases le_total θs (1 / 2) with hle | hle
    · have p1 := hplus hθs' q2 hle
      have p2 := hminus hθs' q2 hle
      have hb := hHbd θs hθs' (1 / 2) q2 hle
      simp only at p1 p2
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb.2 hMk]
    · have p1 := hplus q2 hθs' hle
      have p2 := hminus q2 hθs' hle
      have hb := hHbd (1 / 2) q2 θs hθs' hle
      simp only at p1 p2
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hb.2 hMk]
  -- conclude with the 1-Lipschitz bound for `x (1 - x)` on `[0, 1]`
  have hsb := softness_bound hES hp C hθs' i
  have hm1 := expect_sq_mem hp C i (hIcc _ q2)
  have hm2 := expect_sq_mem hp C i (hIcc _ hθs')
  have hlip : a (1 / 2) * (1 - a (1 / 2)) ≤ a θs * (1 - a θs) + |a (1 / 2) - a θs| := by
    have e : a (1 / 2) * (1 - a (1 / 2)) - a θs * (1 - a θs) =
        (a (1 / 2) - a θs) * (1 - a (1 / 2) - a θs) := by ring
    have hb : |1 - a (1 / 2) - a θs| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hm1.1, hm1.2, hm2.1, hm2.2]
    have : (a (1 / 2) - a θs) * (1 - a (1 / 2) - a θs) ≤ |a (1 / 2) - a θs| := by
      calc (a (1 / 2) - a θs) * (1 - a (1 / 2) - a θs)
          ≤ |(a (1 / 2) - a θs) * (1 - a (1 / 2) - a θs)| := le_abs_self _
        _ = |a (1 / 2) - a θs| * |1 - a (1 / 2) - a θs| := abs_mul _ _
        _ ≤ |a (1 / 2) - a θs| * 1 := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
        _ = |a (1 / 2) - a θs| := mul_one _
    linarith
  have hfin : M * A θs ≤ 2 * M * Δ / κ := by
    have := mul_le_mul_of_nonneg_left hAs hM.le
    calc M * A θs ≤ M * (2 * Δ / κ) := this
      _ = 2 * M * Δ / κ := by ring
  have hlast : M / κ * Δ = M * Δ / κ := by ring
  calc a (1 / 2) * (1 - a (1 / 2)) ≤ a θs * (1 - a θs) + |a (1 / 2) - a θs| := hlip
    _ ≤ M * A θs + M / κ * Δ := add_le_add hsb hmove
    _ ≤ 2 * M * Δ / κ + M * Δ / κ := by rw [hlast] at *; linarith
    _ = 3 * M * Δ / κ := by ring

end Concentration
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
