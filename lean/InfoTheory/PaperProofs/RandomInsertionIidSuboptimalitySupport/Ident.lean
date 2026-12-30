import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Fair

/-! # Lemma 1: the information identity. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ} {n : ℕ}

/-- Joint weight of input and history. -/
def jw (p : ℝ) (P : (Fin n → Bool) → ℝ) (ω : (Fin n → Bool) × (Fin n → Option Bool)) : ℝ :=
  P ω.1 * hw p ω.2

/-- The output as a random variable on the joint space. -/
def Yv (ω : (Fin n → Bool) × (Fin n → Option Bool)) : List Bool := out ω.1 ω.2

/-- The output length. -/
def Sv (ω : (Fin n → Bool) × (Fin n → Option Bool)) : ℕ := (out ω.1 ω.2).length

/-- Mutual information `I(X;Y)` in bits for the input law `P`. -/
def MI (p : ℝ) (P : (Fin n → Bool) → ℝ) : ℝ :=
  (ent (jw p P) (fun ω => ω.1) + ent (jw p P) Yv - ent (jw p P) (fun ω => (ω.1, Yv ω))) /
    Real.log 2

/-- `E H_n(X)` in nats. -/
def EHP (p : ℝ) (P : (Fin n → Bool) → ℝ) : ℝ := ∑ x, P x * HH p x

/-- `D_Y = Σ_y P(y) log (P(y) / (P_S(|y|) 2^{-|y|}))`, in nats. -/
def DY (p : ℝ) (P : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ ω, jw p P ω * Real.log (mass (jw p P) Yv ω / (mass (jw p P) Sv ω * (2 : ℝ)⁻¹ ^ Sv ω))

/-- `D(P_X ‖ U_n)` in nats. -/
def KLU (P : (Fin n → Bool) → ℝ) : ℝ := ∑ x, P x * Real.log (P x * 2 ^ n)

/-- The uniform input law. -/
def unif (n : ℕ) : (Fin n → Bool) → ℝ := fun _ => (2 : ℝ)⁻¹ ^ n

theorem sum_unif (n : ℕ) : ∑ x : Fin n → Bool, unif n x = 1 := by
  simp [unif, Fintype.card_fun]

/-- Entropy of the history: `n (h(p) + p log 2)` in nats. -/
theorem ent_hw (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ent (hw p) (id : (Fin n → Option Bool) → (Fin n → Option Bool)) =
      n * (Real.binEntropy p + p * Real.log 2) := by
  induction n with
  | zero =>
    unfold ent; simp [mass, hw]
  | succ n ih =>
    set e := Fin.consEquiv fun _ : Fin (n + 1) => Option Bool
    rw [← ent_equiv e, hw_comp_cons]
    rw [ent_congr (G := fun ω : Option Bool × (Fin n → Option Bool) => (id ω.1, id ω.2))
      (fun ω ω' => by
        show (Fin.cons ω.1 ω.2 : Fin (n + 1) → Option Bool) = Fin.cons ω'.1 ω'.2 ↔
          (ω.1, ω.2) = (ω'.1, ω'.2)
        rw [Fin.cons_inj, Prod.mk.injEq])]
    rw [ent_prod (fun s => (sw_pos hp hp1 s).le) (hw_nonneg hp hp1), sum_hw, sum_sw, ih]
    have : ent (sw p) (id : Option Bool → Option Bool) = Real.binEntropy p + p * Real.log 2 := by
      unfold ent
      simp_rw [mass_id]
      simp only [Fintype.sum_option, Fintype.sum_bool, sw]
      rw [binEntropy_eq', Real.log_div hp.ne' two_ne_zero]
      ring
    rw [this]; push_cast; ring

/-- The history is determined by the input, its mask and the output. -/
theorem hist_determined {n : ℕ} (x : Fin n → Bool) {h h' : Fin n → Option Bool}
    (hm : mask h = mask h') (ho : out x h = out x h') : h = h' := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [← Fin.cons_self_tail h, ← Fin.cons_self_tail h'] at hm ho ⊢
    rw [← Fin.cons_self_tail x, out_cons, out_cons] at ho
    rw [mask_cons, mask_cons, Fin.cons_inj] at hm
    obtain ⟨h0, ht⟩ := (cons_toList_iff _ _ _ _ _).1 ⟨ho, hm.1⟩
    rw [h0, ih (Fin.tail x) hm.2 ht]

/-- Expected output length `n (1 + p)`. -/
theorem sum_hw_len (p : ℝ) (n : ℕ) :
    ∑ h : Fin n → Option Bool, hw p h * (∑ i, (ell (h i) : ℝ)) = n * (1 + p) := by
  induction n with
  | zero => simp [hw]
  | succ n ih =>
    rw [sum_cons]
    simp only [hw_cons, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have : ∀ s, ∑ h : Fin n → Option Bool, sw p s * hw p h * ((ell s : ℝ) + ∑ i, (ell (h i) : ℝ))
        = sw p s * ell s + sw p s * (n * (1 + p)) := by
      intro s
      have e1 : ∀ h : Fin n → Option Bool, sw p s * hw p h * ((ell s : ℝ) + ∑ i, (ell (h i) : ℝ)) =
          (sw p s * ell s) * hw p h + sw p s * (hw p h * ∑ i, (ell (h i) : ℝ)) := fun h => by ring
      simp_rw [e1, sum_add_distrib, ← mul_sum, sum_hw, ih, mul_one]
    simp_rw [this]
    simp [Fintype.sum_option, sw, ell]; push_cast; ring

section Joint
variable (hp : 0 < p) (hp1 : p < 1) (P : (Fin n → Bool) → ℝ) (hP : ∀ x, 0 ≤ P x)
  (hP1 : ∑ x, P x = 1)
include hp hp1 hP

theorem jw_nonneg : ∀ ω, 0 ≤ jw p P ω := fun ω => mul_nonneg (hP _) (hw_nonneg hp hp1 _)

include hP1

theorem ent_jw_X : ent (jw p P) (fun ω => ω.1) = ent P id := by
  have := ent_prod (μ₁ := P) (μ₂ := hw p (n := n)) hP (hw_nonneg hp hp1)
    (id : (Fin n → Bool) → (Fin n → Bool)) (fun _ : Fin n → Option Bool => ())
  rw [sum_hw, hP1, one_mul, one_mul, ent_const_of_sum (sum_hw p n), add_zero] at this
  rw [← this]
  exact ent_congr fun ω ω' => by simp

theorem ent_jw_XH : ent (jw p P) (fun ω => (ω.1, ω.2)) =
    ent P id + n * (Real.binEntropy p + p * Real.log 2) := by
  have := ent_prod (μ₁ := P) (μ₂ := hw p (n := n)) hP (hw_nonneg hp hp1)
    (id : (Fin n → Bool) → (Fin n → Bool)) (id : (Fin n → Option Bool) → (Fin n → Option Bool))
  rw [sum_hw, hP1, one_mul, one_mul, ent_hw hp hp1] at this
  rw [← this]; rfl

theorem EHP_eq_cent : EHP p P = cent (jw p P) (fun ω => mask ω.2) (fun ω => (ω.1, Yv ω)) := by
  unfold EHP jw
  rw [cent_disint hP (hw_nonneg hp hp1)]
  rfl

theorem ent_XY : ent (jw p P) (fun ω => (ω.1, Yv ω)) =
    ent P id + n * (Real.binEntropy p + p * Real.log 2) - EHP p P := by
  rw [EHP_eq_cent hp hp1 P hP hP1, ← ent_jw_XH hp hp1 P hP hP1]
  unfold cent
  have : ent (jw p P) (fun ω => (mask ω.2, (ω.1, Yv ω))) = ent (jw p P) (fun ω => (ω.1, ω.2)) := by
    refine ent_congr fun ω ω' => ?_
    simp only [Prod.mk.injEq, Yv]
    constructor
    · rintro ⟨hm, hx, ho⟩
      refine ⟨hx, hist_determined ω.1 hm ?_⟩
      rw [ho, hx]
    · rintro ⟨hx, hh⟩; rw [hx, hh]; exact ⟨rfl, rfl, rfl⟩
  rw [this]; ring

/-- The mass of the output length does not depend on the input law. -/
theorem mass_Sv (ω : (Fin n → Bool) × (Fin n → Option Bool)) :
    mass (jw p P) Sv ω =
      ∑ h : Fin n → Option Bool, if (out ω.1 h).length = Sv ω then hw p h else 0 := by
  unfold mass jw
  rw [Fintype.sum_prod_type]
  calc _ = ∑ x : Fin n → Bool, P x * ∑ h : Fin n → Option Bool,
        (if (out ω.1 h).length = Sv ω then hw p h else 0) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun h _ => ?_
        have e := length_out_eq x ω.1 h
        by_cases c : (out ω.1 h).length = Sv ω
        · have c' : Sv (x, h) = Sv ω := by simp only [Sv] at c ⊢; rw [e, c]
          simp [c, c']
        · have c' : ¬ Sv (x, h) = Sv ω := by simp only [Sv] at c ⊢; rw [e]; exact c
          simp [c, c']
    _ = _ := by rw [← sum_mul, hP1, one_mul]

theorem ES : ∑ ω, jw p P ω * (Sv ω : ℝ) = n * (1 + p) := by
  unfold jw Sv
  rw [Fintype.sum_prod_type]
  have : ∀ x : Fin n → Bool, ∑ h : Fin n → Option Bool, P x * hw p h * ((out x h).length : ℝ)
      = P x * (n * (1 + p)) := by
    intro x; rw [← sum_hw_len p n, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [length_out]; push_cast; ring
  simp only [] at this ⊢
  rw [sum_congr rfl fun x _ => this x, ← sum_mul, hP1, one_mul]

theorem ent_Y_eq : ent (jw p P) Yv =
    ent (jw p P) Sv + Real.log 2 * (n * (1 + p)) - DY p P := by
  rw [← ES hp hp1 P hP hP1]
  unfold ent DY
  rw [mul_sum, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun ω _ => ?_
  have hj := jw_nonneg hp hp1 P hP ω
  rcases hj.lt_or_eq with hpos | hz
  · have h1 : 0 < mass (jw p P) Yv ω := hpos.trans_le (self_le_mass (jw_nonneg hp hp1 P hP) _ ω)
    have h2 : 0 < mass (jw p P) Sv ω := hpos.trans_le (self_le_mass (jw_nonneg hp hp1 P hP) _ ω)
    rw [Real.log_div h1.ne' (by positivity), Real.log_mul h2.ne' (by positivity),
      Real.log_pow, Real.log_inv]
    ring
  · simp [← hz]

/-- Lemma 1: the information identity (nats). -/
theorem info_identity :
    MI p P * Real.log 2 =
      n * (Real.log 2 - Real.binEntropy p) + ent (jw p P) Sv + EHP p P - DY p P := by
  unfold MI
  rw [div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', ent_jw_X hp hp1 P hP hP1,
    ent_XY hp hp1 P hP hP1, ent_Y_eq hp hp1 P hP hP1]
  ring

/-- The fair-input weight. -/
def jQ (p : ℝ) (ω : (Fin n → Bool) × (Fin n → Option Bool)) : ℝ := (2 : ℝ)⁻¹ ^ n * hw p ω.2

theorem DY_eq_kl : DY p P = kl (jw p P) (jQ p) Yv := by
  unfold DY kl
  refine sum_congr rfl fun ω _ => ?_
  congr 2
  congr 1
  rw [mass_Sv hp hp1 P hP hP1]
  have := fair_output p ω.1 (Yv ω)
  unfold mass jQ
  rw [Fintype.sum_prod_type]
  simp only [Yv, Sv] at this ⊢
  convert this.symm
  all_goals congr 1

theorem DY_nonneg : 0 ≤ DY p P := by
  rw [DY_eq_kl hp hp1 P hP hP1]
  refine kl_nonneg (jw_nonneg hp hp1 P hP)
    (fun ω => mul_nonneg (by positivity) (hw_nonneg hp hp1 _))
    (fun ω _ => mul_pos (by positivity) (hw_pos hp hp1 _)) ?_ Yv
  unfold jw
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [← mul_sum, sum_hw, mul_one, hP1, sum_const, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]; norm_num

theorem DY_le_KLU : DY p P ≤ KLU P := by
  rw [DY_eq_kl hp hp1 P hP hP1]
  refine le_trans (kl_le_of_finer (jw_nonneg hp hp1 P hP)
    (fun ω => mul_nonneg (by positivity) (hw_nonneg hp hp1 _))
    (fun ω _ => mul_pos (by positivity) (hw_pos hp hp1 _)) (F := id) (G := Yv)
    (fun ω ω' h => by rw [show ω = ω' from h])) (le_of_eq ?_)
  unfold kl KLU
  simp_rw [mass_id]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [jw]
  have : ∀ h : Fin n → Option Bool, P x * hw p h * Real.log (P x * hw p h / ((2 : ℝ)⁻¹ ^ n * hw p h))
      = hw p h * (P x * Real.log (P x * 2 ^ n)) := by
    intro h
    have := hw_pos hp hp1 h
    rw [show P x * hw p h / ((2 : ℝ)⁻¹ ^ n * hw p h) = P x * 2 ^ n by
      rw [mul_div_mul_right _ _ this.ne', inv_pow, div_inv_eq_mul]]
    ring
  rw [sum_congr rfl fun h _ => this h, ← sum_mul, sum_hw, one_mul]

end Joint

theorem DY_unif (hp : 0 < p) (hp1 : p < 1) : DY p (unif n) = 0 := by
  rw [DY_eq_kl hp hp1 (unif n) (fun _ => by unfold unif; positivity) (sum_unif n)]
  unfold kl
  refine sum_eq_zero fun ω _ => ?_
  have : jw p (unif n) = jQ p := rfl
  rw [this]
  by_cases h : mass (jQ p) Yv ω = 0
  · simp [h]
  · rw [div_self h, Real.log_one, mul_zero]

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
