import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Lemma5
import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Thm1a

/-! # Theorem 2, part 1: the block-mixture input and its conditional mask entropy. -/

noncomputable section
open scoped Classical
open Finset Real

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ}

/-- Length of `B` blocks of length `N`. -/
def Lb (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | B + 1 => Lb N B + N

theorem Lb_eq (N B : ℕ) : Lb N B = N * B := by
  induction B with
  | zero => rfl
  | succ B ih => rw [Lb, ih, Nat.mul_succ]

/-- The block law `(1-θ) U_N + θ δ_{0^N}`. -/
def Pblk (N : ℕ) (θ : ℝ) (b : Fin N → Bool) : ℝ :=
  (1 - θ) * (2 : ℝ)⁻¹ ^ N + θ * (if b = (fun _ => false) then 1 else 0)

/-- `B` independent blocks with law `Pblk`. -/
def QB (N : ℕ) (θ : ℝ) : (B : ℕ) → (Fin (Lb N B) → Bool) → ℝ
  | 0 => fun _ => 1
  | B + 1 => fun z => QB N θ B (fun i => z (Fin.castAdd N i)) *
      Pblk N θ (fun j => z (Fin.natAdd (Lb N B) j))

theorem QB_succ (N : ℕ) (θ : ℝ) (B : ℕ) (X : Fin (Lb N B) → Bool) (b : Fin N → Bool) :
    QB N θ (B + 1) (Fin.append X b) = QB N θ B X * Pblk N θ b := by
  show QB N θ B (fun i => Fin.append X b (Fin.castAdd N i)) *
    Pblk N θ (fun j => Fin.append X b (Fin.natAdd (Lb N B) j)) = _
  simp only [Fin.append_left, Fin.append_right]

theorem sum_Lb_succ (N B : ℕ) (F : (Fin (Lb N (B + 1)) → Bool) → ℝ) :
    ∑ z, F z = ∑ X : Fin (Lb N B) → Bool, ∑ b : Fin N → Bool, F (Fin.append X b) :=
  sum_append (u := Lb N B) (v := N) F

theorem sum_inv_pow (n : ℕ) : ∑ _x : Fin n → Bool, (2 : ℝ)⁻¹ ^ n = 1 := by
  simpa [unif] using sum_unif n

theorem Pblk_pos (N : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (b : Fin N → Bool) :
    0 < Pblk N θ b := by
  unfold Pblk
  have : 0 < (1 - θ) * (2 : ℝ)⁻¹ ^ N := mul_pos (by linarith) (by positivity)
  have : 0 ≤ θ * (if b = (fun _ => false) then (1 : ℝ) else 0) :=
    mul_nonneg h0 (by split_ifs <;> norm_num)
  linarith

theorem sum_ind_zero (N : ℕ) :
    ∑ b : Fin N → Bool, (if b = (fun _ => false) then (1 : ℝ) else 0) = 1 := by
  rw [sum_ite_eq']; simp

theorem sum_Pblk (N : ℕ) (θ : ℝ) : ∑ b : Fin N → Bool, Pblk N θ b = 1 := by
  have h2 : ∑ _b : Fin N → Bool, (1 - θ) * (2 : ℝ)⁻¹ ^ N = 1 - θ := by
    rw [← mul_sum, sum_inv_pow, mul_one]
  unfold Pblk
  rw [sum_add_distrib, h2, ← mul_sum, sum_ind_zero]; ring

theorem QB_pos (N : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∀ (B : ℕ) (X : Fin (Lb N B) → Bool), 0 < QB N θ B X
  | 0, _ => one_pos
  | B + 1, z => mul_pos (QB_pos N h0 h1 B _) (Pblk_pos N h0 h1 _)

theorem sum_QB (N : ℕ) (θ : ℝ) : ∀ B : ℕ, ∑ X : Fin (Lb N B) → Bool, QB N θ B X = 1
  | 0 => by
    show ∑ _X : Fin 0 → Bool, (1 : ℝ) = 1
    simp
  | B + 1 => by
    rw [sum_Lb_succ]
    simp only [QB_succ, ← mul_sum, sum_Pblk, mul_one]
    exact sum_QB N θ B

theorem HH_cast {m n : ℕ} (h : m = n) (x : Fin n → Bool) : HH p (x ∘ Fin.cast h) = HH p x := by
  subst h; rfl

theorem HH_append_nil {m : ℕ} (x : Fin m → Bool) (U : Fin 0 → Bool) :
    HH p (Fin.append x U) = HH p x := by
  rw [Fin.append_right_nil x U rfl, HH_cast]

theorem HH_nil_append {m k : ℕ} (hm : m = 0) (X : Fin m → Bool) (x : Fin k → Bool) :
    HH p (Fin.append X x) = HH p x := by
  rw [Fin.append_left_nil X x hm, HH_cast]

theorem EH_eq_sum_inv (n : ℕ) :
    ∑ U : Fin n → Bool, (2 : ℝ)⁻¹ ^ n * HH p U = EH p n := by
  unfold EH; rw [← mul_sum, inv_pow, div_eq_inv_mul]

/-- **Theorem 2, mask-entropy step** (nats). For the block-mixture input,
`E H(X ++ U_r) ≥ (n + r) a + θ B (N δ - 2K) - K`. -/
theorem EHB_bound (hp : 0 < p) (hp1 : p < 1) (N : ℕ) (δ : ℝ)
    (hconst : EH p N + N * δ ≤ HH p (fun _ : Fin N => false)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∀ (B r : ℕ), ((Lb N B + r : ℕ) : ℝ) * aLim p + θ * B * (N * δ - 2 * Kn p) - Kn p ≤
      ∑ X : Fin (Lb N B) → Bool, ∑ U : Fin r → Bool,
        QB N θ B X * (2 : ℝ)⁻¹ ^ r * HH p (Fin.append X U) := by
  intro B
  induction B with
  | zero =>
    intro r
    have hsum : (∑ X : Fin (Lb N 0) → Bool, ∑ U : Fin r → Bool,
        QB N θ 0 X * (2 : ℝ)⁻¹ ^ r * HH p (Fin.append X U)) = EH p r := by
      show ∑ X : Fin 0 → Bool, ∑ U : Fin r → Bool,
        (1 : ℝ) * (2 : ℝ)⁻¹ ^ r * HH p (Fin.append X U) = EH p r
      rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun X hX => absurd (funext fun i => i.elim0) hX)]
      have e : ∀ U : Fin r → Bool, (1 : ℝ) * (2 : ℝ)⁻¹ ^ r *
          HH p (Fin.append (Fin.elim0 : Fin 0 → Bool) U) = (2 : ℝ)⁻¹ ^ r * HH p U :=
        fun U => by rw [HH_nil_append rfl, one_mul]
      rw [sum_congr rfl fun U _ => e U]; exact EH_eq_sum_inv r
    rw [hsum]
    have := EH_ge hp hp1 r
    have e : ((Lb N 0 + r : ℕ) : ℝ) = r := by simp [Lb]
    rw [e]; push_cast; linarith
  | succ B ih =>
    intro r
    have hK : 0 ≤ Kn p := Kn_nonneg hp hp1
    have hQ : ∀ X : Fin (Lb N B) → Bool, 0 ≤ QB N θ B X := fun X => (QB_pos N h0 h1 B X).le
    set A := ∑ X : Fin (Lb N B) → Bool, ∑ V : Fin (N + r) → Bool,
      QB N θ B X * (2 : ℝ)⁻¹ ^ (N + r) * HH p (Fin.append X V) with hA
    set C := ∑ X : Fin (Lb N B) → Bool, ∑ U : Fin r → Bool,
      QB N θ B X * (2 : ℝ)⁻¹ ^ r * HH p (Fin.append (Fin.append X (fun _ : Fin N => false)) U)
      with hC
    have hdec : (∑ z : Fin (Lb N (B + 1)) → Bool, ∑ U : Fin r → Bool,
        QB N θ (B + 1) z * (2 : ℝ)⁻¹ ^ r * HH p (Fin.append z U)) = (1 - θ) * A + θ * C := by
      rw [sum_Lb_succ]
      have split : ∀ (X : Fin (Lb N B) → Bool) (b : Fin N → Bool) (U : Fin r → Bool),
          QB N θ (B + 1) (Fin.append X b) * (2 : ℝ)⁻¹ ^ r *
            HH p (Fin.append (Fin.append X b) U) =
          (1 - θ) * (QB N θ B X * (2 : ℝ)⁻¹ ^ (N + r) * HH p (Fin.append (Fin.append X b) U)) +
          θ * ((if b = (fun _ => false) then (1 : ℝ) else 0) *
            (QB N θ B X * (2 : ℝ)⁻¹ ^ r * HH p (Fin.append (Fin.append X b) U))) := by
        intro X b U
        rw [QB_succ]; unfold Pblk; rw [pow_add]; ring
      refine Eq.trans (sum_congr rfl fun X _ => sum_congr rfl fun b _ =>
        sum_congr rfl fun U _ => split X b U) ?_
      simp only [sum_add_distrib, ← mul_sum]
      congr 2
      · rw [hA]
        refine sum_congr rfl fun X _ => ?_
        rw [sum_append (u := N) (v := r)
          (fun V => QB N θ B X * (2 : ℝ)⁻¹ ^ (N + r) * HH p (Fin.append X V))]
        simp only [mul_sum]
        refine sum_congr rfl fun b _ => sum_congr rfl fun U _ => ?_
        rw [Fin.append_assoc, HH_cast]
      · rw [hC]
        refine sum_congr rfl fun X _ => ?_
        refine (Fintype.sum_eq_single (fun _ : Fin N => false) ?_).trans ?_
        · intro b hb; simp [hb]
        · simp [mul_sum]
    have hAb : ((Lb N B + (N + r) : ℕ) : ℝ) * aLim p + θ * B * (N * δ - 2 * Kn p) - Kn p ≤ A :=
      ih (N + r)
    have h00 := ih 0
    have hQ0 : ∑ X : Fin (Lb N B) → Bool, ∑ U : Fin 0 → Bool,
        QB N θ B X * (2 : ℝ)⁻¹ ^ 0 * HH p (Fin.append X U) =
        ∑ X : Fin (Lb N B) → Bool, QB N θ B X * HH p X := by
      refine sum_congr rfl fun X _ => ?_
      rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
        (fun U hU => absurd (funext fun i => i.elim0) hU), HH_append_nil]; ring
    rw [hQ0] at h00
    have hU1 : ∑ _U : Fin r → Bool, (2 : ℝ)⁻¹ ^ r = 1 := sum_inv_pow r
    have hCb : ∑ X : Fin (Lb N B) → Bool, QB N θ B X * HH p X +
        HH p (fun _ : Fin N => false) + EH p r ≤ C := by
      have step : ∀ (X : Fin (Lb N B) → Bool) (U : Fin r → Bool),
          QB N θ B X * (2 : ℝ)⁻¹ ^ r * (HH p X + HH p (fun _ : Fin N => false) + HH p U) ≤
          QB N θ B X * (2 : ℝ)⁻¹ ^ r *
            HH p (Fin.append (Fin.append X (fun _ : Fin N => false)) U) := by
        intro X U
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hQ X) (by positivity))
        have a1 := HH_append hp hp1 (Fin.append X (fun _ : Fin N => false)) U
        have a2 := HH_append hp hp1 X (fun _ : Fin N => false)
        linarith
      have hexp : ∀ X : Fin (Lb N B) → Bool, ∑ U : Fin r → Bool,
          QB N θ B X * (2 : ℝ)⁻¹ ^ r * (HH p X + HH p (fun _ : Fin N => false) + HH p U) =
          QB N θ B X * (HH p X + HH p (fun _ : Fin N => false)) + QB N θ B X * EH p r := by
        intro X
        have e : ∀ U : Fin r → Bool,
            QB N θ B X * (2 : ℝ)⁻¹ ^ r * (HH p X + HH p (fun _ : Fin N => false) + HH p U) =
            QB N θ B X * (HH p X + HH p (fun _ : Fin N => false)) * (2 : ℝ)⁻¹ ^ r +
              QB N θ B X * ((2 : ℝ)⁻¹ ^ r * HH p U) := fun U => by ring
        simp only [e, sum_add_distrib, ← mul_sum, hU1, mul_one]
        rw [← EH_eq_sum_inv r, ← mul_sum]
      calc ∑ X : Fin (Lb N B) → Bool, QB N θ B X * HH p X +
            HH p (fun _ : Fin N => false) + EH p r
          = ∑ X : Fin (Lb N B) → Bool, ∑ U : Fin r → Bool, QB N θ B X * (2 : ℝ)⁻¹ ^ r *
              (HH p X + HH p (fun _ : Fin N => false) + HH p U) := by
            symm
            rw [sum_congr rfl fun X _ => hexp X, sum_add_distrib, ← sum_mul, sum_QB, one_mul]
            simp only [mul_add, sum_add_distrib, ← sum_mul, sum_QB, one_mul]
        _ ≤ C := sum_le_sum fun X _ => sum_le_sum fun U _ => step X U
    have hH0 : (N : ℝ) * aLim p - Kn p + N * δ ≤ HH p (fun _ : Fin N => false) := by
      have := EH_ge hp hp1 N; linarith
    have hEr := EH_ge hp hp1 r
    rw [hdec]
    have hcast : ((Lb N (B + 1) + r : ℕ) : ℝ) = (Lb N B : ℝ) + N + r := by
      show ((Lb N B + N + r : ℕ) : ℝ) = _; push_cast; ring
    have hcast2 : ((Lb N B + (N + r) : ℕ) : ℝ) = (Lb N B : ℝ) + N + r := by push_cast; ring
    have hcast0 : ((Lb N B + 0 : ℕ) : ℝ) = (Lb N B : ℝ) := by simp
    rw [hcast]; rw [hcast2] at hAb; rw [hcast0] at h00
    have m1 := mul_le_mul_of_nonneg_left hAb (by linarith : (0 : ℝ) ≤ 1 - θ)
    have m2 := mul_le_mul_of_nonneg_left (show (Lb N B : ℝ) * aLim p + θ * B * (N * δ - 2 * Kn p)
      - Kn p + (N * aLim p - Kn p + N * δ) + (r * aLim p - Kn p) ≤ C by linarith) h0
    push_cast
    linarith

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
