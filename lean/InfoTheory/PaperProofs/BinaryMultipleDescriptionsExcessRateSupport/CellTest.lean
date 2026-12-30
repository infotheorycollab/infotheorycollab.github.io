import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.FiniteKL

/-!
# Lemma 4(c): extremal cells satisfy the cell inequality

`phiF η R = I_R(A;B) - η H_R(A,B)` (nats).  A law `P` of `(A,B)` is `η`-*extremal* if no finite
decomposition `P = Σ_t μ_t R_t` lowers the average of `phiF η`; this is exactly the optimality of a
minimizer `U_j` of the functional (Jfun) against refinements `U'_j = (U_j, V)` inside one cell.

`cell_of_extremal`: if `P` is `η`-extremal then, for any coordinate maps `cA : α → Bool`,
`cB : β → Bool` (in the paper `a ↦ a_i`, `b ↦ b_i`), the law of `(cA A, cB B)` satisfies the cell
inequality `D(Q₁‖P₁) + D(Q₂‖P₂) ≤ (1+η) D(Q‖P)` (`CellIneq`), by the `ε`-test of the paper.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- `φ_η(R) = I_R(A;B) - η H_R(A,B)` in nats. -/
noncomputable def phiF (η : ℝ) (R : α × β → ℝ) : ℝ := MI R - η * Hn R

/-- `η`-extremality of a law of `(A,B)`: every finite decomposition has average `φ_η` at least
`φ_η(P)`. -/
def Extremal (η : ℝ) (P : α × β → ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (μ : ι → ℝ) (R : ι → α × β → ℝ), (∀ t, 0 ≤ μ t) → ∑ t, μ t = 1 →
    (∀ t, IsLaw (R t)) → (∀ x, P x = ∑ t, μ t * R t x) → phiF η P ≤ ∑ t, μ t * phiF η (R t)

omit [DecidableEq α] [DecidableEq β] in
lemma mA_lin {ι : Type} [Fintype ι] (μ : ι → ℝ) (R : ι → α × β → ℝ) (P : α × β → ℝ)
    (hP : ∀ x, P x = ∑ t, μ t * R t x) (a : α) : mA P a = ∑ t, μ t * mA (R t) a := by
  unfold mA; simp_rw [hP, Finset.mul_sum]; rw [Finset.sum_comm]

omit [DecidableEq α] [DecidableEq β] in
lemma mB_lin {ι : Type} [Fintype ι] (μ : ι → ℝ) (R : ι → α × β → ℝ) (P : α × β → ℝ)
    (hP : ∀ x, P x = ∑ t, μ t * R t x) (b : β) : mB P b = ∑ t, μ t * mB (R t) b := by
  unfold mB; simp_rw [hP, Finset.mul_sum]; rw [Finset.sum_comm]

omit [DecidableEq α] [DecidableEq β] in
/-- Extremality in divergence form: `Σ μ (D(R_A‖P_A) + D(R_B‖P_B)) ≤ (1+η) Σ μ D(R‖P)`. -/
lemma extremal_kl (η : ℝ) (P : α × β → ℝ) (hE : Extremal η P) {ι : Type} [Fintype ι]
    (μ : ι → ℝ) (R : ι → α × β → ℝ) (hμ : ∀ t, 0 ≤ μ t) (hμ1 : ∑ t, μ t = 1)
    (hR : ∀ t, IsLaw (R t)) (hP : ∀ x, P x = ∑ t, μ t * R t x) :
    ∑ t, μ t * (klN (mA (R t)) (mA P) + klN (mB (R t)) (mB P))
      ≤ (1 + η) * ∑ t, μ t * klN (R t) P := by
  have h := hE ι μ R hμ hμ1 hR hP
  have g0 := jensen_gap μ R P hμ (fun t x => (hR t).1 x) hP
  have gA := jensen_gap μ (fun t => mA (R t)) (mA P) hμ
    (fun t a => Finset.sum_nonneg fun b _ => (hR t).1 _) (mA_lin μ R P hP)
  have gB := jensen_gap μ (fun t => mB (R t)) (mB P) hμ
    (fun t b => Finset.sum_nonneg fun a _ => (hR t).1 _) (mB_lin μ R P hP)
  have hsum : ∑ t, μ t * phiF η (R t) = ∑ t, μ t * Hn (mA (R t)) + ∑ t, μ t * Hn (mB (R t))
      - ∑ t, μ t * Hn (R t) - η * ∑ t, μ t * Hn (R t) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold phiF MI; ring
  have hl : ∑ t, μ t * (klN (mA (R t)) (mA P) + klN (mB (R t)) (mB P))
      = ∑ t, μ t * klN (mA (R t)) (mA P) + ∑ t, μ t * klN (mB (R t)) (mB P) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [hsum] at h
  unfold phiF MI at h
  rw [hl, ← g0, ← gA, ← gB]
  linarith

omit [DecidableEq α] [DecidableEq β] in
lemma push_push {S T V : Type} [Fintype S] [Fintype T] [DecidableEq T] [DecidableEq V]
    (f : S → T) (g : T → V) (Q : S → ℝ) : push g (push f Q) = push (g ∘ f) Q := by
  funext v
  unfold push
  have h1 : (∑ t, if g t = v then ∑ s, (if f s = t then Q s else 0) else 0)
      = ∑ t, ∑ s, if g t = v ∧ f s = t then Q s else 0 :=
    Finset.sum_congr rfl fun t _ => by
      by_cases h : g t = v
      · simp [h]
      · simp [h]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (f s)]
  · simp
  · intro t _ ht; rw [if_neg]; rintro ⟨_, h⟩; exact ht h.symm
  · simp

omit [DecidableEq α] [DecidableEq β] in
lemma mA_eq_push [DecidableEq α] (R : α × β → ℝ) : mA R = push Prod.fst R := by
  funext a; unfold mA push; rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha; simp [ha]
  · simp

omit [DecidableEq α] [DecidableEq β] in
lemma mB_eq_push [DecidableEq β] (R : α × β → ℝ) : mB R = push Prod.snd R := by
  funext b; unfold mB push; rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb; simp [hb]
  · simp

lemma mg1_eq (R : Bool × Bool → ℝ) : mg1 R = mA R := rfl
lemma mg2_eq (R : Bool × Bool → ℝ) : mg2 R = mB R := rfl

/-- If `A ≤ ε B` for all `ε ∈ (0, ε₀]` with `ε₀ > 0`, then `A ≤ 0`. -/
lemma nonpos_of_forall_small' (A B ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → A ≤ ε * B) : A ≤ 0 := by
  by_contra hA
  rw [not_le] at hA
  rcases le_or_gt B 0 with hB | hB
  · have := h ε₀ hε₀ le_rfl; nlinarith
  · have hl0 : 0 < min ε₀ (A / (2 * B)) := lt_min hε₀ (by positivity)
    have hl2 : min ε₀ (A / (2 * B)) ≤ A / (2 * B) := min_le_right _ _
    have := h _ hl0 (min_le_left _ _)
    have : min ε₀ (A / (2 * B)) * B ≤ A / 2 := by
      calc min ε₀ (A / (2 * B)) * B ≤ A / (2 * B) * B := mul_le_mul_of_nonneg_right hl2 hB.le
        _ = A / 2 := by field_simp
    linarith

section Tilt

variable {S T : Type} [Fintype S] [Fintype T] [DecidableEq T]

/-- Density `Q/Pi` (zero off the support of `Pi`). -/
noncomputable def dens (Pi Q : T → ℝ) (y : T) : ℝ := if Pi y = 0 then 0 else Q y / Pi y

/-- The tilted law `R₁ = P · (Q/Pi)∘c` (law of `(A,B)` given `V = 1`). -/
noncomputable def tilt (c : S → T) (P : S → ℝ) (Q : T → ℝ) (x : S) : ℝ :=
  P x * dens (push c P) Q (c x)

variable (c : S → T) (P : S → ℝ) (Q : T → ℝ)

lemma dens_nonneg (hP : ∀ x, 0 ≤ P x) (hQ : ∀ y, 0 ≤ Q y) (y : T) : 0 ≤ dens (push c P) Q y := by
  unfold dens; split_ifs
  · exact le_rfl
  · exact div_nonneg (hQ y) (push_nonneg c P hP y)

lemma push_mul_dens (hac : ∀ y, push c P y = 0 → Q y = 0) (y : T) :
    push c P y * dens (push c P) Q y = Q y := by
  unfold dens; split_ifs with h
  · rw [h, hac y h]; ring
  · field_simp

lemma push_tilt (hac : ∀ y, push c P y = 0 → Q y = 0) : push c (tilt c P Q) = Q := by
  funext y
  rw [← push_mul_dens c P Q hac y]
  have e1 : push c (tilt c P Q) y = ∑ x, if c x = y then tilt c P Q x else 0 := rfl
  have e2 : push c P y = ∑ x, if c x = y then P x else 0 := rfl
  rw [e1, e2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with h
  · simp only [tilt, h]
  · ring

lemma tilt_isLaw (hP : IsLaw P) (hQ : IsLaw Q) (hac : ∀ y, push c P y = 0 → Q y = 0) :
    IsLaw (tilt c P Q) :=
  ⟨fun x => mul_nonneg (hP.1 x) (dens_nonneg c P Q hP.1 hQ.1 _),
    by rw [← sum_push c, push_tilt c P Q hac]; exact hQ.2⟩

lemma klN_tilt (hP : IsLaw P) (hac : ∀ y, push c P y = 0 → Q y = 0) :
    klN (tilt c P Q) P = klN Q (push c P) := by
  have e1 : klN (tilt c P Q) P
      = ∑ x, P x * (dens (push c P) Q (c x) * Real.log (dens (push c P) Q (c x))) := by
    unfold klN tilt
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases eq_or_lt_of_le (hP.1 x) with h | h
    · rw [← h]; ring
    · rw [mul_div_cancel_left₀ _ h.ne']; ring
  rw [e1, sum_mul_comp c P (fun y => dens (push c P) Q y * Real.log (dens (push c P) Q y))]
  unfold klN
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold dens
  split_ifs with h
  · rw [h, hac y h]; simp
  · rw [← mul_assoc, mul_div_cancel₀ _ h]

/-- Second-order bound for a small multiplicative perturbation of a law. -/
lemma klN_perturb_le (hP : IsLaw P) (v : S → ℝ) (lam M : ℝ) (hlam : 0 < lam) (hM : 0 ≤ M)
    (hv : ∀ x, |v x| ≤ M) (hlM : lam * M ≤ 1 / 2) (hPv : ∑ x, P x * v x = 0) :
    klN (fun x => P x * (1 + lam * v x)) P ≤ lam ^ 2 * M ^ 2 := by
  have hsmall : ∀ x, |lam * v x| ≤ 1 / 2 := fun x => by
    rw [abs_mul, abs_of_pos hlam]
    calc lam * |v x| ≤ lam * M := mul_le_mul_of_nonneg_left (hv x) hlam.le
      _ ≤ 1 / 2 := hlM
  have hpos : ∀ x, 0 < 1 + lam * v x := fun x => by
    have := abs_le.mp (hsmall x); linarith
  have e := klN_perturb P v lam hpos
  rw [hPv, mul_zero, add_zero] at e
  have hu := sum_phi_upper P v lam M hP.1 hlam.le hv hsmall
  rw [hP.2, mul_one] at hu
  have hv2 : ∑ x, P x * v x ^ 2 ≤ M ^ 2 := by
    calc ∑ x, P x * v x ^ 2 ≤ ∑ x, P x * M ^ 2 :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv x) 2) (hP.1 x)
      _ = M ^ 2 := by rw [← Finset.sum_mul, hP.2, one_mul]
  have h3 : lam ^ 3 * M ^ 3 ≤ lam ^ 2 * M ^ 2 / 2 := by
    have : lam ^ 3 * M ^ 3 = (lam * M) * (lam ^ 2 * M ^ 2) := by ring
    rw [this]
    have : 0 ≤ lam ^ 2 * M ^ 2 := by positivity
    nlinarith
  rw [e]
  calc ∑ x, P x * phi (lam * v x) ≤ lam ^ 2 / 2 * ∑ x, P x * v x ^ 2 + lam ^ 3 * M ^ 3 := hu
    _ ≤ lam ^ 2 / 2 * M ^ 2 + lam ^ 2 * M ^ 2 / 2 := by
        gcongr
    _ = lam ^ 2 * M ^ 2 := by ring

end Tilt

omit [DecidableEq α] [DecidableEq β] in
lemma mA_ac (P R : α × β → ℝ) (hP : ∀ x, 0 ≤ P x) (hR : ∀ x, P x = 0 → R x = 0) (a : α)
    (ha : mA P a = 0) : mA R a = 0 := by
  unfold mA at ha ⊢
  have hz : ∀ b, P (a, b) = 0 := fun b =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hP _)).mp ha b (Finset.mem_univ b)
  simp [hR _ (hz _)]

omit [DecidableEq α] [DecidableEq β] in
lemma mB_ac (P R : α × β → ℝ) (hP : ∀ x, 0 ≤ P x) (hR : ∀ x, P x = 0 → R x = 0) (b : β)
    (hb : mB P b = 0) : mB R b = 0 := by
  unfold mB at hb ⊢
  have hz : ∀ a, P (a, b) = 0 := fun a =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hP _)).mp hb a (Finset.mem_univ a)
  simp [hR _ (hz _)]

omit [DecidableEq α] [DecidableEq β] in
lemma mA_isLaw (R : α × β → ℝ) (hR : IsLaw R) : IsLaw (mA R) :=
  ⟨fun a => Finset.sum_nonneg fun b _ => hR.1 _, by rw [sum_mA, hR.2]⟩

omit [DecidableEq α] [DecidableEq β] in
lemma mB_isLaw (R : α × β → ℝ) (hR : IsLaw R) : IsLaw (mB R) :=
  ⟨fun b => Finset.sum_nonneg fun a _ => hR.1 _, by rw [sum_mB, hR.2]⟩

/-- **Lemma 4(c) (cell inequality).** An `η`-extremal law of `(A,B)` induces, for any coordinate
maps, a law of `(A_i,B_i)` satisfying the cell inequality. -/
theorem cell_of_extremal (η : ℝ) (hη : 0 ≤ η) (P : α × β → ℝ) (hP : IsLaw P)
    (hE : Extremal η P) (cA : α → Bool) (cB : β → Bool) :
    CellIneq η (push (fun x => (cA x.1, cB x.2)) P) := by
  intro Q hQ0 hQ1 hQac
  have hQ : IsLaw Q := ⟨hQ0, hQ1⟩
  let c : α × β → Bool × Bool := fun x => (cA x.1, cB x.2)
  have hac : ∀ y, push c P y = 0 → Q y = 0 := hQac
  have hR1 : IsLaw (tilt c P Q) := tilt_isLaw c P Q hP hQ hac
  have hR1ac : ∀ x, P x = 0 → tilt c P Q x = 0 := fun x h => by simp [tilt, h]
  have hk1 : klN (tilt c P Q) P = klN Q (push c P) := klN_tilt c P Q hP hac
  have hpt : push c (tilt c P Q) = Q := push_tilt c P Q hac
  -- marginal divergences dominate the coordinate ones
  have hmarg1 : klN (mg1 Q) (mg1 (push c P)) ≤ klN (mA (tilt c P Q)) (mA P) := by
    have h1 : mg1 Q = push cA (mA (tilt c P Q)) := by
      rw [mg1_eq, mA_eq_push, mA_eq_push, push_push]
      conv_lhs => rw [← hpt]
      rw [push_push]; rfl
    have h2 : mg1 (push c P) = push cA (mA P) := by
      rw [mg1_eq, mA_eq_push, mA_eq_push, push_push, push_push]; rfl
    rw [h1, h2]
    exact klN_push_le cA _ _ (mA_isLaw _ hR1) (mA_isLaw _ hP)
      (mA_ac P _ hP.1 hR1ac)
  have hmarg2 : klN (mg2 Q) (mg2 (push c P)) ≤ klN (mB (tilt c P Q)) (mB P) := by
    have h1 : mg2 Q = push cB (mB (tilt c P Q)) := by
      rw [mg2_eq, mB_eq_push, mB_eq_push, push_push]
      conv_lhs => rw [← hpt]
      rw [push_push]; rfl
    have h2 : mg2 (push c P) = push cB (mB P) := by
      rw [mg2_eq, mB_eq_push, mB_eq_push, push_push, push_push]; rfl
    rw [h1, h2]
    exact klN_push_le cB _ _ (mB_isLaw _ hR1) (mB_isLaw _ hP)
      (mB_ac P _ hP.1 hR1ac)
  -- the ε-test
  set G := ∑ y, dens (push c P) Q y with hG
  have hg0 : ∀ y, 0 ≤ dens (push c P) Q y := dens_nonneg c P Q hP.1 hQ0
  have hgG : ∀ y, dens (push c P) Q y ≤ G := fun y =>
    Finset.single_le_sum (f := dens (push c P) Q) (fun y _ => hg0 y) (Finset.mem_univ y)
  have hG0 : 0 ≤ G := le_trans (hg0 (true, true)) (hgG _)
  set M := 1 + G with hM
  have hM1 : 1 ≤ M := by linarith
  have hε₀pos : 0 < 1 / (4 * M) := by positivity
  rw [← sub_nonpos]
  apply nonpos_of_forall_small' _ (8 * (1 + η) * M ^ 2) (1 / (4 * M)) hε₀pos
  intro ε hε hεle
  have hεM : ε * M ≤ 1 / 4 := by
    calc ε * M ≤ 1 / (4 * M) * M := mul_le_mul_of_nonneg_right hεle (by linarith)
      _ = 1 / 4 := by field_simp
  have hε1 : ε ≤ 1 / 4 := by nlinarith
  have hne : (1 - ε) ≠ 0 := by linarith
  set lam := ε / (1 - ε) with hlam
  have hlam0 : 0 < lam := div_pos hε (by linarith)
  have hlam2 : lam ≤ 2 * ε := by
    rw [hlam, div_le_iff₀ (by linarith)]; nlinarith
  have hlamε : (1 - ε) * lam = ε := by rw [hlam]; field_simp
  let v : α × β → ℝ := fun x => 1 - dens (push c P) Q (c x)
  have hv : ∀ x, |v x| ≤ M := fun x => by
    simp only [v]; rw [abs_le]; constructor <;> linarith [hg0 (c x), hgG (c x)]
  have hPv : ∑ x, P x * v x = 0 := by
    simp only [v, mul_sub, mul_one, Finset.sum_sub_distrib, hP.2]
    have : ∑ x, P x * dens (push c P) Q (c x) = 1 := hR1.2
    linarith
  have hlM : lam * M ≤ 1 / 2 := by nlinarith
  let R0 : α × β → ℝ := fun x => P x * (1 + lam * v x)
  have hpos : ∀ x, 0 < 1 + lam * v x := fun x => by
    have h1 : |lam * v x| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hlam0]
      calc lam * |v x| ≤ lam * M := mul_le_mul_of_nonneg_left (hv x) hlam0.le
        _ ≤ 1 / 2 := hlM
    have := abs_le.mp h1; linarith
  have hR0 : IsLaw R0 := by
    refine ⟨fun x => mul_nonneg (hP.1 x) (hpos x).le, ?_⟩
    simp only [R0, mul_add, mul_one, Finset.sum_add_distrib, hP.2]
    have : ∑ x, P x * (lam * v x) = lam * ∑ x, P x * v x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [this, hPv]; ring
  have hR0ac : ∀ x, P x = 0 → R0 x = 0 := fun x h => by simp [R0, h]
  have hk0 : klN R0 P ≤ lam ^ 2 * M ^ 2 :=
    klN_perturb_le P hP v lam M hlam0 (by linarith) hv hlM hPv
  have hdec : ∀ x, P x = ε * tilt c P Q x + (1 - ε) * R0 x := fun x => by
    simp only [tilt, R0, v]
    linear_combination (-(P x) * (1 - dens (push c P) Q (c x))) * hlamε
  -- decomposition over `Bool`: true ↦ (ε, R1), false ↦ (1-ε, R0)
  have hext := extremal_kl η P hE (fun b : Bool => if b then ε else 1 - ε)
    (fun b : Bool => if b then tilt c P Q else R0)
    (fun b => by cases b <;> simp <;> linarith)
    (by simp)
    (fun b => by cases b <;> simp [hR1, hR0])
    (fun x => by simp [hdec x])
  simp only [Fintype.sum_bool, if_pos, if_true, Bool.false_eq_true, if_false] at hext
  have hA0 : 0 ≤ klN (mA R0) (mA P) :=
    klN_nonneg _ _ (mA_isLaw _ hR0) (mA_isLaw _ hP).1 (mA_isLaw _ hP).2.le
      (mA_ac P _ hP.1 hR0ac)
  have hB0 : 0 ≤ klN (mB R0) (mB P) :=
    klN_nonneg _ _ (mB_isLaw _ hR0) (mB_isLaw _ hP).1 (mB_isLaw _ hP).2.le
      (mB_ac P _ hP.1 hR0ac)
  have hk0nn : 0 ≤ klN R0 P := klN_nonneg _ _ hR0 hP.1 hP.2.le hR0ac
  rw [hk1] at hext
  have h4 : lam ^ 2 * M ^ 2 ≤ 4 * ε ^ 2 * M ^ 2 := by
    have : lam ^ 2 ≤ 4 * ε ^ 2 := by nlinarith
    nlinarith [sq_nonneg M]
  have hstep : ε * (klN (mg1 Q) (mg1 (push c P)) + klN (mg2 Q) (mg2 (push c P)))
      ≤ (1 + η) * (ε * klN Q (push c P) + (1 - ε) * klN R0 P) := by
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hmarg1 hmarg2) hε.le
    have h2 : 0 ≤ (1 - ε) * (klN (mA R0) (mA P) + klN (mB R0) (mB P)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hstep2 : (1 + η) * ((1 - ε) * klN R0 P) ≤ (1 + η) * (4 * ε ^ 2 * M ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith
  have key : ε * (klN (mg1 Q) (mg1 (push c P)) + klN (mg2 Q) (mg2 (push c P))
      - (1 + η) * klN Q (push c P)) ≤ ε * (ε * (8 * (1 + η) * M ^ 2)) := by nlinarith
  exact le_of_mul_le_mul_left key hε

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
