import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Uniform
import InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilarSupport.Exog

/-!
# Finite-memory predictions lose `2^{-Θ(M)}` on `W_exog`
-/

open scoped BigOperators
open Finset

namespace InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar

section Letters

variable {J Mk S : Type} [Fintype J] [Nonempty J] [Fintype Mk] [Fintype S] [DecidableEq S]
variable (R : RData J Mk S) (π : Policy XA (YA J Mk)) (s₀ : S)

theorem next_letters (h : List (XA × YA J Mk)) (Φ : List (YA J Mk) → ℝ) (hΦ : ∀ ys, 0 ≤ Φ ys) :
    1 / (2 * (Fintype.card J : ℝ)) * ∑ j, Φ (.inl j :: h.map Prod.snd) ≤
      R.next π s₀ h (fun l => Φ (l.map Prod.snd)) := by
  unfold RData.next
  have hb := R.bel_prob s₀ (h.map Prod.snd)
  have key : ∀ x : XA, 1 / (2 * (Fintype.card J : ℝ)) * ∑ j, Φ (.inl j :: h.map Prod.snd) ≤
      ∑ y, R.q0 (R.bel s₀ (h.map Prod.snd)) y * R.G x y * Φ (y :: h.map Prod.snd) := by
    intro x
    rw [Fintype.sum_sum_type, Finset.mul_sum]
    refine le_add_of_le_of_nonneg (le_of_eq ?_) (Finset.sum_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (R.q0_nonneg hb.1 _) (R.G_pos _ _).le) (hΦ _))
    simp [RData.q0, RData.G]
  calc _ = ∑ x, π.p h x * (1 / (2 * (Fintype.card J : ℝ)) * ∑ j, Φ (.inl j :: h.map Prod.snd)) := by
        rw [← Finset.sum_mul, π.sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (key x) (π.nonneg _ _)

/-- Appending `ℓ` letters costs a factor `(2m)^{-ℓ}`. -/
theorem Ex_letters (τ ℓ : ℕ) (Φ : List (YA J Mk) → ℝ) (hΦ : ∀ ys, 0 ≤ Φ ys) :
    (1 / (2 * (Fintype.card J : ℝ))) ^ ℓ *
      R.Ex π s₀ τ (fun l => hsum ℓ fun w => Φ (w.map .inl ++ l.map Prod.snd)) ≤
      R.Ex π s₀ (τ + ℓ) (fun l => Φ (l.map Prod.snd)) := by
  have hJ := cardJ_pos (J := J)
  induction ℓ generalizing Φ with
  | zero => simp
  | succ ℓ ih =>
    have h1 := ih (fun ys => 1 / (2 * (Fintype.card J : ℝ)) * ∑ j, Φ (.inl j :: ys)) fun ys =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => hΦ _)
    rw [← add_assoc, R.Ex_succ]
    refine le_trans (le_of_eq ?_) (h1.trans (R.Ex_mono π s₀ fun h _ => next_letters R π s₀ h Φ hΦ))
    rw [pow_succ, mul_assoc, ← R.Ex_const_mul]
    congr 1
    refine R.Ex_congr π s₀ fun l _ => ?_
    rw [hsum_succ, ← hsum_const_mul]
    rfl

/-- Indicator that the last use was a test. -/
def isT : List (YA J Mk) → ℝ
  | [] => 0
  | .inl _ :: _ => 0
  | .inr _ :: _ => 1

theorem Ex_isT (t : ℕ) : R.Ex π s₀ (t + 1) (fun l => isT (l.map Prod.snd)) = 1 / 2 := by
  rw [R.Ex_succ]
  refine (R.Ex_congr π s₀ (F' := fun _ => 1 / 2) fun h _ => ?_).trans (R.Ex_const π s₀ t _)
  rw [R.next_blind π s₀ h isT (fun _ _ _ => rfl)]
  simp [isT, R.mk_sum (R.bel_prob s₀ _).2]

end Letters

/-- Number of letters since the last test. -/
theorem wd_append (w : List Bool) (z : Bool × ZMod 4) (ys : List (YA Bool Bool)) :
    RData.wd (w.map .inl ++ .inr z :: ys) = some w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [RData.wd, ih]

theorem node_append {Q : Type} (G : QGraph (YA Bool Bool) Q) (w : List Bool) (ys : List (YA Bool Bool)) :
    G.node (w.map .inl ++ ys) = w.foldr (fun b q => G.g q (.inl b)) (G.node ys) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [QGraph.node, ih]

theorem exists_hist (w : List Bool) : ∃ u : Fin w.length → Bool, hist u = w := by
  refine ⟨fun i => w.reverse.get (i.cast (by simp)), ?_⟩
  unfold hist
  rw [List.reverse_eq_iff]
  apply List.ext_get <;> simp

/-- One word contributes at most the sum over all words of its length. -/
theorem le_hsum (w : List Bool) (F : List Bool → ℝ) (h0 : ∀ u, 0 ≤ F u) : F w ≤ hsum w.length F := by
  obtain ⟨u, hu⟩ := exists_hist w
  calc F w = F (hist u) := by rw [hu]
    _ ≤ _ := Finset.single_le_sum (f := fun u : Fin w.length → Bool => F (hist u))
      (fun u _ => h0 _) (mem_univ u)

/-- Loss of a randomized prediction (`c` is the probability of predicting one) after a word. -/
noncomputable def loss (c : ℝ) (w : List Bool) : ℝ :=
  |Aw w - Bw w| / 24 - (2 * c - 1) * ((Aw w - Bw w) / 24)

theorem loss_nonneg {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (w : List Bool) : 0 ≤ loss c w := by
  unfold loss
  rcases abs_cases (Aw w - Bw w) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith

/-- The word `+^{2r}` followed by `-^{2a+1}` (most recent first). -/
def pwd (a r : ℕ) : List Bool := List.replicate (2 * a + 1) false ++ List.replicate (2 * r) true

theorem pwd_vals (a r : ℕ) : (pwd a r).length = 2 * a + 1 + 2 * r ∧
    Aw (pwd a r) = (1 / 2) ^ (4 * r + 3 * (2 * a + 1)) ∧
    Bw (pwd a r) = (1 / 2) ^ (6 * r + 2 * (2 * a + 1)) := by
  have e4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  have e8 : (1 / 8 : ℝ) = (1 / 2) ^ 3 := by norm_num
  refine ⟨by simp [pwd], ?_, ?_⟩
  · rw [Aw_eq, e4, e8, ← pow_mul, ← pow_mul, ← pow_add]
    simp [pwd, List.count_append, List.count_replicate]; ring
  · rw [Bw_eq, e4, e8, ← pow_mul, ← pow_mul, ← pow_add]
    simp [pwd, List.count_append, List.count_replicate]; ring

/-- Weighted loss at the two confusable words. -/
theorem pair_loss {a b M : ℕ} (hab : a < b) (hb : b ≤ M) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    4 / 3 * (1 / 2 : ℝ) ^ (18 * M) ≤ (1 / 4) ^ (pwd a a).length * loss c (pwd a a) +
      (1 / 4) ^ (pwd a b).length * loss c (pwd a b) := by
  obtain ⟨l1, A1, B1⟩ := pwd_vals a a
  obtain ⟨l2, A2, B2⟩ := pwd_vals a b
  obtain ⟨k, rfl⟩ : ∃ k, b = a + 1 + k := ⟨b - (a + 1), by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = a + 1 + k + m := ⟨M - (a + 1 + k), by omega⟩
  have e4 : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
  -- first word: the difference is negative
  have d1 : Bw (pwd a a) - Aw (pwd a a) = (1 / 2) ^ (10 * a + 3) := by
    rw [A1, B1, show 4 * a + 3 * (2 * a + 1) = 10 * a + 3 by ring,
      show 6 * a + 2 * (2 * a + 1) = 10 * a + 2 by ring, pow_succ (1 / 2 : ℝ) (10 * a + 2)]
    ring
  -- second word: the difference is positive
  have d2 : (1 / 2 : ℝ) ^ (10 * a + 4 * k + 8) ≤ Aw (pwd a (a + 1 + k)) - Bw (pwd a (a + 1 + k)) := by
    rw [A2, B2, show 4 * (a + 1 + k) + 3 * (2 * a + 1) = 10 * a + 4 * k + 7 by ring,
      show 6 * (a + 1 + k) + 2 * (2 * a + 1) = 10 * a + 4 * k + 7 + (2 * k + 1) by ring,
      pow_add _ (10 * a + 4 * k + 7) (2 * k + 1), show 10 * a + 4 * k + 8 = 10 * a + 4 * k + 7 + 1 by ring,
      pow_succ]
    have h3 : (1 / 2 : ℝ) ^ (2 * k + 1) ≤ 1 / 2 := by
      rw [pow_succ]
      have : (1 / 2 : ℝ) ^ (2 * k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have h4 : (0 : ℝ) < (1 / 2) ^ (10 * a + 4 * k + 7) := by positivity
    nlinarith
  have p1 : (0 : ℝ) < (1 / 2) ^ (10 * a + 3) := by positivity
  have p2 : (0 : ℝ) < (1 / 2) ^ (10 * a + 4 * k + 8) := by positivity
  have L1 : loss c (pwd a a) = c * ((1 / 2) ^ (10 * a + 3) / 12) := by
    unfold loss; rw [abs_of_neg (by linarith), ← d1]; ring
  have L2 : (1 - c) * ((1 / 2) ^ (10 * a + 4 * k + 8) / 12) ≤ loss c (pwd a (a + 1 + k)) := by
    unfold loss; rw [abs_of_pos (by linarith)]
    nlinarith
  have q1 : 4 / 3 * (1 / 2 : ℝ) ^ (18 * (a + 1 + k + m)) ≤
      (1 / 4) ^ (pwd a a).length * ((1 / 2) ^ (10 * a + 3) / 12) := by
    rw [l1, e4, ← pow_mul, ← mul_div_assoc, ← pow_add]
    have : (1 / 2 : ℝ) ^ (18 * (a + 1 + k + m)) ≤ (1 / 2) ^ (2 * (2 * a + 1 + 2 * a) + (10 * a + 3) + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_add _ _ 4] at this
    norm_num at this ⊢
    linarith
  have q2 : 4 / 3 * (1 / 2 : ℝ) ^ (18 * (a + 1 + k + m)) ≤
      (1 / 4) ^ (pwd a (a + 1 + k)).length * ((1 / 2) ^ (10 * a + 4 * k + 8) / 12) := by
    rw [l2, e4, ← pow_mul, ← mul_div_assoc, ← pow_add]
    have : (1 / 2 : ℝ) ^ (18 * (a + 1 + k + m)) ≤
        (1 / 2) ^ (2 * (2 * a + 1 + 2 * (a + 1 + k)) + (10 * a + 4 * k + 8) + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_add _ _ 4] at this
    norm_num at this ⊢
    linarith
  have w2 : (0 : ℝ) < (1 / 4) ^ (pwd a (a + 1 + k)).length := by positivity
  have L2' := mul_le_mul_of_nonneg_left L2 w2.le
  rw [L1]
  have t1 := mul_le_mul_of_nonneg_left q1 h0
  have t2 := mul_le_mul_of_nonneg_left q2 (sub_nonneg.2 h1)
  nlinarith

/-! ### Loss of a finite graph -/

section Graph

variable {Q : Type} (G : QGraph (YA Bool Bool) Q) (α : Q → ℝ)

/-- Loss of the node prediction, as a function of the outputs (zero before the first test). -/
noncomputable def lam (ys : List (YA Bool Bool)) : ℝ := RData.lift (loss (α (G.node ys))) ys

/-- The part of the loss at words of length `ℓ`. -/
noncomputable def lamL (ℓ : ℕ) (ys : List (YA Bool Bool)) : ℝ :=
  if (RData.wd ys).elim false (fun w => w.length == ℓ) then lam G α ys else 0

variable {G α}

theorem lam_nonneg (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1) (ys : List (YA Bool Bool)) :
    0 ≤ lam G α ys := by
  unfold lam RData.lift
  rcases RData.wd ys with _ | w
  · exact le_rfl
  · exact loss_nonneg (hα ys).1 (hα ys).2 w

theorem lamL_nonneg (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1) (ℓ : ℕ)
    (ys : List (YA Bool Bool)) : 0 ≤ lamL G α ℓ ys := by
  unfold lamL; split_ifs; exacts [lam_nonneg hα _, le_rfl]

theorem lamL_sum_le (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1) (N : ℕ)
    (ys : List (YA Bool Bool)) : ∑ ℓ ∈ range N, lamL G α ℓ ys ≤ lam G α ys := by
  have h0 := lam_nonneg hα ys
  rcases hw : RData.wd ys with _ | w
  · simpa [lamL, hw] using h0
  · simp only [lamL, hw, Option.elim_some, beq_iff_eq]
    rw [Finset.sum_ite_eq]
    split_ifs; exacts [le_rfl, h0]

theorem lamL_word (w : List Bool) (z : Bool × ZMod 4) (ys : List (YA Bool Bool)) :
    lamL G α w.length (w.map .inl ++ .inr z :: ys) =
      loss (α (G.node (w.map .inl ++ .inr z :: ys))) w := by
  unfold lamL lam RData.lift
  rw [wd_append]; simp

theorem word_term (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1) (w : List Bool)
    (z : Bool × ZMod 4) (ys : List (YA Bool Bool)) :
    (1 / 4 : ℝ) ^ w.length * loss (α (G.node (w.map .inl ++ .inr z :: ys))) w ≤
      (1 / 4) ^ w.length * hsum w.length fun u => lamL G α w.length (u.map .inl ++ .inr z :: ys) := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← lamL_word]
  exact le_hsum w (fun u => lamL G α w.length (u.map .inl ++ .inr z :: ys)) fun u => lamL_nonneg hα _ _

/-- Two even runs of pluses that the graph confuses. -/
theorem confused [Fintype Q] (q : Q) : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card Q ∧
    (List.replicate (2 * a) true).foldr (fun b q => G.g q (.inl b)) q =
    (List.replicate (2 * b) true).foldr (fun b q => G.g q (.inl b)) q := by
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (Fintype.card Q + 1) => (List.replicate (2 * (r : ℕ)) true).foldr
      (fun b q => G.g q (.inl b)) q) (by simp)
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, he⟩
  · exact ⟨j, i, h, by omega, he.symm⟩

/-- After a test the expected loss at words of length below `4M` is bounded below. -/
theorem after_test [Fintype Q] (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1)
    (z : Bool × ZMod 4) (ys : List (YA Bool Bool)) :
    4 / 3 * (1 / 2 : ℝ) ^ (18 * Fintype.card Q) ≤ ∑ ℓ ∈ range (4 * Fintype.card Q),
      (1 / 4 : ℝ) ^ ℓ * hsum ℓ fun w => lamL G α ℓ (w.map .inl ++ .inr z :: ys) := by
  obtain ⟨a, b, hab, hbM, hnode⟩ := confused (G := G) (G.node (.inr z :: ys))
  have hsame : G.node ((pwd a a).map .inl ++ .inr z :: ys) =
      G.node ((pwd a b).map .inl ++ .inr z :: ys) := by
    rw [node_append, node_append, pwd, pwd, List.foldr_append, List.foldr_append, hnode]
  have h1 := word_term hα (pwd a a) z ys
  have h2 := word_term hα (pwd a b) z ys
  rw [hsame] at h1
  have hp := pair_loss hab hbM (hα ((pwd a b).map .inl ++ .inr z :: ys)).1
    (hα ((pwd a b).map .inl ++ .inr z :: ys)).2
  have l1 := (pwd_vals a a).1
  have l2 := (pwd_vals a b).1
  have hne : (pwd a a).length ≠ (pwd a b).length := by omega
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg
    (s := {(pwd a a).length, (pwd a b).length}) (t := range (4 * Fintype.card Q))
    (f := fun ℓ => (1 / 4 : ℝ) ^ ℓ * hsum ℓ fun w => lamL G α ℓ (w.map .inl ++ .inr z :: ys))
    (fun ℓ hℓ => by
      rw [Finset.mem_insert, Finset.mem_singleton] at hℓ
      rw [Finset.mem_range]; omega)
    (fun ℓ _ _ => mul_nonneg (by positivity) (hsum_nonneg fun w _ => lamL_nonneg hα _ _))
  rw [Finset.sum_pair hne] at h3
  exact hp.trans ((add_le_add h1 h2).trans h3)

theorem after_any [Fintype Q] (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1)
    (zs : List (YA Bool Bool)) :
    4 / 3 * (1 / 2 : ℝ) ^ (18 * Fintype.card Q) * isT zs ≤ ∑ ℓ ∈ range (4 * Fintype.card Q),
      (1 / 4 : ℝ) ^ ℓ * hsum ℓ fun w => lamL G α ℓ (w.map .inl ++ zs) := by
  have h0 : 0 ≤ ∑ ℓ ∈ range (4 * Fintype.card Q),
      (1 / 4 : ℝ) ^ ℓ * hsum ℓ fun w => lamL G α ℓ (w.map .inl ++ zs) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (by positivity) (hsum_nonneg fun w _ => lamL_nonneg hα _ _)
  rcases zs with _ | ⟨y, ys⟩
  · rw [isT, mul_zero]; exact h0
  rcases y with b | z
  · rw [isT, mul_zero]; exact h0
  · rw [isT, mul_one]; exact after_test hα z ys

variable (R : RData Bool Bool (Fin 3)) (π : Policy XA (YA Bool Bool)) (s₀ : Fin 3)

/-- Each test is followed by a loss. -/
theorem loss_after [Fintype Q] (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1) (τ : ℕ) :
    4 / 3 * (1 / 2 : ℝ) ^ (18 * Fintype.card Q) * R.Ex π s₀ τ (fun l => isT (l.map Prod.snd)) ≤
      ∑ ℓ ∈ range (4 * Fintype.card Q),
        R.Ex π s₀ (τ + ℓ) (fun l => lamL G α ℓ (l.map Prod.snd)) := by
  have h1 := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ range (4 * Fintype.card Q)) =>
    Ex_letters R π s₀ τ ℓ (lamL G α ℓ) (lamL_nonneg hα ℓ)
  refine le_trans ?_ h1
  have e1 : (1 / (2 * (Fintype.card Bool : ℝ))) = 1 / 4 := by rw [Fintype.card_bool]; norm_num
  rw [e1, ← R.Ex_const_mul]
  have e2 : ∑ ℓ ∈ range (4 * Fintype.card Q), (1 / 4 : ℝ) ^ ℓ *
      R.Ex π s₀ τ (fun l => hsum ℓ fun w => lamL G α ℓ (w.map .inl ++ l.map Prod.snd)) =
      R.Ex π s₀ τ (fun l => ∑ ℓ ∈ range (4 * Fintype.card Q), (1 / 4 : ℝ) ^ ℓ *
        hsum ℓ fun w => lamL G α ℓ (w.map .inl ++ l.map Prod.snd)) := by
    simp only [← R.Ex_const_mul]
    unfold RData.Ex
    rw [← hsum_sum]
    refine hsum_congr fun l _ => ?_
    rw [← Finset.mul_sum]
  rw [e2]
  exact R.Ex_mono π s₀ fun l _ => after_any hα _

/-- Total loss. -/
theorem total_loss [Fintype Q] (hα : ∀ ys, 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1) (n : ℕ) :
    2 / 3 * (1 / 2 : ℝ) ^ (18 * Fintype.card Q) * ((n : ℝ) - (4 * Fintype.card Q + 1)) ≤
      ∑ t ∈ range n, R.Ex π s₀ t (fun l => lam G α (l.map Prod.snd)) := by
  have hnn : ∀ t, 0 ≤ R.Ex π s₀ t (fun l => lam G α (l.map Prod.snd)) := fun t =>
    hsum_nonneg fun l _ => mul_nonneg (R.joint_nonneg _ _ _) (lam_nonneg hα _)
  have hg0 : ∀ ℓ t, 0 ≤ R.Ex π s₀ t (fun l => lamL G α ℓ (l.map Prod.snd)) := fun ℓ t =>
    hsum_nonneg fun l _ => mul_nonneg (R.joint_nonneg _ _ _) (lamL_nonneg hα _ _)
  have hla := loss_after (G := G) (α := α) R π s₀ hα
  have hg1 : ∀ t, ∑ ℓ ∈ range (4 * Fintype.card Q), R.Ex π s₀ t (fun l => lamL G α ℓ (l.map Prod.snd)) ≤
      R.Ex π s₀ t (fun l => lam G α (l.map Prod.snd)) := by
    intro t
    unfold RData.Ex
    rw [← hsum_sum]
    refine hsum_mono fun l _ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (R.joint_nonneg _ _ _)
    exact lamL_sum_le hα _ _
  generalize Fintype.card Q = M at *
  have hp : (0 : ℝ) < (1 / 2) ^ (18 * M) := by positivity
  generalize (1 / 2 : ℝ) ^ (18 * M) = p at *
  generalize hg : (fun ℓ t => R.Ex π s₀ t (fun l => lamL G α ℓ (l.map Prod.snd))) = g
  have hge : ∀ ℓ t, R.Ex π s₀ t (fun l => lamL G α ℓ (l.map Prod.snd)) = g ℓ t := fun ℓ t => by rw [← hg]
  simp only [hge] at hg0 hla hg1
  by_cases hn : n ≤ 4 * M
  · refine le_trans ?_ (Finset.sum_nonneg fun t _ => hnn t)
    have : (n : ℝ) ≤ 4 * M := by exact_mod_cast hn
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 4 * M := ⟨n - 1 - 4 * M, by omega⟩
  have h1 : ∀ ℓ ∈ range (4 * M), ∑ τ ∈ range m, g ℓ (τ + 1 + ℓ) ≤
      ∑ t ∈ range (m + 1 + 4 * M), g ℓ t := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    have : ∑ τ ∈ range m, g ℓ (τ + 1 + ℓ) = ∑ t ∈ (range m).image (fun τ => τ + 1 + ℓ), g ℓ t := by
      rw [Finset.sum_image]; intro x _ y _ h; simpa using h
    rw [this]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun t _ _ => hg0 ℓ t
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_range] at hτ ⊢; omega
  calc 2 / 3 * p * (((m + 1 + 4 * M : ℕ) : ℝ) - (4 * M + 1)) = ∑ _τ ∈ range m, 4 / 3 * p * (1 / 2) := by
        simp only [Finset.sum_const, card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ τ ∈ range m, ∑ ℓ ∈ range (4 * M), g ℓ (τ + 1 + ℓ) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have := hla (τ + 1)
        rwa [Ex_isT] at this
    _ = ∑ ℓ ∈ range (4 * M), ∑ τ ∈ range m, g ℓ (τ + 1 + ℓ) := Finset.sum_comm
    _ ≤ ∑ ℓ ∈ range (4 * M), ∑ t ∈ range (m + 1 + 4 * M), g ℓ t := Finset.sum_le_sum h1
    _ = ∑ t ∈ range (m + 1 + 4 * M), ∑ ℓ ∈ range (4 * M), g ℓ t := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun t _ => hg1 t

variable (hπ : ∀ h, ∑ b, π.p h (true, b) = α (G.node (h.map Prod.snd)))
include hπ

theorem pred_split (h : List (XA × YA Bool Bool)) :
    ∑ b, π.p h (true, b) + ∑ b, π.p h (false, b) = 1 := by
  rw [← π.sum_one h, Fintype.sum_prod_type, Fintype.sum_bool]

/-- The prediction probability is a probability at reachable nodes. -/
theorem pred_prob (ys : List (YA Bool Bool)) : 0 ≤ α (G.node ys) ∧ α (G.node ys) ≤ 1 := by
  obtain ⟨h, rfl⟩ : ∃ h : List (XA × YA Bool Bool), h.map Prod.snd = ys :=
    ⟨ys.map fun y => ((false, 0), y), by simp [Function.comp_def]⟩
  have h2 := pred_split π hπ h
  have h3 : 0 ≤ ∑ b, π.p h (true, b) := Finset.sum_nonneg fun b _ => π.nonneg _ _
  have h4 : 0 ≤ ∑ b, π.p h (false, b) := Finset.sum_nonneg fun b _ => π.nonneg _ _
  rw [← hπ]; constructor <;> linarith

theorem drift_lam (h : List (XA × YA Bool Bool)) :
    (exData 1 one_mem).drift π s₀ h ≤ RData.lift (exData 1 one_mem).gmax (h.map Prod.snd) +
      ((if RData.wd (h.map Prod.snd) = none then 1 else 0) + (-1) * lam G α (h.map Prod.snd)) := by
  have hb := (exData 1 one_mem).bel_prob s₀ (h.map Prod.snd)
  have e : (exData 1 one_mem).drift π s₀ h =
      α (G.node (h.map Prod.snd)) * (exData 1 one_mem).pw ((exData 1 one_mem).bel s₀ (h.map Prod.snd)) true +
      (1 - α (G.node (h.map Prod.snd))) *
        (exData 1 one_mem).pw ((exData 1 one_mem).bel s₀ (h.map Prod.snd)) false := by
    unfold RData.drift
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [← Finset.sum_mul]
    rw [hπ, ← hπ h, eq_sub_of_add_eq' (pred_split π hπ h)]
  rw [e]
  have h01 := pred_prob π hπ (h.map Prod.snd)
  unfold lam RData.lift
  rcases hw : RData.wd (h.map Prod.snd) with _ | w
  · have h1 := ((exData 1 one_mem).pw_bounds hb.1 hb.2 true).2
    have h2 := ((exData 1 one_mem).pw_bounds hb.1 hb.2 false).2
    simp only [Option.elim_none, if_true]
    nlinarith
  · rw [(exData 1 one_mem).bel_of_wd s₀ hw]
    have g1 : (exData 1 one_mem).pw ((exData 1 one_mem).bw w) true = 1 / 2 + (1 * Aw w - Bw w) / 24 :=
      (ex_gw 1 one_mem w).1
    have g0 : (exData 1 one_mem).pw ((exData 1 one_mem).bw w) false = 1 / 2 - (1 * Aw w - Bw w) / 24 :=
      (ex_gw 1 one_mem w).2
    simp only [Option.elim_some, reduceCtorEq, if_false]
    rw [ex_gmax, g1, g0]
    unfold loss
    rw [one_mul]
    apply le_of_eq; ring

end Graph

/-- The `M`-node encoder theorem, finite-horizon form. -/
theorem encoder_loss_finite {Q : Type} [Fintype Q] (G : QGraph (YA Bool Bool) Q) (α : Q → ℝ)
    (π : Policy XA (YA Bool Bool))
    (hπ : ∀ h, ∑ b, π.p h (true, b) = α (G.node (h.map Prod.snd))) (s₀ : Fin 3) (n : ℕ) :
    Wex.dirInfo π s₀ n ≤ n * (Wex.capFb - (1 / 2) ^ (18 * Fintype.card Q) / 12) +
      (1 + (4 * Fintype.card Q + 2)) := by
  have htot := total_loss (G := G) (α := α) (exData 1 one_mem) π s₀ (pred_prob π hπ) n
  have h1 := (exData 1 one_mem).dirInfo_le π s₀ n
  rw [RData.Ex_log] at h1
  have h2 := Finset.sum_le_sum fun t (_ : t ∈ range n) =>
    (exData 1 one_mem).Ex_mono π s₀ (n := t) fun h _ => drift_lam π s₀ hπ h
  have h3 : ∀ t ∈ range n, (exData 1 one_mem).Ex π s₀ t
      (fun h => RData.lift (exData 1 one_mem).gmax (h.map Prod.snd) +
      ((if RData.wd (h.map Prod.snd) = none then 1 else 0) + (-1) * lam G α (h.map Prod.snd))) ≤
      Eword (exData 1 one_mem).gmax + ((1 / 2) ^ t +
        (-1) * (exData 1 one_mem).Ex π s₀ t (fun l => lam G α (l.map Prod.snd))) := by
    intro t _
    rw [RData.Ex_add, RData.Ex_add, RData.Ex_none, RData.Ex_const_mul, RData.Ex_lift]
    exact add_le_add_left (partial_le_Eword (fun w => ((exData 1 one_mem).gmax_bounds w).1)
      (fun w => ((exData 1 one_mem).gmax_bounds w).2) t) _
  have h4 := h2.trans (Finset.sum_le_sum h3)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  simp only [Finset.sum_const, card_range, nsmul_eq_mul] at h4
  have h5 := RData.sum_half_pow_le n
  have hc : Wex.capFb = 1 / 8 * Eword (exData 1 one_mem).gmax := (exData 1 one_mem).capFb_eq
  have hd : Wex.dirInfo π s₀ n = (exData 1 one_mem).chan.dirInfo π s₀ n := rfl
  rw [hc, hd]
  have hM0 : (0 : ℝ) ≤ Fintype.card Q := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) < (1 / 2) ^ (18 * Fintype.card Q) := by positivity
  have hp1 : (1 / 2 : ℝ) ^ (18 * Fintype.card Q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  generalize (1 / 2 : ℝ) ^ (18 * Fintype.card Q) = p at *
  have h7 : p * (4 * (Fintype.card Q : ℝ) + 1) ≤ 4 * Fintype.card Q + 1 :=
    mul_le_of_le_one_left (by linarith) hp1
  linarith

/-- **Encoder loss, lower bound.** Every causal input law whose prediction probability is a function
of a node of an `M`-node graph has directed-information rate at most `C_FB - 2^{-18M}/12`. -/
theorem encoder_loss_lower {Q : Type} [Fintype Q] (G : QGraph (YA Bool Bool) Q) (α : Q → ℝ)
    (π : Policy XA (YA Bool Bool))
    (hπ : ∀ h, ∑ b, π.p h (true, b) = α (G.node (h.map Prod.snd))) (s₀ : Fin 3) :
    Filter.limsup (fun n : ℕ => ((1 / (n : ℝ) * Wex.dirInfo π s₀ n : ℝ) : EReal)) Filter.atTop ≤
      ((Wex.capFb - (1 / 2) ^ (18 * Fintype.card Q) / 12 : ℝ) : EReal) := by
  set c := Wex.capFb - (1 / 2 : ℝ) ^ (18 * Fintype.card Q) / 12
  set K : ℝ := 1 + (4 * Fintype.card Q + 2)
  have hlim : Filter.Tendsto (fun n : ℕ => ((c + K * (1 / (n : ℝ)) : ℝ) : EReal)) Filter.atTop
      (nhds ((c : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K |>.const_add c
  rw [← hlim.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [EReal.coe_le_coe_iff]
  have h := mul_le_mul_of_nonneg_left (encoder_loss_finite G α π hπ s₀ n) (one_div_pos.2 hn0).le
  refine h.trans (le_of_eq ?_)
  change _ = c + K * (1 / (n : ℝ))
  rw [mul_add, ← mul_assoc, one_div_mul_cancel hn0.ne', one_mul, mul_comm (1 / (n : ℝ))]

/-! ### The clipped counter -/

/-- Clipped counter with values `0, …, 2K`, centred at `K`. -/
def clip (K : ℕ) : QGraph (YA Bool Bool) (Fin (2 * K + 1)) where
  q₀ := ⟨K, by omega⟩
  g q y := match y with
    | .inr _ => ⟨K, by omega⟩
    | .inl b => if b then ⟨min (q + 1) (2 * K), by omega⟩ else ⟨q - 1, by have := q.isLt; omega⟩

/-- Prediction of the clipped counter. -/
def clipPred (K : ℕ) (q : Fin (2 * K + 1)) : Bool := decide (K < (q : ℕ))

theorem clip_inv (K : ℕ) (ys : List (YA Bool Bool)) (w : List Bool) (hw : RData.wd ys = some w) :
    let c : ℤ := (((clip K).node ys : Fin (2 * K + 1)) : ℕ) - (K : ℤ)
    (dw w ≤ c ∨ 2 * (K : ℤ) + 1 ≤ w.length + c) ∧ (c ≤ dw w ∨ 2 * (K : ℤ) + 1 ≤ w.length - c) ∧
      c ≤ w.length ∧ -c ≤ w.length := by
  induction ys generalizing w with
  | nil => simp [RData.wd] at hw
  | cons y ys ih =>
    rcases y with b | z
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hw
      have h := ih v hv
      have hlt := ((clip K).node ys).isLt
      set q := (clip K).node ys
      cases b
      · have e : (((clip K).node (.inl false :: ys) : Fin (2 * K + 1)) : ℕ) = (q : ℕ) - 1 := rfl
        simp only [e, dw, List.length_cons, Bool.false_eq_true, if_false] at h ⊢
        omega
      · have e : (((clip K).node (.inl true :: ys) : Fin (2 * K + 1)) : ℕ) = min ((q : ℕ) + 1) (2 * K) := rfl
        simp only [e, dw, List.length_cons, if_true] at h ⊢
        omega
    · simp only [RData.wd, Option.some.injEq] at hw
      subst hw
      have e : (((clip K).node (.inr z :: ys) : Fin (2 * K + 1)) : ℕ) = K := rfl
      simp only [e, dw, List.length_nil]; omega

theorem AB_sign (w : List Bool) : (0 < dw w → Bw w ≤ Aw w) ∧ (dw w ≤ 0 → Aw w ≤ Bw w) := by
  obtain ⟨-, -, hB, -⟩ := AB_bounds w
  rw [Aw_eq_Bw]
  constructor
  · intro h
    exact le_mul_of_one_le_right hB.le (one_le_zpow₀ (by norm_num) h.le)
  · intro h
    exact mul_le_of_le_one_right hB.le (zpow_le_one_of_nonpos₀ (by norm_num) h)

/-- **Encoder loss, upper bound.** The clipped counter with `M = 2K + 1` nodes loses at most
`2^{-3M}/168`, uniformly over the initial state and up to a bounded total. -/
theorem encoder_loss_upper (K : ℕ) : ∃ π : Policy XA (YA Bool Bool),
    (∀ h, ∑ b, π.p h (true, b) =
      if clipPred K ((clip K).node (h.map Prod.snd)) then 1 else 0) ∧
    ∀ (s₀ : Fin 3) (n : ℕ),
      n * (Wex.capFb - (1 / 2) ^ (3 * (2 * K + 1)) / 168) - 1 ≤ Wex.dirInfo π s₀ n := by
  set R := exData 1 one_mem with hR
  have hW : Wex = R.chan := rfl
  set a : List (YA Bool Bool) → Bool := fun ys => clipPred K ((clip K).node ys) with ha
  refine ⟨RData.unif a, fun h => ?_, fun s₀ n => ?_⟩
  · simp only [RData.unif]
    rw [sum_zmod4]
    cases hc : clipPred K ((clip K).node (h.map Prod.snd)) <;> simp [ha, hc]; norm_num
  -- the residual after long words
  let e : List Bool → ℝ := fun w => if w.length < 2 * K + 1 then 0 else 1 / 12 * (1 / 4) ^ w.length
  have he : ∀ w, 0 ≤ e w ∧ e w ≤ 1 / 12 := by
    intro w
    simp only [e]
    have h2 := pow4_le_one w.length
    split_ifs
    · norm_num
    · exact ⟨by positivity, by linarith⟩
  have hg := fun w => R.gmax_bounds w
  have hhalf : ∀ w, 1 / 2 ≤ R.gmax w := fun w => by rw [hR, ex_gmax]; linarith [abs_nonneg (1 * Aw w - Bw w)]
  have hpred : ∀ ys w, RData.wd ys = some w → R.gmax w + (-1) * e w ≤ R.gw (a ys) w := by
    intro ys w hw
    have hinv := clip_inv K ys w hw
    have hsgn := AB_sign w
    simp only at hinv
    have hgw : R.gw (a ys) w = 1 / 2 + (if a ys then 1 else -1) * ((Aw w - Bw w) / 24) := by
      cases h : a ys
      · rw [hR, (ex_gw 1 one_mem w).2]; simp; ring
      · rw [hR, (ex_gw 1 one_mem w).1]; simp
    rw [hgw, hR, ex_gmax, one_mul]
    by_cases hlen : w.length < 2 * K + 1
    · have h0 : e w = 0 := if_pos hlen
      rw [h0]
      by_cases hc : K < (((clip K).node ys : Fin (2 * K + 1)) : ℕ)
      · have e1 : a ys = true := by simp [ha, clipPred, hc]
        have h1 : Bw w ≤ Aw w := by
          by_cases hd : 0 < dw w
          · exact hsgn.1 hd
          · have : dw w = 0 := by omega
            rw [Aw_eq_Bw, this]; simp
        rw [e1, abs_of_nonneg (by linarith)]; simp
      · have e1 : a ys = false := by simp [ha, clipPred, hc]
        have h1 : Aw w ≤ Bw w := hsgn.2 (by omega)
        rw [e1, abs_of_nonpos (by linarith)]; simp; linarith
    · have h0 : e w = 1 / 12 * (1 / 4) ^ w.length := if_neg hlen
      rw [h0]
      obtain ⟨a1, a2, a3, a4⟩ := AB_bounds w
      have h1 : |Aw w - Bw w| ≤ (1 / 4) ^ w.length := by rw [abs_le]; constructor <;> linarith
      have h2 := abs_le.1 (le_refl |Aw w - Bw w|)
      split_ifs <;> linarith [h2.1, h2.2]
  have h1 := R.gain_unif_ge s₀ a (fun w => R.gmax w + (-1) * e w)
    (fun w => by linarith [hhalf w, (he w).2]) (fun w => by linarith [(hg w).2, (he w).1]) hpred n
  rw [Eword_add (B := 1) (B' := 1) (fun w => abs_le.2 ⟨by linarith [(hg w).1], (hg w).2⟩)
    (fun w => abs_le.2 ⟨by linarith [(he w).2], by linarith [(he w).1]⟩), Eword_const_mul] at h1
  have htail := Eword_le_tail (g := e) (c := 1 / 12) (r := 1 / 4) (n := 2 * K + 1)
    (by norm_num) (by norm_num) (by norm_num) (fun w => (he w).1)
    (fun w hw => if_pos hw) (fun w hw => (if_neg (by omega)).le)
  have e2 : 1 / 12 / 2 * (1 / 4 / 2 : ℝ) ^ (2 * K + 1) / (1 - 1 / 4 / 2) =
      (1 / 2) ^ (3 * (2 * K + 1)) / 21 := by
    rw [pow_mul (1 / 2 : ℝ) 3]; norm_num; ring
  rw [e2] at htail
  rw [hW, R.dirInfo_unif, R.capFb_eq]
  refine le_trans ?_ h1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left htail hn
  nlinarith

end InfoTheory.PaperProofs.FscFeedbackCapacityNonUnifilar
