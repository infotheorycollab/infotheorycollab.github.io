import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Lemma4

/-! # Theorem 1(a): exponential localization of the fair-input rate; Lemma 2(iv) error bound. -/

noncomputable section
open scoped Classical
open Finset Real Filter Topology

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ}

theorem um_nonneg (p : ℝ) (m : ℕ) : 0 ≤ um p m := by
  unfold um; positivity

theorem um_one (p : ℝ) : um p 1 = 4 := by
  simp [um]; norm_num

theorem hbar_of_ge {u : ℝ} (hu : 1 / 2 ≤ u) : hbar u = Real.log 2 := by
  unfold hbar; rw [min_eq_right hu, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv]

/-- Theorem 1(a), main bound: `b_m - a_m ≤ h̄(u_m)` for every `m ≥ 1`. -/
theorem bb_sub_aa_le_um (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 1 ≤ m) :
    bb p m - aa p m ≤ hbar (um p m) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · obtain rfl : m = 1 := by omega
    rw [um_one, hbar_of_ge (by norm_num), bb_one hp hp1]
    linarith [aa_nonneg hp hp1 1, Real.binEntropy_le_log_two (p := p)]
  · exact (bb_sub_aa_le hp hp1 h).trans
      (hbar_mono (Set.mem_Ici.2 (Enu_nonneg hp hp1 m)) (Set.mem_Ici.2 (um_nonneg p m))
        (lemma4 hp hp1 h))

/-- **Theorem 1(a)**: `0 ≤ a - a_m ≤ b_m - a_m ≤ h̄(u_m)` for `m ≥ 1`, and `a ≤ h(p)` (nats). -/
theorem thm1a (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ aLim p - aa p m ∧ aLim p - aa p m ≤ bb p m - aa p m ∧
      bb p m - aa p m ≤ hbar (um p m) ∧ aLim p ≤ Real.binEntropy p :=
  ⟨sub_nonneg.2 (aa_le_aLim hp hp1 m), sub_le_sub_right (aLim_le_bb hp hp1 (by omega)) _,
    bb_sub_aa_le_um hp hp1 hm, aLim_le_binEntropy hp hp1⟩

/-- `u_m ≤ 5 e^{-mpq/64}`. -/
theorem um_le (hp : 0 < p) (hp1 : p < 1) (m : ℕ) :
    um p m ≤ 5 * Real.exp (-(m * (p * (1 - p)) / 64)) := by
  unfold um
  set d := m / 4
  set ρ := p * (1 - p) / 2
  have hρ : 0 ≤ ρ := by simp only [ρ]; nlinarith
  have hρ4 : ρ ≤ 1 / 8 := by simp only [ρ]; nlinarith [sq_nonneg (p - 1 / 2)]
  have hd : ((m : ℝ) - 3) / 4 ≤ d := by
    have : m ≤ 4 * d + 3 := by omega
    have : (m : ℝ) ≤ 4 * d + 3 := by exact_mod_cast this
    linarith
  have h2 : (2 : ℝ) ^ (1 - d * ρ / 2) ≤ 2 * Real.exp (-(d * ρ / 8)) := by
    rw [Real.rpow_def_of_pos two_pos, sub_eq_add_neg, mul_add, mul_one, Real.exp_add,
      Real.exp_log two_pos]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by norm_num)
    have := Real.log_two_gt_d9
    have : 0 ≤ (d : ℝ) * ρ := mul_nonneg (Nat.cast_nonneg _) hρ
    nlinarith
  have h3 : Real.exp (-(d * ρ / 8)) ≤ Real.exp (3 / 256) * Real.exp (-(m * (p * (1 - p)) / 64)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (d : ℝ) * ρ ≥ ((m : ℝ) - 3) / 4 * ρ := mul_le_mul_of_nonneg_right hd hρ
    simp only [ρ] at *
    nlinarith
  have h4 : Real.exp (3 / 256) ≤ 5 / 4 := by
    have := Real.add_one_le_exp (-(3 / 256 : ℝ))
    have hpos := Real.exp_pos (3 / 256 : ℝ)
    have e : Real.exp (3 / 256) * Real.exp (-(3 / 256)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith
  have := Real.exp_pos (-(m * (p * (1 - p)) / 64))
  nlinarith

/-- **Theorem 1(a)**, explicit rate: `a - a_m ≤ h̄(5 e^{-mpq/64})` for `m ≥ 1`. -/
theorem aLim_sub_aa_le (hp : 0 < p) (hp1 : p < 1) {m : ℕ} (hm : 1 ≤ m) :
    aLim p - aa p m ≤ hbar (5 * Real.exp (-(m * (p * (1 - p)) / 64))) := by
  obtain ⟨_, h2, h3, _⟩ := thm1a hp hp1 hm
  exact (h2.trans h3).trans (hbar_mono (Set.mem_Ici.2 (um_nonneg p m))
    (Set.mem_Ici.2 (by positivity)) (um_le hp hp1 m))

/-- `h̄(u) ≤ 3 √u`. -/
theorem hbar_le_sqrt {u : ℝ} (hu : 0 ≤ u) : hbar u ≤ 3 * Real.sqrt u := by
  rcases le_or_gt (1 / 2) u with h | h
  · rw [hbar_of_ge h]
    have : Real.sqrt (1 / 2) ≤ Real.sqrt u := Real.sqrt_le_sqrt h
    have h5 : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have := Real.log_two_lt_d9
    linarith
  · rcases hu.lt_or_eq with hu0 | hu0
    · refine (hbar_le_entBound hu0 h.le).trans ?_
      have hs := Real.sqrt_pos.2 hu0
      have hss : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu
      have hl : -Real.log u ≤ 2 * ((Real.sqrt u)⁻¹ - 1) := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
        have h2 : Real.log u = Real.log (Real.sqrt u) + Real.log (Real.sqrt u) := by
          rw [← Real.log_mul hs.ne' hs.ne', hss]
        rw [Real.log_inv] at h1
        linarith
      have hinv : u * (Real.sqrt u)⁻¹ = Real.sqrt u := by
        rw [eq_comm, eq_mul_inv_iff_mul_eq₀ hs.ne', hss]
      calc u * (1 - Real.log u) ≤ u * (1 + 2 * ((Real.sqrt u)⁻¹ - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) hu
        _ = 2 * (u * (Real.sqrt u)⁻¹) - u := by ring
        _ ≤ 3 * Real.sqrt u := by rw [hinv]; linarith
    · rw [← hu0]; simp [hbar]

/-- The summable majorant. -/
theorem summable_major (hp : 0 < p) (hp1 : p < 1) :
    Summable fun m : ℕ => 3 * Real.sqrt (5 * Real.exp (-((m + 1 : ℕ) * (p * (1 - p)) / 64))) := by
  have hc : 0 < p * (1 - p) / 128 := by nlinarith
  have : (fun m : ℕ => 3 * Real.sqrt (5 * Real.exp (-((m + 1 : ℕ) * (p * (1 - p)) / 64)))) =
      fun m : ℕ => (3 * Real.sqrt 5 * Real.exp (-(p * (1 - p) / 128))) *
        Real.exp (-(p * (1 - p) / 128)) ^ m := by
    funext m
    rw [Real.sqrt_mul (by norm_num), ← Real.exp_nat_mul, show Real.sqrt (Real.exp
      (-((m + 1 : ℕ) * (p * (1 - p)) / 64))) = Real.exp (-((m + 1 : ℕ) * (p * (1 - p)) / 128)) by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      congr 1; ring]
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    push_cast; ring
  rw [this]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le
    ((Real.exp_lt_exp.2 (show _ < (0 : ℝ) by linarith)).trans_eq Real.exp_zero)).mul_left _

/-- `K(p) = Σ_{m ≥ 1} (a - a_m)` (nats). -/
def Kn (p : ℝ) : ℝ := ∑' m : ℕ, (aLim p - aa p (m + 1))

/-- `K̄(p) = Σ_{m ≥ 1} min{h(p), h̄(u_m)}` (nats). -/
def Kbar (p : ℝ) : ℝ := ∑' m : ℕ, min (Real.binEntropy p) (hbar (um p (m + 1)))

theorem summable_Kbar (hp : 0 < p) (hp1 : p < 1) :
    Summable fun m : ℕ => min (Real.binEntropy p) (hbar (um p (m + 1))) := by
  refine Summable.of_nonneg_of_le (fun m => le_min (Real.binEntropy_nonneg hp.le hp1.le)
    (hbar_nonneg (um_nonneg p _))) (fun m => ?_) (summable_major hp hp1)
  refine (min_le_right _ _).trans ((hbar_mono (Set.mem_Ici.2 (um_nonneg p _))
    (Set.mem_Ici.2 (by positivity)) (um_le hp hp1 (m + 1))).trans (hbar_le_sqrt (by positivity)))

theorem term_le_Kbar_term (hp : 0 < p) (hp1 : p < 1) (m : ℕ) :
    aLim p - aa p (m + 1) ≤ min (Real.binEntropy p) (hbar (um p (m + 1))) := by
  obtain ⟨_, h2, h3, h4⟩ := thm1a hp hp1 (m := m + 1) (by omega)
  exact le_min (by linarith [aa_nonneg hp hp1 (m + 1)]) (h2.trans h3)

theorem summable_K (hp : 0 < p) (hp1 : p < 1) :
    Summable fun m : ℕ => aLim p - aa p (m + 1) :=
  Summable.of_nonneg_of_le (fun m => sub_nonneg.2 (aa_le_aLim hp hp1 _))
    (term_le_Kbar_term hp hp1) (summable_Kbar hp hp1)

/-- **Theorem 1(a)**: `K(p) ≤ K̄(p) < ∞`. -/
theorem K_le_Kbar (hp : 0 < p) (hp1 : p < 1) : Kn p ≤ Kbar p :=
  Summable.tsum_le_tsum (term_le_Kbar_term hp hp1) (summable_K hp hp1) (summable_Kbar hp hp1)

theorem Kn_nonneg (hp : 0 < p) (hp1 : p < 1) : 0 ≤ Kn p :=
  tsum_nonneg fun m => sub_nonneg.2 (aa_le_aLim hp hp1 _)

/-- Partial sums of the deficits are bounded by `K`. -/
theorem partial_le_K (hp : 0 < p) (hp1 : p < 1) (n : ℕ) :
    ∑ m ∈ range n, (aLim p - aa p (m + 1)) ≤ Kn p :=
  (summable_K hp hp1).sum_le_tsum _ fun m _ => sub_nonneg.2 (aa_le_aLim hp hp1 _)

/-- `E_U H_ℓ ≥ ℓ a - K`. -/
theorem EH_ge (hp : 0 < p) (hp1 : p < 1) (n : ℕ) : n * aLim p - Kn p ≤ EH p n := by
  rw [EH_eq_sum hp hp1, sum_range_succ', aa_zero, add_zero]
  have := partial_le_K hp hp1 n
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this
  linarith

/-- **Lemma 2(iv)**, error bound: `|I_U^{(n)}/n - I_U| ≤ max{log(n+1), K}/n` (bits). -/
theorem IUn_error (hp : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n) :
    |IUn p n / n - IU p| ≤ max (Real.logb 2 (n + 1)) (Kn p / Real.log 2) / n := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI := IUn_mul_log hp hp1 n
  set S := ent (jw p (unif n)) Sv
  set D := ∑ m ∈ range n, (aLim p - aa p (m + 1))
  have hEH : EH p n = n * aLim p - D := by
    rw [EH_eq_sum hp hp1, sum_range_succ', aa_zero, add_zero]
    simp only [D, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; ring
  have hdiff : (IUn p n / n - IU p) = (S - D) / (n * Real.log 2) := by
    unfold IU
    field_simp
    rw [hI, hEH]; ring
  rw [hdiff, abs_div, abs_of_pos (mul_pos hn' hl), div_le_div_iff₀ (mul_pos hn' hl) hn']
  have hS0 := ent_Sv_nonneg hp hp1 n
  have hS1 := ent_Sv_le hp hp1 n
  have hD0 : 0 ≤ D := sum_nonneg fun m _ => sub_nonneg.2 (aa_le_aLim hp hp1 _)
  have hD1 := partial_le_K hp hp1 n
  have hmax : |S - D| ≤ max (Real.log (n + 1)) (Kn p) := by
    rw [abs_le]; constructor
    · linarith [le_max_right (Real.log (n + 1)) (Kn p)]
    · linarith [le_max_left (Real.log (n + 1)) (Kn p)]
  have e : max (Real.logb 2 (n + 1)) (Kn p / Real.log 2) * (n * Real.log 2) =
      max (Real.log (n + 1)) (Kn p) * n := by
    rw [Real.logb, max_div_div_right hl.le]; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hmax hn'.le

/-- `Σ_{m=1}^n g_m(x_{n-m+1:n})`: the sum of `g` over all suffixes of `x`. -/
def sufG (p : ℝ) : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n + 1, x => gg p x + sufG p n (Fin.tail x)

theorem HH_fin_zero (p : ℝ) (x : Fin 0 → Bool) : HH p x = 0 := by
  unfold HH
  rw [show (mask : (Fin 0 → Option Bool) → (Fin 0 → Bool)) = fun _ => Fin.elim0 from
    funext fun _ => funext fun i => i.elim0]
  exact cent_const _ _

/-- **Lemma 2(i)**: `H_n(x) = Σ_{m=1}^n g_m(x_{n-m+1:n})` (nats). -/
theorem HH_eq_sufG (hp : 0 < p) (hp1 : p < 1) : ∀ (n : ℕ) (x : Fin n → Bool), HH p x = sufG p n x
  | 0, x => by rw [HH_fin_zero]; rfl
  | n + 1, x => by
    have e : x = Fin.cons (x 0) (Fin.tail x) := (Fin.cons_self_tail x).symm
    show HH p x = gg p x + sufG p n (Fin.tail x)
    rw [← HH_eq_sufG hp hp1 n (Fin.tail x)]
    conv_lhs => rw [e]
    conv_rhs => rw [e]
    rw [HH_cons hp hp1]
    simp only [Fin.tail_cons]

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
