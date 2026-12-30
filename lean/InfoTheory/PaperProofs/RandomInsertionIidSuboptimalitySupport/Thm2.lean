import InfoTheory.PaperProofs.RandomInsertionIidSuboptimalitySupport.Blocks

/-! # Theorem 2: strict suboptimality of fair i.i.d. input. -/

noncomputable section
open scoped Classical
open Finset Real Filter Topology

namespace InfoTheory.PaperProofs.RandomInsertionIidSuboptimality

variable {p : ℝ}

/-! ### Divergence of the block mixture. -/

theorem KLU_Pblk_le (N : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    KLU (Pblk N θ) ≤ θ ^ 2 * (2 ^ N - 1) := by
  unfold KLU
  set c : ℝ := (1 - θ) * (2 : ℝ)⁻¹ ^ N with hc
  have h2 : (2 : ℝ) ^ N * (2 : ℝ)⁻¹ ^ N = 1 := by rw [← mul_pow]; norm_num
  have hle : ∀ b : Fin N → Bool, Pblk N θ b * Real.log (Pblk N θ b * 2 ^ N) ≤
      Pblk N θ b * (Pblk N θ b * 2 ^ N - 1) := fun b =>
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (mul_pos (Pblk_pos N h0 h1 b)
      (by positivity))) (Pblk_pos N h0 h1 b).le
  refine (sum_le_sum fun b _ => hle b).trans (le_of_eq ?_)
  have hsq : ∀ b : Fin N → Bool, Pblk N θ b * (Pblk N θ b * 2 ^ N - 1) =
      (c ^ 2 * 2 ^ N - c) + ((2 * c * θ + θ ^ 2) * 2 ^ N - θ) *
        (if b = (fun _ => false) then (1 : ℝ) else 0) := by
    intro b; unfold Pblk; rw [← hc]; split_ifs <;> ring
  simp only [hsq, sum_add_distrib, ← mul_sum, sum_ind_zero, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rw [hc]
  linear_combination ((1 - θ) ^ 2 * (2 ^ N * (2 : ℝ)⁻¹ ^ N + 1) - (1 - θ) + 2 * θ * (1 - θ)) * h2

theorem KLU_QB (N : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    ∀ B : ℕ, KLU (QB N θ B) = B * KLU (Pblk N θ)
  | 0 => by
    rw [Nat.cast_zero, zero_mul]
    unfold KLU
    show ∑ _x : Fin 0 → Bool, (1 : ℝ) * Real.log (1 * 2 ^ 0) = 0
    simp
  | B + 1 => by
    have ih := KLU_QB N h0 h1 B
    unfold KLU at ih ⊢
    rw [sum_Lb_succ]
    have e : ∀ (X : Fin (Lb N B) → Bool) (b : Fin N → Bool),
        QB N θ (B + 1) (Fin.append X b) *
          Real.log (QB N θ (B + 1) (Fin.append X b) * 2 ^ (Lb N (B + 1))) =
        Pblk N θ b * (QB N θ B X * Real.log (QB N θ B X * 2 ^ Lb N B)) +
          QB N θ B X * (Pblk N θ b * Real.log (Pblk N θ b * 2 ^ N)) := by
      intro X b
      have hq := QB_pos N h0 h1 B X
      have hb := Pblk_pos N h0 h1 b
      rw [QB_succ, show Lb N (B + 1) = Lb N B + N from rfl, pow_add,
        show QB N θ B X * Pblk N θ b * (2 ^ Lb N B * 2 ^ N) =
          (QB N θ B X * 2 ^ Lb N B) * (Pblk N θ b * 2 ^ N) by ring,
        Real.log_mul (by positivity) (by positivity)]
      ring
    simp only [e, sum_add_distrib, ← mul_sum, ← sum_mul, sum_Pblk, sum_QB, one_mul, mul_one]
    rw [ih]; push_cast; ring

/-! ### Mutual information. -/

/-- Probability laws on `{0,1}^n`. -/
def IsProb {n : ℕ} (P : (Fin n → Bool) → ℝ) : Prop := (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- `max_{P_{X^n}} I(X^n; Y)` (bits). -/
def Imax (p : ℝ) (n : ℕ) : ℝ := ⨆ P : {P : (Fin n → Bool) → ℝ // IsProb P}, MI p P.1

theorem sum_jw (hp : 0 < p) (hp1 : p < 1) {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP : IsProb P) :
    ∑ ω, jw p P ω = 1 := by
  unfold jw; rw [Fintype.sum_prod_type]; simp_rw [← mul_sum, sum_hw, mul_one]; exact hP.2

theorem ent_nonneg_prob {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ : ∀ ω, 0 ≤ μ ω)
    (h1 : ∑ ω, μ ω = 1) {α : Type*} (F : Ω → α) : 0 ≤ ent μ F := by
  unfold ent; rw [neg_nonneg]
  refine sum_nonpos fun ω _ => mul_nonpos_of_nonneg_of_nonpos (hμ ω)
    (Real.log_nonpos (mass_nonneg hμ F ω) ?_)
  calc mass μ F ω ≤ ∑ ω', μ ω' := by
        unfold mass
        exact sum_le_sum fun ω' _ => by split_ifs; exact le_rfl; exact hμ ω'
    _ = 1 := h1

/-- `I(X;Y) ≤ n` bits. -/
theorem MI_le (hp : 0 < p) (hp1 : p < 1) {n : ℕ} {P : (Fin n → Bool) → ℝ} (hP : IsProb P) :
    MI p P ≤ n := by
  unfold MI
  have hμ := jw_nonneg hp hp1 P hP.1
  have hY : ent (jw p P) Yv ≤ ent (jw p P) (fun ω => (ω.1, Yv ω)) :=
    ent_le_of_finer hμ (fun ω ω' h => congrArg Prod.snd h)
  have hX := ent_le_log_card hμ (sum_jw hp hp1 hP) (fun ω => ω.1)
    (univ : Finset (Fin n → Bool)) (fun _ => mem_univ _)
  rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hX
  push_cast at hX; rw [Real.log_pow] at hX
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith

theorem MI_le_Imax (hp : 0 < p) (hp1 : p < 1) {n : ℕ} {P : (Fin n → Bool) → ℝ}
    (hP : IsProb P) : MI p P ≤ Imax p n :=
  le_ciSup (f := fun Q : {P : (Fin n → Bool) → ℝ // IsProb P} => MI p Q.1)
    ⟨n, by rintro _ ⟨Q, rfl⟩; exact MI_le hp hp1 Q.2⟩ ⟨P, hP⟩

theorem QB_prob (N : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) (B : ℕ) : IsProb (QB N θ B) :=
  ⟨fun X => (QB_pos N h0 h1 B X).le, sum_QB N θ B⟩

/-- The rate bound for the block-mixture input (nats). -/
theorem MI_QB_ge (hp : 0 < p) (hp1 : p < 1) (M : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (B : ℕ) :
    (Lb (3 * M) B : ℝ) * (Real.log 2 - Real.binEntropy p + aLim p) +
      θ * B * ((3 * M : ℕ) * (p ^ 2 * (1 - p) ^ 4 / 144) - 2 * Kn p) - Kn p -
      B * (θ ^ 2 * (2 ^ (3 * M) - 1)) ≤ MI p (QB (3 * M) θ B) * Real.log 2 := by
  have hP := QB_prob (3 * M) h0 h1 B
  rw [info_identity hp hp1 _ hP.1 hP.2]
  have hS := ent_nonneg_prob (jw_nonneg hp hp1 _ hP.1) (sum_jw hp hp1 hP) Sv
  have hD := DY_le_KLU hp hp1 _ hP.1 hP.2
  rw [KLU_QB (3 * M) h0 h1 B] at hD
  have hK := KLU_Pblk_le (3 * M) h0 h1
  have hE := EHB_bound hp hp1 (3 * M) (p ^ 2 * (1 - p) ^ 4 / 144)
    (lemma5_avg hp hp1 M) h0 h1 B 0
  have hQ0 : ∑ X : Fin (Lb (3 * M) B) → Bool, ∑ U : Fin 0 → Bool,
      QB (3 * M) θ B X * (2 : ℝ)⁻¹ ^ 0 * HH p (Fin.append X U) = EHP p (QB (3 * M) θ B) := by
    unfold EHP
    refine sum_congr rfl fun X _ => ?_
    rw [Fintype.sum_eq_single (Fin.elim0 : Fin 0 → Bool)
      (fun U hU => absurd (funext fun i => i.elim0) hU), HH_append_nil]; ring
  rw [hQ0] at hE
  simp only [add_zero] at hE
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have := mul_le_mul_of_nonneg_left hK hB
  nlinarith

/-! ### The theorem. -/

/-- **Theorem 2.** Let `C` be the capacity, given by Dobrushin's formula
`C = lim_n (1/n) max I(X^n; Y)` (cited hypothesis `hDob`). For every positive multiple
`N = 3M` of three with `N δ(p) ≥ 2 K(p) + 1` (bits), `C - I_U(p) ≥ ln 2 / (4 N (2^N - 1))`. -/
theorem thm2 (hp : 0 < p) (hp1 : p < 1) (M : ℕ) (hM : 1 ≤ M)
    (hadm : 2 * (Kn p / Real.log 2) + 1 ≤
      (3 * M : ℕ) * (p ^ 2 * (1 - p) ^ 4 / (144 * Real.log 2)))
    (C : ℝ) (hDob : Tendsto (fun n : ℕ => Imax p n / n) atTop (𝓝 C)) :
    Real.log 2 / (4 * (3 * M : ℕ) * (2 ^ (3 * M) - 1)) ≤ C - IU p := by
  set N := 3 * M with hNdef
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN : (0 : ℝ) < N := by rw [hNdef]; push_cast; linarith
  have hN1 : 1 ≤ N := by omega
  have h2N : (1 : ℝ) < 2 ^ N := one_lt_pow₀ (by norm_num) (by omega)
  set E : ℝ := 2 ^ N - 1 with hE
  have hEpos : 0 < E := by linarith
  set θ : ℝ := Real.log 2 / (2 * E) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ < 1 := by
    have h8 : (8 : ℝ) ≤ 2 ^ N := by
      have : (2 : ℝ) ^ 3 ≤ 2 ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith
    rw [hθ, div_lt_one (by positivity)]
    have := Real.log_two_lt_d9; linarith
  set δ : ℝ := p ^ 2 * (1 - p) ^ 4 / 144 with hδ
  set K := Kn p with hKdef
  have hadm' : 2 * K + Real.log 2 ≤ N * δ := by
    have e1 : 2 * (K / Real.log 2) + 1 = (2 * K + Real.log 2) / Real.log 2 := by
      field_simp
    have e2 : (N : ℝ) * (p ^ 2 * (1 - p) ^ 4 / (144 * Real.log 2)) = N * δ / Real.log 2 := by
      rw [hδ]; field_simp <;> ring
    rw [e1, e2, div_le_div_iff_of_pos_right hL] at hadm
    exact hadm
  set gap : ℝ := Real.log 2 / (4 * N * E) with hgap
  -- the bracket
  have hbr : Real.log 2 ^ 2 / (4 * E) ≤ θ * (N * δ - 2 * K) - θ ^ 2 * E := by
    have h1 : θ * Real.log 2 ≤ θ * (N * δ - 2 * K) := mul_le_mul_of_nonneg_left (by linarith) hθ0
    have h2 : θ * Real.log 2 - θ ^ 2 * E = Real.log 2 ^ 2 / (4 * E) := by
      rw [hθ]; field_simp; ring
    linarith
  -- the lower bound along `n = N B`
  have hlow : ∀ B : ℕ, 1 ≤ B →
      IU p + gap - K / (Real.log 2 * N) / B ≤ Imax p (N * B) / ((N * B : ℕ) : ℝ) := by
    intro B hB
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    have hmi := MI_QB_ge hp hp1 M hθ0 hθ1 B
    rw [← hNdef, ← hE, ← hδ, ← hKdef] at hmi
    have himax := MI_le_Imax hp hp1 (QB_prob N hθ0 hθ1 B)
    have hLb : Imax p (Lb N B) = Imax p (N * B) := by rw [Lb_eq]
    rw [hLb] at himax
    have hLbr : (Lb N B : ℝ) = N * B := by rw [Lb_eq]; push_cast; ring
    rw [hLbr] at hmi
    have hn : (0 : ℝ) < ((N * B : ℕ) : ℝ) := by push_cast; positivity
    rw [le_div_iff₀ hn]
    have key : (IU p + gap - K / (Real.log 2 * N) / B) * ((N * B : ℕ) : ℝ) * Real.log 2 =
        (N * B) * (Real.log 2 - Real.binEntropy p + aLim p) + B * (Real.log 2 ^ 2 / (4 * E)) - K := by
      have hN' : (N : ℝ) ≠ 0 := hN.ne'
      have hB'' : (B : ℝ) ≠ 0 := hB'.ne'
      have hE' : E ≠ 0 := hEpos.ne'
      have hL' : Real.log 2 ≠ 0 := hL.ne'
      rw [hgap]; unfold IU; push_cast; field_simp
    have hmul := mul_le_mul_of_nonneg_left hbr hB'.le
    have : (IU p + gap - K / (Real.log 2 * N) / B) * ((N * B : ℕ) : ℝ) * Real.log 2 ≤
        Imax p (N * B) * Real.log 2 := by
      rw [key]
      have := mul_le_mul_of_nonneg_right himax hL.le
      nlinarith
    exact le_of_mul_le_mul_right this hL
  have hf : Tendsto (fun B : ℕ => Imax p (N * B) / ((N * B : ℕ) : ℝ)) atTop (𝓝 C) :=
    hDob.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun a ha =>
      le_trans ha (Nat.le_mul_of_pos_left a (by omega))⟩)
  have hg : Tendsto (fun B : ℕ => IU p + gap - K / (Real.log 2 * N) / B) atTop
      (𝓝 (IU p + gap - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [sub_zero] at hg
  have := le_of_tendsto_of_tendsto hg hf (eventually_atTop.2 ⟨1, hlow⟩)
  show gap ≤ C - IU p
  linarith

theorem exp_lt_one_of_neg' {x : ℝ} (hx : x < 0) : Real.exp x < 1 :=
  (Real.exp_lt_exp.2 hx).trans_eq Real.exp_zero

/-- `K(p) ≤ 3√5 r/(1-r)` with `r = e^{-p(1-p)/128}` (nats). -/
theorem Kn_le_major (hp : 0 < p) (hp1 : p < 1) :
    Kn p ≤ 3 * Real.sqrt 5 * Real.exp (-(p * (1 - p) / 128)) /
      (1 - Real.exp (-(p * (1 - p) / 128))) := by
  have hc : 0 < p * (1 - p) / 128 := by nlinarith
  set r := Real.exp (-(p * (1 - p) / 128)) with hr
  have hr1 : r < 1 := exp_lt_one_of_neg' (by linarith)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hterm : ∀ m : ℕ, aLim p - aa p (m + 1) ≤
      3 * Real.sqrt (5 * Real.exp (-((m + 1 : ℕ) * (p * (1 - p)) / 64))) := fun m =>
    (aLim_sub_aa_le hp hp1 (m := m + 1) (by omega)).trans (hbar_le_sqrt (by positivity))
  have hfun : (fun m : ℕ => 3 * Real.sqrt (5 * Real.exp (-((m + 1 : ℕ) * (p * (1 - p)) / 64)))) =
      fun m : ℕ => (3 * Real.sqrt 5 * r) * r ^ m := by
    funext m
    rw [Real.sqrt_mul (by norm_num), hr, ← Real.exp_nat_mul, show Real.sqrt (Real.exp
      (-((m + 1 : ℕ) * (p * (1 - p)) / 64))) = Real.exp (-((m + 1 : ℕ) * (p * (1 - p)) / 128)) by
      rw [Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_add]
      congr 1; ring]
    rw [mul_assoc, mul_assoc, ← Real.exp_add]
    congr 3
    push_cast; ring
  have hsum := summable_major hp hp1
  rw [hfun] at hsum
  calc Kn p ≤ ∑' m : ℕ, (3 * Real.sqrt 5 * r) * r ^ m := by
        unfold Kn
        rw [← hfun]
        exact Summable.tsum_le_tsum hterm (summable_K hp hp1) (by rw [hfun]; exact hsum)
    _ = 3 * Real.sqrt 5 * r / (1 - r) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, div_eq_mul_inv]

/-- An admissible `N` exists for every `p`. -/
theorem exists_adm (hp : 0 < p) (hp1 : p < 1) {Kb δ : ℝ} (hKb : Kn p ≤ Kb) (hδ : 0 < δ)
    (hδp : δ ≤ p ^ 2 * (1 - p) ^ 4 / 144) :
    ∃ M : ℕ, 1 ≤ M ∧ 2 * (Kn p / Real.log 2) + 1 ≤
      (3 * M : ℕ) * (p ^ 2 * (1 - p) ^ 4 / (144 * Real.log 2)) := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK0 := Kn_nonneg hp hp1
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈(2 * Kb + Real.log 2) / (3 * δ)⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨M, by omega, ?_⟩
  have hM : (2 * Kb + Real.log 2) / (3 * δ) ≤ M := by
    have := Nat.le_ceil ((2 * Kb + Real.log 2) / (3 * δ))
    rw [hMdef]; push_cast; linarith
  rw [div_le_iff₀ (by positivity)] at hM
  have e1 : 2 * (Kn p / Real.log 2) + 1 = (2 * Kn p + Real.log 2) / Real.log 2 := by field_simp
  have e2 : ((3 * M : ℕ) : ℝ) * (p ^ 2 * (1 - p) ^ 4 / (144 * Real.log 2)) =
      (3 * M) * (p ^ 2 * (1 - p) ^ 4 / 144) / Real.log 2 := by push_cast; field_simp <;> ring
  rw [e1, e2, div_le_div_iff_of_pos_right hL]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith [mul_le_mul_of_nonneg_left hδp (by positivity : (0 : ℝ) ≤ 3 * M)]

/-- **Theorem 2**, qualitative form: fair i.i.d. input is strictly suboptimal at every `p`. -/
theorem thm2_pos (hp : 0 < p) (hp1 : p < 1) (C : ℝ)
    (hDob : Tendsto (fun n : ℕ => Imax p n / n) atTop (𝓝 C)) : IU p < C := by
  have hδ : 0 < p ^ 2 * (1 - p) ^ 4 / 144 := by
    have : 0 < 1 - p := by linarith
    positivity
  obtain ⟨M, hM, hadm⟩ := exists_adm hp hp1 le_rfl hδ le_rfl
  have := thm2 hp hp1 M hM hadm C hDob
  have hpos : 0 < Real.log 2 / (4 * (3 * M : ℕ) * (2 ^ (3 * M) - 1)) := by
    have h2 : (1 : ℝ) < 2 ^ (3 * M) := one_lt_pow₀ (by norm_num) (by omega)
    have : (0 : ℝ) < (3 * M : ℕ) := by exact_mod_cast (show 0 < 3 * M by omega)
    have := Real.log_pos one_lt_two
    apply div_pos this; apply mul_pos (by positivity); linarith
  linarith

/-- **Theorem 2**, uniformity: the gap is bounded below by a positive constant on every
compact subinterval of `(0,1)`. -/
theorem thm2_unif {p₁ p₂ : ℝ} (h1 : 0 < p₁) (h12 : p₁ ≤ p₂) (h2 : p₂ < 1) :
    ∃ c > 0, ∀ p ∈ Set.Icc p₁ p₂, ∀ C : ℝ,
      Tendsto (fun n : ℕ => Imax p n / n) atTop (𝓝 C) → c ≤ C - IU p := by
  set s : ℝ := min (p₁ * (1 - p₁)) (p₂ * (1 - p₂)) with hs
  have hs0 : 0 < s := lt_min (by nlinarith) (by nlinarith)
  set r0 : ℝ := Real.exp (-(s / 128)) with hr0
  have hr01 : r0 < 1 := exp_lt_one_of_neg' (by linarith)
  set Kb : ℝ := 3 * Real.sqrt 5 * r0 / (1 - r0) with hKb
  set δ : ℝ := p₁ ^ 2 * (1 - p₂) ^ 4 / 144 with hδ
  have hp₂ : 0 < 1 - p₂ := by linarith
  have hδ0 : 0 < δ := by positivity
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK0 : 0 ≤ Kb := by
    rw [hKb]; exact div_nonneg (by positivity) (by linarith)
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈(2 * Kb + Real.log 2) / (3 * δ)⌉₊ + 1 := ⟨_, rfl⟩
  have hM : 1 ≤ M := by omega
  have hMb : (2 * Kb + Real.log 2) / (3 * δ) ≤ M := by
    have := Nat.le_ceil ((2 * Kb + Real.log 2) / (3 * δ))
    rw [hMdef]; push_cast; linarith
  rw [div_le_iff₀ (by positivity)] at hMb
  refine ⟨Real.log 2 / (4 * (3 * M : ℕ) * (2 ^ (3 * M) - 1)), ?_, ?_⟩
  · have h2' : (1 : ℝ) < 2 ^ (3 * M) := one_lt_pow₀ (by norm_num) (by omega)
    have : (0 : ℝ) < (3 * M : ℕ) := by exact_mod_cast (show 0 < 3 * M by omega)
    apply div_pos hL; apply mul_pos (by positivity); linarith
  · rintro p ⟨hp1', hp2'⟩ C hDob
    have hp : 0 < p := lt_of_lt_of_le h1 hp1'
    have hp1 : p < 1 := lt_of_le_of_lt hp2' h2
    -- `p(1-p) ≥ s`
    have hpq : s ≤ p * (1 - p) := by
      by_cases hc : p + p₁ ≤ 1
      · have : 0 ≤ (p - p₁) * (1 - p - p₁) := mul_nonneg (by linarith) (by linarith)
        exact (min_le_left _ _).trans (by nlinarith)
      · have : 0 ≤ (p₂ - p) * (p + p₂ - 1) := mul_nonneg (by linarith) (by linarith)
        exact (min_le_right _ _).trans (by nlinarith)
    have hKn : Kn p ≤ Kb := by
      refine (Kn_le_major hp hp1).trans ?_
      have hr : Real.exp (-(p * (1 - p) / 128)) ≤ r0 :=
        Real.exp_le_exp.2 (by linarith)
      have hr' : 0 ≤ Real.exp (-(p * (1 - p) / 128)) := (Real.exp_pos _).le
      rw [hKb, div_le_div_iff₀ (by linarith) (by linarith)]
      have := Real.sqrt_nonneg 5
      nlinarith [mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt 5)]
    have hδp : δ ≤ p ^ 2 * (1 - p) ^ 4 / 144 := by
      have a1 : p₁ ^ 2 ≤ p ^ 2 := pow_le_pow_left₀ h1.le hp1' 2
      have a2 : (1 - p₂) ^ 4 ≤ (1 - p) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      rw [hδ]
      have : p₁ ^ 2 * (1 - p₂) ^ 4 ≤ p ^ 2 * (1 - p) ^ 4 :=
        mul_le_mul a1 a2 (by positivity) (by positivity)
      linarith
    have hadm : 2 * (Kn p / Real.log 2) + 1 ≤
        (3 * M : ℕ) * (p ^ 2 * (1 - p) ^ 4 / (144 * Real.log 2)) := by
      have e1 : 2 * (Kn p / Real.log 2) + 1 = (2 * Kn p + Real.log 2) / Real.log 2 := by
        field_simp
      have e2 : ((3 * M : ℕ) : ℝ) * (p ^ 2 * (1 - p) ^ 4 / (144 * Real.log 2)) =
          (3 * M) * (p ^ 2 * (1 - p) ^ 4 / 144) / Real.log 2 := by push_cast; field_simp <;> ring
      rw [e1, e2, div_le_div_iff_of_pos_right hL]
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith [mul_le_mul_of_nonneg_left hδp (by positivity : (0 : ℝ) ≤ 3 * M)]
    exact thm2 hp hp1 M hM hadm C hDob

end InfoTheory.PaperProofs.RandomInsertionIidSuboptimality
