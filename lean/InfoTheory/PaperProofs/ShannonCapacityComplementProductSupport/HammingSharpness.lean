import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.HammingJohnsonEmbedding
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ArbitraryDPsd
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ExplicitGaps
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Theorem 3(c): Direct Hamming-Space Sharpness via Cesàro Box Fixed Point (`thm:explicit-gaps` part c)

Implements Appendix C-A: constructs the compact box `∏ [l_i, u_i]`, verifies that the
affine Hamming dual map `f` maps the box into itself for all sufficiently large primes `p`,
applies `affine_box_fixed_point`, and deduces:
- `ln (minrank_{F_p}(H) * ϑ(Hᶜ)) ≤ (3^{2/3} + ε) T_3(q^k)` for `H = H(p^2 - 1, p^p, D_p)`.
- Random-embedding transfer to `G(k * q, k, p)` with the same `(3^{2/3} + ε) T_3(choose (k*q) k)`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known

/-! ## Appendix C-A: Hamming Dual Box Self-Map & Fixed Point -/

/-- The distances printed in Theorem 3(c) are precisely the positive
multiples of `p` less than `p²`. -/
theorem hamming_sharp_distance_set (p : ℕ) (hp : 0 < p) :
    modDistSet (p ^ 2 - 1) p = (Finset.Icc 1 (p - 1)).image (fun j => j * p) := by
  ext d
  constructor
  · intro hd
    obtain ⟨hd, hpd⟩ := Finset.mem_filter.mp hd
    obtain ⟨j, rfl⟩ := hpd
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
    have hj₁ : 1 ≤ j := by
      by_contra! hj
      have hj0 : j = 0 := by omega
      simp [hj0] at hd₁
    have hjp : j < p := by
      by_contra! hj
      have hmul : p * p ≤ p * j := Nat.mul_le_mul_left p hj
      rw [← sq] at hmul
      have hp2 : 0 < p ^ 2 := pow_pos hp _
      omega
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj₁, by omega⟩, Nat.mul_comm _ _⟩
  · intro hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
    have hmul : j * p < p * p := Nat.mul_lt_mul_of_pos_right (by omega) hp
    rw [← sq] at hmul
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hp, by omega⟩,
        ⟨j, Nat.mul_comm _ _⟩⟩

/-- Nested binomial inequality from Appendix C-A:
for `0 ≤ j < i`, `t_l = l * p`, `s_i = i * p - 1`, `C_l = choose (l * p - 1) (p - 1)`,
`choose (s_i) (t_j) ≤ C_i * ∏_{l ∈ Icc (j+1) (i-1)} (k * C_l)`. -/
lemma hamming_box_nested_choose (p k i j : ℕ) (hp : 2 ≤ p) (hji : j < i) (hik : i * p ≤ k + 1) :
    Nat.choose (i * p - 1) (j * p) ≤
      Nat.choose (i * p - 1) (p - 1) *
        ∏ l ∈ Finset.Icc (j + 1) (i - 1), (k * Nat.choose (l * p - 1) (p - 1)) := by
  -- Proof by induction on d = i - j ≥ 1
  induction hd : i - j generalizing i with
  | zero => omega
  | succ d ih =>
    rcases d with _ | d'
    · -- i = j + 1: choose ((j+1)p - 1) (j p) = choose ((j+1)p - 1) (p - 1)!
      have hi_eq : i = j + 1 := by omega
      subst hi_eq
      have hempty : Finset.Icc (j + 1) (j + 1 - 1) = ∅ := by ext x; simp
      rw [hempty, Finset.prod_empty, mul_one]
      have hsym : ((j + 1) * p - 1) - j * p = p - 1 := by rw [Nat.add_mul, one_mul]; omega
      rw [← hsym, Nat.choose_symm (by rw [Nat.add_mul, one_mul]; omega)]
    · -- i - j ≥ 2: use choose (s_i) (t_j) ≤ choose (s_i) (t_{i-1}) * choose (t_{i-1}) (t_j)
      -- Wait: choose n b ≤ choose n a * choose a b when b ≤ a ≤ n?
      -- Check: choose n a * choose a b = choose n b * choose (n - b) (a - b) ≥ choose n b! YES!
      have hi_mul : i * p = (i - 1) * p + p := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega]
        rw [Nat.add_mul, one_mul]
      have hsub_le : Nat.choose (i * p - 1) (j * p) ≤
          Nat.choose (i * p - 1) ((i - 1) * p) * Nat.choose ((i - 1) * p) (j * p) := by
        have hba : j * p ≤ (i - 1) * p := Nat.mul_le_mul_right p (by omega)
        have han : (i - 1) * p ≤ i * p - 1 := by omega
        have hid := Nat.choose_mul (n := i * p - 1) hba
        have hpos : 1 ≤ Nat.choose (i * p - 1 - j * p) ((i - 1) * p - j * p) :=
          Nat.choose_pos (by omega)
        nlinarith
      have hsym1 : Nat.choose (i * p - 1) ((i - 1) * p) = Nat.choose (i * p - 1) (p - 1) := by
        have h1 : (i * p - 1) - (i - 1) * p = p - 1 := by omega
        rw [← h1, Nat.choose_symm (by omega)]
      -- Also choose ((i - 1) * p) (j * p) ≤ k * choose ((i - 1) * p - 1) (j * p)
      have hstep_up : Nat.choose ((i - 1) * p) (j * p) ≤ k * Nat.choose ((i - 1) * p - 1) (j * p) := by
        have h1 : (i - 1) * p = ((i - 1) * p - 1) + 1 := by
          have : 1 ≤ i - 1 := by omega
          have : 1 ≤ (i - 1) * p := by nlinarith
          omega
        have h2 : Nat.choose (((i - 1) * p - 1) + 1) (j * p) ≤
            (((i - 1) * p - 1) + 1) * Nat.choose ((i - 1) * p - 1) (j * p) :=
          choose_succ_le_mul ((i - 1) * p - 1) (j * p) (by
            have : j + 1 ≤ i - 1 := by omega
            have : (j + 1) * p ≤ (i - 1) * p := Nat.mul_le_mul_right p this
            rw [Nat.add_mul, one_mul] at this; omega)
        rw [← h1] at h2
        have hle_k : (i - 1) * p ≤ k := by
          have : i = (i - 1) + 1 := by omega
          rw [this, Nat.add_mul, one_mul] at hik; omega
        exact h2.trans (Nat.mul_le_mul_right _ hle_k)
      have hih := ih (i - 1) (by omega) (by
        have : (i - 1) * p ≤ i * p := Nat.mul_le_mul_right p (Nat.sub_le i 1)
        omega) (by omega)
      have hprod_split : ∏ l ∈ Finset.Icc (j + 1) (i - 1), (k * Nat.choose (l * p - 1) (p - 1)) =
          (k * Nat.choose ((i - 1) * p - 1) (p - 1)) *
            ∏ l ∈ Finset.Icc (j + 1) (i - 1 - 1), (k * Nat.choose (l * p - 1) (p - 1)) := by
        have hsp : Finset.Icc (j + 1) (i - 1) = insert (i - 1) (Finset.Icc (j + 1) (i - 1 - 1)) := by
          ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : i - 1 ∉ Finset.Icc (j + 1) (i - 1 - 1) := by simp; omega
        rw [hsp, Finset.prod_insert hnot]
      rw [hsym1] at hsub_le
      rw [hprod_split]
      calc Nat.choose (i * p - 1) (j * p)
          ≤ Nat.choose (i * p - 1) (p - 1) * Nat.choose ((i - 1) * p) (j * p) := hsub_le
        _ ≤ Nat.choose (i * p - 1) (p - 1) * (k * Nat.choose ((i - 1) * p - 1) (j * p)) :=
            Nat.mul_le_mul_left _ hstep_up
        _ ≤ Nat.choose (i * p - 1) (p - 1) * (k * (Nat.choose ((i - 1) * p - 1) (p - 1) *
              ∏ l ∈ Finset.Icc (j + 1) (i - 1 - 1), (k * Nat.choose (l * p - 1) (p - 1)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k hih)
        _ = Nat.choose (i * p - 1) (p - 1) * ((k * Nat.choose ((i - 1) * p - 1) (p - 1)) *
              ∏ l ∈ Finset.Icc (j + 1) (i - 1 - 1), (k * Nat.choose (l * p - 1) (p - 1))) := by ring

/-- The full Johnson layer costs at most `k` in the logarithm of complement theta. -/
theorem hamming_johnson_log_theta_transfer (hLovasz : LovaszComplementBounds)
    (k q : ℕ) (D : Finset ℕ) (hk : 1 ≤ k) (hq : 2 ≤ q) :
    Real.log (lovaszTheta (johnsonGraph (k * q) k D)ᶜ) ≤
      (k : ℝ) + Real.log (lovaszTheta (hammingGraph k q D)ᶜ) := by
  have hkq : k ≤ k * q := Nat.le_mul_of_pos_right k (by omega)
  let : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  let : Nonempty (JohnsonVertex (k * q) k) :=
    Fintype.card_pos_iff.mp (by rw [card_johnsonVertex]; exact Nat.choose_pos hkq)
  have hHpos : 0 < lovaszTheta (hammingGraph k q D)ᶜ :=
    lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber _) (indepNumber_le_lovaszTheta _)
  have hJpos : 0 < lovaszTheta (johnsonGraph (k * q) k D)ᶜ :=
    lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber _) (indepNumber_le_lovaszTheta _)
  have hfactor : (Nat.choose (k * q) k : ℝ) / ((q : ℝ) ^ k) ≤ Real.exp (k : ℝ) := by
    have hchoose := choose_le_exp_mul_div_pow (k * q) k hk hkq
    have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : Real.exp 1 * ((k * q : ℕ) : ℝ) / (k : ℝ) = Real.exp 1 * (q : ℝ) := by
      push_cast
      field_simp [hkpos]
    rw [heq, mul_pow, ← Real.exp_nat_mul, mul_one] at hchoose
    exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) k)).2 hchoose
  have htheta := (random_embedding_transfer hLovasz k q D hq).trans
    (mul_le_mul_of_nonneg_right hfactor hHpos.le)
  have hlog := Real.log_le_log hJpos htheta
  rwa [Real.log_mul (Real.exp_pos _).ne' hHpos.ne', Real.log_exp] at hlog

set_option maxHeartbeats 3200000 in
/-- **Theorem 3(c) (`thm:explicit-gaps` part c)**: Direct Hamming-space sharpness via
Cesàro box fixed point, plus `S_r`-random-embedding transfer to `G(k * q, k, p)`. -/
theorem explicit_gap_hamming
    (hSDP : HammingSchemeSDP) (hLovasz : LovaszComplementBounds) (hHA : HaemersAlonBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ p : ℕ, [Fact (Nat.Prime p)] → p₀ ≤ p →
      let k := p ^ 2 - 1
      let q := p ^ p
      let D := modDistSet k p
      let H := hammingGraph k q D
      let G := modIntGraph (k * q) k p
      Real.log ((minrank (ZMod p) H : ℝ) * lovaszTheta Hᶜ) ≤
        ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 (q ^ k) ∧
      Real.log ((minrank (ZMod p) G : ℝ) * lovaszTheta Gᶜ) ≤
        ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 (Nat.choose (k * q) k) := by
  intro ε hε
  -- For all sufficiently large p:
  -- 1. p ≥ 20, k = p^2 - 1 ≥ 3, Q = p^p - 1 ≥ k^4 (since p^p ≥ p^8 for p ≥ 8)
  -- 2. Upper tail in box self-map: (256 * k)^p * (16 * k^(2p) / Q^(p - 1)) ≤ 1 / 2
  --    (since Q^(p-1) ≈ p^(p^2 - p), while k^(2p) ≈ p^(4p) and (256 k)^p ≈ (256 p^2)^p!)
  -- 3. Asymptotic log bound: (ln minrank + ln ϑ(Hᶜ)) / T3(q^k) ≤ 3^(2/3) + ε!
  have hev : ∀ᶠ p : ℕ in Filter.atTop,
      20 ≤ p ∧
      -- Box upper tail condition: (256 * p^2)^p * (16 * (p^2)^(2*p)) ≤ ((p^p : ℝ) - 1)^(p - 1) / (4 * p)
      (256 * (p : ℝ) ^ 2) ^ p * (16 * ((p : ℝ) ^ 2) ^ (2 * p)) ≤ ((p : ℝ) ^ p - 1) ^ (p - 1) / (4 * (p : ℝ)) ∧
      -- Asymptotic ratio bound for Hamming and Johnson:
      (3 * (p : ℝ) ^ 2 * Real.log (p : ℝ) + 20 * (p : ℝ) ^ 2) ≤
        ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) *
          (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) *
          (Real.log (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ))) ^ ((1 : ℝ) / 3) := by
    have h1 := Filter.eventually_ge_atTop 20
    have h2 : ∀ᶠ p : ℕ in Filter.atTop,
        (256 * (p : ℝ) ^ 2) ^ p * (16 * ((p : ℝ) ^ 2) ^ (2 * p)) ≤ ((p : ℝ) ^ p - 1) ^ (p - 1) / (4 * (p : ℝ)) := by
      -- For p ≥ 20: LHS ≤ (p^4)^p * (p^2) * p^(4p) = p^(8p + 2),
      -- while RHS ≥ (p^p / 2)^(p - 1) / 4 = p^(p^2 - p) / 2^(p + 1) ≥ p^(p^2 - 2p) ≥ p^(18 p) > p^(8p + 2)!
      filter_upwards [Filter.eventually_ge_atTop 20] with p hp
      have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp
      have hp_pos : (0 : ℝ) < p := by linarith
      have h256 : 256 * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 4 := by
        have hp2 : (256 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hpR]
        calc 256 * (p : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)
          _ = (p : ℝ) ^ 4 := by ring
      have h16 : (16 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
      have hLHS : (256 * (p : ℝ) ^ 2) ^ p * (16 * ((p : ℝ) ^ 2) ^ (2 * p)) ≤ (p : ℝ) ^ (8 * p + 2) := by
        have ha : (256 * (p : ℝ) ^ 2) ^ p ≤ ((p : ℝ) ^ 4) ^ p := pow_le_pow_left₀ (by positivity) h256 p
        have hb : 16 * ((p : ℝ) ^ 2) ^ (2 * p) ≤ (p : ℝ) ^ 2 * ((p : ℝ) ^ 2) ^ (2 * p) :=
          mul_le_mul_of_nonneg_right h16 (by positivity)
        calc (256 * (p : ℝ) ^ 2) ^ p * (16 * ((p : ℝ) ^ 2) ^ (2 * p))
            ≤ ((p : ℝ) ^ 4) ^ p * ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2) ^ (2 * p)) :=
              mul_le_mul ha hb (by positivity) (by positivity)
          _ = (p : ℝ) ^ (4 * p) * ((p : ℝ) ^ 2 * (p : ℝ) ^ (4 * p)) := by rw [← pow_mul, ← pow_mul]; ring_nf
          _ = (p : ℝ) ^ (8 * p + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hhalf : (p : ℝ) ^ p / 2 ≤ (p : ℝ) ^ p - 1 := by
        have h1' : (2 : ℝ) ≤ (p : ℝ) ^ p := by
          calc (2 : ℝ) ≤ (p : ℝ) := by linarith
            _ = (p : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℝ) ^ p := pow_le_pow_right₀ (by linarith) (by omega)
        linarith
      have hRHS : (p : ℝ) ^ (8 * p + 2) ≤ ((p : ℝ) ^ p - 1) ^ (p - 1) / (4 * (p : ℝ)) := by
        have h1' : ((p : ℝ) ^ p / 2) ^ (p - 1) / (4 * (p : ℝ)) ≤ ((p : ℝ) ^ p - 1) ^ (p - 1) / (4 * (p : ℝ)) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf _) (by positivity)
        refine le_trans ?_ h1'
        rw [div_pow, div_div, le_div_iff₀ (by positivity)]
        have h2pow : (2 : ℝ) ^ (p - 1) * (4 * (p : ℝ)) ≤ (p : ℝ) ^ (p + 2) := by
          have ha : (2 : ℝ) ^ (p - 1) ≤ (p : ℝ) ^ (p - 1) := pow_le_pow_left₀ (by norm_num) (by linarith) _
          have hb : (4 * (p : ℝ)) ≤ (p : ℝ) ^ 3 := by nlinarith
          calc (2 : ℝ) ^ (p - 1) * (4 * (p : ℝ))
              ≤ (p : ℝ) ^ (p - 1) * (p : ℝ) ^ 3 := mul_le_mul ha hb (by positivity) (by positivity)
            _ = (p : ℝ) ^ (p + 2) := by rw [← pow_add]; congr 1; omega
        calc (p : ℝ) ^ (8 * p + 2) * ((2 : ℝ) ^ (p - 1) * (4 * (p : ℝ)))
            ≤ (p : ℝ) ^ (8 * p + 2) * (p : ℝ) ^ (p + 2) := mul_le_mul_of_nonneg_left h2pow (by positivity)
          _ = (p : ℝ) ^ (9 * p + 4) := by rw [← pow_add]; congr 1; omega
          _ ≤ (p : ℝ) ^ (p * (p - 1)) := pow_le_pow_right₀ (by linarith) (by
              have hsub : p * (p - 1) = p * p - p := by rw [Nat.mul_sub, mul_one]
              have hle : 9 * p + 4 + p ≤ p * p := by nlinarith only [hp]
              omega)
          _ = ((p : ℝ) ^ p) ^ (p - 1) := pow_mul (p : ℝ) p (p - 1)
      exact hLHS.trans hRHS
    have h3 : ∀ᶠ p : ℕ in Filter.atTop,
        (3 * (p : ℝ) ^ 2 * Real.log (p : ℝ) + 20 * (p : ℝ) ^ 2) ≤
          ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) *
            (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) *
            (Real.log (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ))) ^ ((1 : ℝ) / 3) := by
      -- Divide both sides by p^2 * log p:
      -- LHS / (p^2 * log p) = 3 + 20 / log p → 3
      -- RHS / (p^2 * log p) = (3^(2/3) + ε) * (1 - 1/p^2)^(2/3) * ((3 log p + log(1 - 1/p^2) + log log p) / log p)^(1/3)
      --   → (3^(2/3) + ε) * 3^(1/3) = 3 + ε * 3^(1/3) > 3!
      have hlim_L : Filter.Tendsto (fun p : ℕ => (3 : ℝ) + 20 / Real.log (p : ℝ)) Filter.atTop (nhds 3) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
      have hlim_R : Filter.Tendsto
          (fun p : ℕ => ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) *
            (1 - 1 / (p : ℝ) ^ 2) ^ ((2 : ℝ) / 3) *
            (3 * (1 - 1 / Real.log (p : ℝ))) ^ ((1 : ℝ) / 3))
          Filter.atTop (nhds (((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * (3 : ℝ) ^ ((1 : ℝ) / 3))) := by
        have h1' : Filter.Tendsto (fun p : ℕ => 1 - 1 / (p : ℝ) ^ 2) Filter.atTop (nhds 1) := by
          have hpow : Filter.Tendsto (fun p : ℕ => (p : ℝ) ^ 2) Filter.atTop Filter.atTop :=
            (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpow)
        have h2' : Filter.Tendsto (fun p : ℕ => 3 * (1 - 1 / Real.log (p : ℝ))) Filter.atTop (nhds 3) := by
          have hsub : Filter.Tendsto (fun p : ℕ => 1 - 1 / Real.log (p : ℝ)) Filter.atTop (nhds 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
          simpa using hsub.const_mul (3 : ℝ)
        have hA := h1'.rpow_const (p := (2 : ℝ) / 3) (Or.inl (by norm_num : (1 : ℝ) ≠ 0))
        have hB := h2'.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by norm_num : (3 : ℝ) ≠ 0))
        simpa [Real.one_rpow] using (hA.const_mul ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε)).mul hB
      have hgt : (3 : ℝ) < ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * (3 : ℝ) ^ ((1 : ℝ) / 3) := by
        have h3eq : (3 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 3) = 3 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; norm_num
        have hpos3 : 0 < (3 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
        nlinarith
      filter_upwards [(hlim_R.sub hlim_L).eventually (lt_mem_nhds (by linarith : (0 : ℝ) < _)),
        Filter.eventually_ge_atTop 20] with p hp_lt hp20
      have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp20
      have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
      have hlogp_gt1 : 1 < Real.log (p : ℝ) := by
        have : Real.exp 1 < (p : ℝ) := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (p : ℝ) := Real.log_lt_log (Real.exp_pos 1) this
      have hfac_eq : ((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ) =
          (1 - 1 / (p : ℝ) ^ 2) * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) := by
        rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2)]; push_cast
        field_simp [(by linarith : (p : ℝ) ≠ 0)]
      have hlog_ge : 3 * (1 - 1 / Real.log (p : ℝ)) * Real.log (p : ℝ) ≤
          Real.log (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ)) := by
        have h1' : (p : ℝ) ^ 3 / 2 ≤ ((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ) := by
          rw [hfac_eq]
          have hsub : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) ^ 2 := by
            have : 1 / (p : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hpR]
            linarith
          calc (p : ℝ) ^ 3 / 2 = (1 / 2 : ℝ) * ((p : ℝ) ^ 3 * 1) := by ring
            _ ≤ (1 - 1 / (p : ℝ) ^ 2) * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) :=
                mul_le_mul hsub (mul_le_mul_of_nonneg_left hlogp_gt1.le (by positivity)) (by positivity) (by linarith only [hsub])
        have h2' := Real.log_le_log (by positivity) h1'
        rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at h2'
        push_cast at h2'
        have hln2 : Real.log 2 ≤ 3 := by have := Real.log_two_lt_d9; linarith
        have h3' : 3 * (1 - 1 / Real.log (p : ℝ)) * Real.log (p : ℝ) = 3 * Real.log (p : ℝ) - 3 := by
          field_simp [hlogp_pos.ne']
        linarith only [h2', hln2, h3']
      have hmul_pos : 0 < (p : ℝ) ^ 2 * Real.log (p : ℝ) := by positivity
      have hLHS_eq : 3 * (p : ℝ) ^ 2 * Real.log (p : ℝ) + 20 * (p : ℝ) ^ 2 =
          (3 + 20 / Real.log (p : ℝ)) * ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
        field_simp [hlogp_pos.ne']
      rw [hLHS_eq]
      have hstep1 : (3 + 20 / Real.log (p : ℝ)) * ((p : ℝ) ^ 2 * Real.log (p : ℝ)) ≤
          (((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * (1 - 1 / (p : ℝ) ^ 2) ^ ((2 : ℝ) / 3) *
            (3 * (1 - 1 / Real.log (p : ℝ))) ^ ((1 : ℝ) / 3)) * ((p : ℝ) ^ 2 * Real.log (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hmul_pos.le
      refine hstep1.trans ?_
      have hpow_p : ((p : ℝ) ^ 3 * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) =
          (p : ℝ) ^ 2 * Real.log (p : ℝ) := by
        rw [Real.mul_rpow (by positivity) hlogp_pos.le, ← Real.rpow_natCast (p : ℝ) 3,
          ← Real.rpow_mul (by linarith), mul_assoc, ← Real.rpow_add hlogp_pos]
        norm_num
      have hR1 : (1 - 1 / (p : ℝ) ^ 2) ^ ((2 : ℝ) / 3) * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) =
          (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) := by
        have hp2_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hpR]
        have hsub_nn : 0 ≤ 1 - 1 / (p : ℝ) ^ 2 := by
          have : 1 / (p : ℝ) ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hp2_ge1
          linarith only [this]
        rw [hfac_eq, ← Real.mul_rpow hsub_nn (by positivity)]
      have hR2 : (3 * (1 - 1 / Real.log (p : ℝ))) ^ ((1 : ℝ) / 3) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3) ≤
          (Real.log (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ))) ^ ((1 : ℝ) / 3) := by
        rw [← Real.mul_rpow (by
          have : 1 / Real.log (p : ℝ) ≤ 1 := by rw [div_le_one hlogp_pos]; linarith
          linarith) hlogp_pos.le]
        exact Real.rpow_le_rpow (by
          have : 1 / Real.log (p : ℝ) ≤ 1 := by rw [div_le_one hlogp_pos]; linarith
          nlinarith) hlog_ge (by norm_num)
      calc (((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * (1 - 1 / (p : ℝ) ^ 2) ^ ((2 : ℝ) / 3) *
              (3 * (1 - 1 / Real.log (p : ℝ))) ^ ((1 : ℝ) / 3)) * ((p : ℝ) ^ 2 * Real.log (p : ℝ))
          = ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) *
              ((1 - 1 / (p : ℝ) ^ 2) ^ ((2 : ℝ) / 3) * ((p : ℝ) ^ 3 * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3)) *
              ((3 * (1 - 1 / Real.log (p : ℝ))) ^ ((1 : ℝ) / 3) * (Real.log (p : ℝ)) ^ ((1 : ℝ) / 3)) := by
              rw [← hpow_p]; ring
        _ ≤ ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) *
              (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) *
              (Real.log (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ))) ^ ((1 : ℝ) / 3) := by
              rw [hR1]
              exact mul_le_mul_of_nonneg_left hR2 (by positivity)
    filter_upwards [h1, h2, h3] with p h1 h2 h3 using ⟨h1, h2, h3⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨p₀, hp₀⟩ := hev
  refine ⟨p₀, fun p _ hp => ?_⟩
  obtain ⟨hp20, htail_box, hasymp⟩ := hp₀ p hp
  set k := p ^ 2 - 1
  set q := p ^ p
  set Q : ℝ := (q : ℝ) - 1
  have hk3 : 3 ≤ k := by
    dsimp only [k]
    have : 20 ≤ p ^ 2 := by rw [sq]; exact le_trans hp20 (Nat.le_mul_of_pos_left p (by omega))
    omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hq2 : 2 ≤ q := by
    have : 2 ≤ p := by omega
    calc 2 ≤ p := this
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ p := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ_ge_k4 : (k : ℝ) ^ 4 ≤ Q := by
    have hk_le_p2 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
    have hp8 : (p : ℝ) ^ 8 + 1 ≤ (p : ℝ) ^ p := by
      have hp9 : (p : ℝ) ^ 9 ≤ (p : ℝ) ^ p := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
      have hp20R : (20 : ℝ) ≤ p := by exact_mod_cast hp20
      have h1 : (p : ℝ) ^ 8 + 1 ≤ (p : ℝ) ^ 9 := by
        have h8_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ 8 := one_le_pow₀ (by linarith only [hp20R])
        rw [pow_succ]; nlinarith only [h8_ge1, hp20R]
      exact h1.trans hp9
    have hk4 : (k : ℝ) ^ 4 ≤ (p : ℝ) ^ 8 := by
      calc (k : ℝ) ^ 4 ≤ ((p : ℝ) ^ 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_p2 4
        _ = (p : ℝ) ^ 8 := by rw [← pow_mul]
    dsimp only [Q, q]; push_cast; linarith
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by positivity) hQ_ge_k4
  -- Construct box [l_i, u_i] for i : Fin (p - 1) (representing 1-indexed i + 1 ∈ {1, ..., p - 1})
  let C_val : ℕ → ℝ := fun idx => (Nat.choose (idx * p - 1) (p - 1) : ℝ)
  let P_val : ℕ → ℝ := fun idx => ∏ l ∈ Finset.Icc 1 idx, C_val l
  let l_val : ℕ → ℝ := fun idx => (Q / (16 * (k : ℝ))) ^ idx * P_val idx
  let u_val : ℕ → ℝ := fun idx => (16 * Q) ^ idx * P_val idx
  have hP_pos : ∀ idx, idx ≤ p - 1 → 0 < P_val idx := fun idx hidx =>
    Finset.prod_pos fun l hl => Nat.cast_pos.mpr (Nat.choose_pos (by
      have hl' := Finset.mem_Icc.mp hl
      have : p ≤ l * p := Nat.le_mul_of_pos_left p hl'.1
      omega))
  have hlu : ∀ i : Fin (p - 1), l_val (i.1 + 1) ≤ u_val (i.1 + 1) := fun i => by
    dsimp only [l_val, u_val]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (hP_pos _ (by omega)).le
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hk1R, hQ_pos]
  -- Define affine map f(γ) = M *ᵥ γ + b on Fin (p - 1) → ℝ
  let M : Matrix (Fin (p - 1)) (Fin (p - 1)) ℝ := fun i j =>
    if i = j then 0
    else hammingEig k Q ((j.1 + 1) * p) ((i.1 + 1) * p - 1) /
         (-hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1))
  let b : Fin (p - 1) → ℝ := fun i =>
    hammingEig k Q 0 ((i.1 + 1) * p - 1) /
      (-hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1))
  -- Verify f(B) ⊆ B (Appendix C-A)
  have hself : ∀ γ : Fin (p - 1) → ℝ,
      (∀ i, l_val (i.1 + 1) ≤ γ i ∧ γ i ≤ u_val (i.1 + 1)) →
      ∀ i, l_val (i.1 + 1) ≤ (M.mulVec γ + b) i ∧ (M.mulVec γ + b) i ≤ u_val (i.1 + 1) := by
    intro γ hγ i
    set si := (i.1 + 1) * p - 1
    have hsi_lt : si < k := by
      dsimp only [si, k]
      have : (i.1 + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      have hp_le_sq : p ≤ p * p := Nat.le_mul_of_pos_left p (by omega)
      have : (p - 1) * p + p = p ^ 2 := by rw [Nat.sub_mul, one_mul, sq]; omega
      omega
    have hsi1 : si + 1 = (i.1 + 1) * p := by
      dsimp only [si]; have : 1 ≤ (i.1 + 1) * p := Nat.mul_pos (by omega) (by omega); omega
    have hdiag := hammingEig_diag k si Q hk3 hQ_ge_k4 hsi_lt
    rw [hsi1] at hdiag
    have hden_pos : 0 < -hammingEig k Q ((i.1 + 1) * p) si := lt_of_lt_of_le (by positivity) hdiag.1
    -- Numerator = F_0(si) + ∑_{j ≠ i} γ j * F_{t_{j+1}}(si)
    let num : ℝ := hammingEig k Q 0 si +
      ∑ j : Fin (p - 1), if j = i then 0 else γ j * hammingEig k Q ((j.1 + 1) * p) si
    have hval_eq : (M.mulVec γ + b) i = num / (-hammingEig k Q ((i.1 + 1) * p) si) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, M, b, num]
      rw [add_div, add_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hji : i = j
      · subst hji; simp
      · have hj' : j ≠ i := Ne.symm hji
        simp [hji, hj']; ring
    rw [hval_eq]
    -- Split num into lower indices (0 and j < i) and upper indices (j > i)
    let S_lo : ℝ := hammingEig k Q 0 si +
      ∑ j : Fin (p - 1), if j.1 < i.1 then γ j * hammingEig k Q ((j.1 + 1) * p) si else 0
    let S_hi : ℝ := ∑ j : Fin (p - 1), if i.1 < j.1 then γ j * hammingEig k Q ((j.1 + 1) * p) si else 0
    have hnum_split : num = S_lo + S_hi := by
      dsimp only [num, S_lo, S_hi]
      rw [add_assoc]; congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hlt
        simp [hne, hlt, show ¬ i.1 < j.1 by omega]
      · have : j = i := Fin.ext heq; subst this; simp
      · have hne : j ≠ i := fun h => by subst h; exact lt_irrefl _ hgt
        simp [hne, hgt, show ¬ j.1 < i.1 by omega]
    -- Lower bound on S_lo: ≥ (8 * k / Q) * l_val (i.1 + 1)
    have hSlo_ge : (8 * (k : ℝ) / Q) * l_val (i.1 + 1) ≤ S_lo := by
      have h0_nn : 0 ≤ hammingEig k Q 0 si :=
        le_trans (by positivity) (hammingEig_sub k 0 si Q hk3 hQ_ge_k4 (Nat.zero_le _) hsi_lt.le).1
      have hterm_nn : ∀ j : Fin (p - 1), 0 ≤ if j.1 < i.1 then γ j * hammingEig k Q ((j.1 + 1) * p) si else 0 := by
        intro j; split_ifs with hlt
        · have hle : (j.1 + 1) * p ≤ si := by
            dsimp only [si]
            have h2 : (j.1 + 1) + 1 ≤ i.1 + 1 := by omega
            have h3 : ((j.1 + 1) + 1) * p ≤ (i.1 + 1) * p := Nat.mul_le_mul_right p h2
            rw [Nat.add_mul, one_mul] at h3; omega
          have hF := (hammingEig_sub k ((j.1 + 1) * p) si Q hk3 hQ_ge_k4 hle hsi_lt.le).1
          have hγ_nn : 0 ≤ γ j := le_trans (by dsimp only [l_val]; exact mul_nonneg (by positivity) (hP_pos _ (by omega)).le) (hγ j).1
          exact mul_nonneg hγ_nn (le_trans (by positivity) hF)
        · exact le_rfl
      have hP_step : P_val (i.1 + 1) = C_val (i.1 + 1) * P_val i.1 := by
        dsimp only [P_val]
        have hsp : Finset.Icc 1 (i.1 + 1) = insert (i.1 + 1) (Finset.Icc 1 i.1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : i.1 + 1 ∉ Finset.Icc 1 i.1 := by simp
        rw [hsp, Finset.prod_insert hnot]
      have hl_step : (8 * (k : ℝ) / Q) * l_val (i.1 + 1) = (1 / 2 : ℝ) * C_val (i.1 + 1) * l_val i.1 := by
        dsimp only [l_val]; rw [hP_step, pow_succ]
        field_simp [hQ_pos.ne', hk_pos.ne']; ring
      rw [hl_step]
      by_cases hi0 : i.1 = 0
      · -- Keep j = 0 term (F_0(si) = 1 ≥ 1/2 = (1/2) * C_1 * l_0 since C_1 = choose (p-1) (p-1) = 1, l_0 = 1)
        have hsum_nn : 0 ≤ ∑ j : Fin (p - 1), if j.1 < i.1 then γ j * hammingEig k Q ((j.1 + 1) * p) si else 0 :=
          Finset.sum_nonneg fun j _ => hterm_nn j
        have hF0 := (hammingEig_sub k 0 si Q hk3 hQ_ge_k4 (Nat.zero_le _) hsi_lt.le).1
        have hC1 : C_val (i.1 + 1) = 1 := by dsimp only [C_val]; rw [hi0]; simp
        have hl0 : l_val i.1 = 1 := by dsimp only [l_val, P_val]; rw [hi0]; simp
        rw [hC1, hl0]
        simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at hF0 ⊢
        dsimp only [S_lo]; linarith
      · -- Keep j = i - 1 term!
        let iprev : Fin (p - 1) := ⟨i.1 - 1, by omega⟩
        have hkeep : γ iprev * hammingEig k Q ((iprev.1 + 1) * p) si ≤ S_lo := by
          dsimp only [S_lo]
          have h1 : (if iprev.1 < i.1 then γ iprev * hammingEig k Q ((iprev.1 + 1) * p) si else 0) ≤
              ∑ j : Fin (p - 1), if j.1 < i.1 then γ j * hammingEig k Q ((j.1 + 1) * p) si else 0 :=
            Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ iprev)
          simp only [iprev, show i.1 - 1 < i.1 by omega, ↓reduceIte] at h1
          linarith
        have hle : (iprev.1 + 1) * p ≤ si := by
          dsimp only [iprev, si]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
          rw [Nat.add_mul, one_mul]; omega
        have hF := (hammingEig_sub k ((iprev.1 + 1) * p) si Q hk3 hQ_ge_k4 hle hsi_lt.le).1
        have hsym : Nat.choose si ((iprev.1 + 1) * p) = Nat.choose ((i.1 + 1) * p - 1) (p - 1) := by
          dsimp only [iprev, si]; rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)]
          exact Nat.choose_symm_of_eq_add (by rw [Nat.add_mul, one_mul]; omega)
        rw [hsym] at hF
        have hγ_lo : l_val i.1 ≤ γ iprev := by
          have := (hγ iprev).1; dsimp only [iprev] at this; rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)] at this
        have hγ_nn : 0 ≤ l_val i.1 := mul_nonneg (by positivity) (hP_pos _ (by omega)).le
        calc (1 / 2 : ℝ) * C_val (i.1 + 1) * l_val i.1
            = l_val i.1 * ((1 / 2) * (Nat.choose ((i.1 + 1) * p - 1) (p - 1) : ℝ)) := by dsimp only [C_val]; ring
          _ ≤ γ iprev * hammingEig k Q ((iprev.1 + 1) * p) si := mul_le_mul hγ_lo hF (by positivity) (hγ_nn.trans hγ_lo)
          _ ≤ S_lo := hkeep
    -- Upper bound on S_lo: ≤ u_val (i.1 + 1) / (4 * Q)
    have hSlo_le : S_lo ≤ u_val (i.1 + 1) / (4 * Q) := by
      -- For every 0 ≤ j < i + 1 (where j = 0 is the constant term), u_val j * choose si (j * p) ≤ C_{i+1} * u_val i * (k / (16 * Q))^(i - j)
      have hP_step : P_val (i.1 + 1) = C_val (i.1 + 1) * P_val i.1 := by
        dsimp only [P_val]
        have hsp : Finset.Icc 1 (i.1 + 1) = insert (i.1 + 1) (Finset.Icc 1 i.1) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.prod_insert (by simp)]
      have hterm_le : ∀ idx : ℕ, idx ≤ i.1 →
          u_val idx * (Nat.choose si (idx * p) : ℝ) ≤
            C_val (i.1 + 1) * u_val i.1 * ((k : ℝ) / (16 * Q)) ^ (i.1 - idx) := by
        intro idx hidx
        have hnest := hamming_box_nested_choose p k (i.1 + 1) idx (by omega) (by omega)
          (by dsimp only [k]; have : (i.1 + 1) * p ≤ p * p := Nat.mul_le_mul_right p (by omega); rw [sq]; omega)
        have hnestR : (Nat.choose si (idx * p) : ℝ) ≤
            C_val (i.1 + 1) * (k : ℝ) ^ (i.1 - idx) *
              ∏ l ∈ Finset.Icc (idx + 1) i.1, C_val l := by
          have h1 := Nat.cast_le (α := ℝ).mpr hnest
          have hcard : (Finset.Icc (idx + 1) i.1).card = i.1 - idx := by rw [Nat.card_Icc]; omega
          simp only [Nat.cast_mul, Nat.cast_prod, Nat.add_sub_cancel] at h1
          rw [Finset.prod_mul_distrib, Finset.prod_const, hcard] at h1
          dsimp only [si, C_val]; linarith
        have hP_split : P_val i.1 = P_val idx * ∏ l ∈ Finset.Icc (idx + 1) i.1, C_val l := by
          dsimp only [P_val]
          have hsp : Finset.Icc 1 i.1 = Finset.Icc 1 idx ∪ Finset.Icc (idx + 1) i.1 := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc 1 idx) (Finset.Icc (idx + 1) i.1) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hsp, Finset.prod_union hdisj]
        have hu_split : u_val i.1 = u_val idx * (16 * Q) ^ (i.1 - idx) *
            ∏ l ∈ Finset.Icc (idx + 1) i.1, C_val l := by
          dsimp only [u_val]; rw [hP_split]
          have hpow : (16 * Q) ^ i.1 = (16 * Q) ^ idx * (16 * Q) ^ (i.1 - idx) := by
            rw [← pow_add, Nat.add_sub_of_le hidx]
          rw [hpow]; ring
        have hu_nn : 0 ≤ u_val idx := mul_nonneg (by positivity) (hP_pos _ (by omega)).le
        calc u_val idx * (Nat.choose si (idx * p) : ℝ)
            ≤ u_val idx * (C_val (i.1 + 1) * (k : ℝ) ^ (i.1 - idx) *
                ∏ l ∈ Finset.Icc (idx + 1) i.1, C_val l) := mul_le_mul_of_nonneg_left hnestR hu_nn
          _ = C_val (i.1 + 1) * (u_val idx * (16 * Q) ^ (i.1 - idx) *
                ∏ l ∈ Finset.Icc (idx + 1) i.1, C_val l) * ((k : ℝ) / (16 * Q)) ^ (i.1 - idx) := by
              rw [div_pow]; field_simp [(pow_pos (by positivity : 0 < 16 * Q) _).ne']
          _ = C_val (i.1 + 1) * u_val i.1 * ((k : ℝ) / (16 * Q)) ^ (i.1 - idx) := by rw [← hu_split]
      -- Sum over idx ∈ range (i.1 + 1)
      have hSlo_sum : S_lo ≤ 2 * ∑ idx ∈ Finset.range (i.1 + 1), u_val idx * (Nat.choose si (idx * p) : ℝ) := by
        rw [Finset.sum_range_succ', mul_add]
        have hu0 : u_val 0 = 1 := by simp [u_val, P_val]
        rw [hu0, one_mul, zero_mul]
        dsimp only [S_lo]
        rw [add_comm (2 * _)]
        refine add_le_add ?_ ?_
        · have hF0 := (hammingEig_sub k 0 si Q hk3 hQ_ge_k4 (Nat.zero_le _) hsi_lt.le).2
          have hch_nn : (0 : ℝ) ≤ (Nat.choose si 0 : ℝ) := Nat.cast_nonneg _
          linarith only [hF0, hch_nn]
        · -- Reindex ∑ j : Fin (p-1), if j < i then ... as ∑ idx ∈ range i, ...
          rw [← Finset.sum_filter, Finset.mul_sum]
          have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (p - 1) => j.1 < i.1),
                γ j * hammingEig k Q ((j.1 + 1) * p) si ≤
              ∑ idx ∈ Finset.range i.1, 2 * (u_val (idx + 1) * (Nat.choose si ((idx + 1) * p) : ℝ)) := by
            have heq : ∑ idx ∈ Finset.range i.1, 2 * (u_val (idx + 1) * (Nat.choose si ((idx + 1) * p) : ℝ)) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin (p - 1) => j.1 < i.1),
                  2 * (u_val (j.1 + 1) * (Nat.choose si ((j.1 + 1) * p) : ℝ)) := by
              symm
              refine Finset.sum_bij (fun j _ => j.1) ?_ ?_ ?_ ?_
              · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
              · intro j₁ _ j₂ _ h; exact Fin.ext h
              · intro idx hidx
                have hidx_lt := Finset.mem_range.mp hidx
                have hi_lt := i.2
                refine ⟨⟨idx, by omega⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact hidx_lt
              · intro j _; rfl
            rw [heq]
            refine Finset.sum_le_sum fun j hj => ?_
            have hlt := (Finset.mem_filter.mp hj).2
            have hle : (j.1 + 1) * p ≤ si := by
              dsimp only [si]
              have h2 : (j.1 + 1) + 1 ≤ i.1 + 1 := by omega
              have h3 : ((j.1 + 1) + 1) * p ≤ (i.1 + 1) * p := Nat.mul_le_mul_right p h2
              rw [Nat.add_mul, one_mul] at h3; omega
            have hF := hammingEig_sub k ((j.1 + 1) * p) si Q hk3 hQ_ge_k4 hle hsi_lt.le
            have hu_nn : 0 ≤ u_val (j.1 + 1) := mul_nonneg (by positivity) (hP_pos _ (by omega)).le
            have hmul := mul_le_mul (hγ j).2 hF.2 (le_trans (by positivity) hF.1) hu_nn
            have hch_nn : 0 ≤ u_val (j.1 + 1) * (Nat.choose si ((j.1 + 1) * p) : ℝ) :=
              mul_nonneg hu_nn (Nat.cast_nonneg _)
            linarith only [hmul, hch_nn]
          exact hbij
      have hgeom : ∑ idx ∈ Finset.range (i.1 + 1), ((k : ℝ) / (16 * Q)) ^ (i.1 - idx) ≤ 2 := by
        have hbij : ∑ idx ∈ Finset.range (i.1 + 1), ((k : ℝ) / (16 * Q)) ^ (i.1 - idx) =
            ∑ t ∈ Finset.range (i.1 + 1), ((k : ℝ) / (16 * Q)) ^ t := by
          refine Finset.sum_bij (fun idx _ => i.1 - idx) ?_ ?_ ?_ ?_
          · intro idx hidx; simp only [Finset.mem_range] at hidx ⊢; omega
          · intro idx₁ h1 idx₂ h2 heq; simp only [Finset.mem_range] at h1 h2; omega
          · intro t ht; simp only [Finset.mem_range] at ht
            exact ⟨i.1 - t, Finset.mem_range.mpr (by omega), by omega⟩
          · intro idx _; rfl
        rw [hbij]
        have hr_le : (k : ℝ) / (16 * Q) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          have hk4 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
            calc (k : ℝ) = (k : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1R (by omega)
          linarith only [hk4, hQ_ge_k4, hQ_pos]
        rw [geom_sum_eq (by linarith)]
        have h1 : (((k : ℝ) / (16 * Q)) ^ (i.1 + 1) - 1) / ((k : ℝ) / (16 * Q) - 1) =
            (1 - ((k : ℝ) / (16 * Q)) ^ (i.1 + 1)) / (1 - (k : ℝ) / (16 * Q)) := by
          rw [div_eq_div_iff (by linarith) (by linarith)]; ring
        rw [h1, div_le_iff₀ (by linarith)]
        have hnn : 0 ≤ ((k : ℝ) / (16 * Q)) ^ (i.1 + 1) := by positivity
        linarith
      have hCu_eq : C_val (i.1 + 1) * u_val i.1 = u_val (i.1 + 1) / (16 * Q) := by
        dsimp only [u_val]; rw [hP_step, pow_succ]; field_simp [hQ_pos.ne']
      calc S_lo ≤ 2 * ∑ idx ∈ Finset.range (i.1 + 1), u_val idx * (Nat.choose si (idx * p) : ℝ) := hSlo_sum
        _ ≤ 2 * ∑ idx ∈ Finset.range (i.1 + 1), C_val (i.1 + 1) * u_val i.1 * ((k : ℝ) / (16 * Q)) ^ (i.1 - idx) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx hidx => hterm_le idx (Nat.lt_succ_iff.mp (Finset.mem_range.mp hidx))) (by norm_num)
        _ = 2 * (C_val (i.1 + 1) * u_val i.1 * ∑ idx ∈ Finset.range (i.1 + 1), ((k : ℝ) / (16 * Q)) ^ (i.1 - idx)) := by
            conv_rhs => arg 2; rw [Finset.mul_sum]
        _ ≤ 2 * ((u_val (i.1 + 1) / (16 * Q)) * 2) := by
            rw [hCu_eq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom (by dsimp only [u_val]; exact div_nonneg (mul_nonneg (by positivity) (hP_pos _ (by omega)).le) (by positivity))) (by norm_num)
        _ = u_val (i.1 + 1) / (4 * Q) := by ring
    -- Upper bound on |S_hi|: ≤ (2 * k / Q) * l_val (i.1 + 1) (and ≤ u_val (i.1 + 1) / (4 * Q))
    have hShi_abs : |S_hi| ≤ (2 * (k : ℝ) / Q) * l_val (i.1 + 1) := by
      have hterm_hi : ∀ j : Fin (p - 1), i.1 < j.1 →
          |γ j * hammingEig k Q ((j.1 + 1) * p) si| ≤
            ((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) / (p : ℝ) := by
        intro j hji
        set d := j.1 - i.1
        have hd1 : 1 ≤ d := by omega
        have hsd : si < (j.1 + 1) * p := by
          dsimp only [si]
          have : (i.1 + 1) * p < (j.1 + 1) * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
          omega
        have hdk : (j.1 + 1) * p ≤ k := by
          dsimp only [k]
          have : (j.1 + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          have hp_le_sq : p ≤ p * p := Nat.le_mul_of_pos_left p (by omega)
          have : (p - 1) * p + p = p ^ 2 := by rw [Nat.sub_mul, one_mul, sq]; omega
          omega
        have hFsup := hammingEig_sup k ((j.1 + 1) * p) si Q hk3 hQ_ge_k4 hsd hdk
        have hexp_diff : (j.1 + 1) * p - si = d * p + 1 := by
          dsimp only [si, d]
          have h1 : (j.1 + 1) * p = (i.1 + 1) * p + (j.1 - i.1) * p := by
            rw [← Nat.add_mul]; congr 1; omega
          have h2 : 1 ≤ (i.1 + 1) * p := by nlinarith
          omega
        rw [hexp_diff] at hFsup
        -- Bound u_val (j.1 + 1) / u_val (i.1 + 1) ≤ (16 * Q * k^p)^d and u_val (i.1 + 1) / l_val (i.1 + 1) ≤ (256 * k)^p
        have hu_rat : u_val (j.1 + 1) ≤ u_val (i.1 + 1) * (16 * Q * (k : ℝ) ^ p) ^ d := by
          dsimp only [u_val, P_val]
          have hsp : Finset.Icc 1 (j.1 + 1) = Finset.Icc 1 (i.1 + 1) ∪ Finset.Icc (i.1 + 2) (j.1 + 1) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Icc 1 (i.1 + 1)) (Finset.Icc (i.1 + 2) (j.1 + 1)) := by
            rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
          rw [hsp, Finset.prod_union hdisj]
          have hpow : (16 * Q) ^ (j.1 + 1) = (16 * Q) ^ (i.1 + 1) * (16 * Q) ^ d := by
            rw [← pow_add]; congr 1; omega
          have hprod_le : ∏ l ∈ Finset.Icc (i.1 + 2) (j.1 + 1), C_val l ≤ ((k : ℝ) ^ p) ^ d := by
            have hcard : (Finset.Icc (i.1 + 2) (j.1 + 1)).card = d := by rw [Nat.card_Icc]; omega
            calc ∏ l ∈ Finset.Icc (i.1 + 2) (j.1 + 1), C_val l
                ≤ ∏ _l ∈ Finset.Icc (i.1 + 2) (j.1 + 1), (k : ℝ) ^ p := by
                  refine prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) fun l hl => ?_
                  have hl' := Finset.mem_Icc.mp hl
                  have h1 := choose_le_pow_self (l * p - 1) (p - 1)
                  have h2 : l * p - 1 ≤ k := by
                    dsimp only [k]
                    have : l * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
                    rw [sq]; omega
                  have h3 := (h1.trans (Nat.pow_le_pow_left h2 (p - 1))).trans
                    (Nat.pow_le_pow_right (by omega : 1 ≤ k) (Nat.sub_le p 1))
                  dsimp only [C_val]; exact_mod_cast h3
              _ = ((k : ℝ) ^ p) ^ d := by rw [Finset.prod_const, hcard]
          rw [hpow]
          have hnn : 0 ≤ (16 * Q) ^ (i.1 + 1) * ∏ l ∈ Finset.Icc 1 (i.1 + 1), C_val l :=
            mul_nonneg (by positivity) (hP_pos _ (by omega)).le
          calc (16 * Q) ^ (i.1 + 1) * (16 * Q) ^ d *
                ((∏ l ∈ Finset.Icc 1 (i.1 + 1), C_val l) * ∏ l ∈ Finset.Icc (i.1 + 2) (j.1 + 1), C_val l)
              = ((16 * Q) ^ (i.1 + 1) * ∏ l ∈ Finset.Icc 1 (i.1 + 1), C_val l) *
                ((16 * Q) ^ d * ∏ l ∈ Finset.Icc (i.1 + 2) (j.1 + 1), C_val l) := by ring
            _ ≤ ((16 * Q) ^ (i.1 + 1) * ∏ l ∈ Finset.Icc 1 (i.1 + 1), C_val l) *
                ((16 * Q) ^ d * ((k : ℝ) ^ p) ^ d) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by positivity)) hnn
            _ = (16 * Q) ^ (i.1 + 1) * (∏ l ∈ Finset.Icc 1 (i.1 + 1), C_val l) * (16 * Q * (k : ℝ) ^ p) ^ d := by
                rw [mul_pow]; ring
        have hul : u_val (i.1 + 1) ≤ (256 * (k : ℝ)) ^ p * l_val (i.1 + 1) := by
          dsimp only [u_val, l_val]
          have h1 : (16 * Q) ^ (i.1 + 1) = (256 * (k : ℝ)) ^ (i.1 + 1) * (Q / (16 * (k : ℝ))) ^ (i.1 + 1) := by
            rw [← mul_pow]; congr 1; field_simp [hk_pos.ne']; ring
          rw [h1, mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) (hP_pos _ (by omega)).le)
          exact pow_le_pow_right₀ (by linarith only [hk1R]) (by omega)
        have hγ_nn : 0 ≤ γ j := le_trans (mul_nonneg (by positivity) (hP_pos _ (by omega)).le) (hγ j).1
        rw [abs_mul, abs_of_nonneg hγ_nn]
        -- Combine: u_val (j+1) * 2 * (k / Q)^(d*p + 1) ≤ (2*k/Q) * l_val (i+1) * (256 k)^p * (16 * k^(2p) / Q^(p-1))^d
        have hmain_step : u_val (j.1 + 1) * (2 * ((k : ℝ) / Q) ^ (d * p + 1)) ≤
            ((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) *
              ((256 * (k : ℝ)) ^ p * (16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1)) ^ d) := by
          have hpow_k : (16 * Q * (k : ℝ) ^ p) ^ d * ((k : ℝ) / Q) ^ (d * p + 1) =
              ((k : ℝ) / Q) * (16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1)) ^ d := by
            simp only [pow_succ, div_pow, mul_pow, ← pow_mul]
            have hQ_sub : d + (p - 1) * d = d * p := by
              have : 1 + (p - 1) = p := by omega
              calc d + (p - 1) * d = (1 + (p - 1)) * d := by ring
                _ = p * d := by rw [this]
                _ = d * p := mul_comm p d
            have hQ_pow : Q ^ d / Q ^ (d * p) = 1 / Q ^ ((p - 1) * d) := by
              rw [← hQ_sub, pow_add]; field_simp [(pow_pos hQ_pos d).ne', (pow_pos hQ_pos ((p - 1) * d)).ne']
            have hk_pow : (k : ℝ) ^ (p * d) * (k : ℝ) ^ (d * p) = (k : ℝ) ^ (2 * p * d) := by
              rw [← pow_add]; congr 1; ring
            calc (16 : ℝ) ^ d * Q ^ d * (k : ℝ) ^ (p * d) * ((k : ℝ) ^ (d * p) / Q ^ (d * p) * ((k : ℝ) / Q))
                = ((k : ℝ) / Q) * ((16 : ℝ) ^ d * ((k : ℝ) ^ (p * d) * (k : ℝ) ^ (d * p)) * (Q ^ d / Q ^ (d * p))) := by ring
              _ = ((k : ℝ) / Q) * ((16 : ℝ) ^ d * (k : ℝ) ^ (2 * p * d) / Q ^ ((p - 1) * d)) := by
                  rw [hk_pow, hQ_pow]; ring
              _ = _ := by ring
          calc u_val (j.1 + 1) * (2 * ((k : ℝ) / Q) ^ (d * p + 1))
              ≤ (u_val (i.1 + 1) * (16 * Q * (k : ℝ) ^ p) ^ d) * (2 * ((k : ℝ) / Q) ^ (d * p + 1)) :=
                mul_le_mul_of_nonneg_right hu_rat (by positivity)
            _ ≤ ((256 * (k : ℝ)) ^ p * l_val (i.1 + 1) * (16 * Q * (k : ℝ) ^ p) ^ d) * (2 * ((k : ℝ) / Q) ^ (d * p + 1)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hul (by positivity)) (by positivity)
            _ = 2 * l_val (i.1 + 1) * (256 * (k : ℝ)) ^ p * ((16 * Q * (k : ℝ) ^ p) ^ d * ((k : ℝ) / Q) ^ (d * p + 1)) := by ring
            _ = ((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) *
                  ((256 * (k : ℝ)) ^ p * (16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1)) ^ d) := by rw [hpow_k]; ring
        -- Bound (256 k)^p * (16 k^(2p) / Q^(p-1))^d ≤ 1 / p using htail_box!
        have hsmall : (256 * (k : ℝ)) ^ p * (16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1)) ^ d ≤ 1 / (p : ℝ) := by
          have hk_le_p2 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
          have hbase_le : 16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1) ≤ 16 * ((p : ℝ) ^ 2) ^ (2 * p) / ((p : ℝ) ^ p - 1) ^ (p - 1) := by
            have hQ_eq : Q = (p : ℝ) ^ p - 1 := by dsimp only [Q, q]; push_cast; rfl
            rw [hQ_eq]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_p2 _) (by norm_num))
              (by rw [← hQ_eq]; positivity)
          have hbox' : (256 * (p : ℝ) ^ 2) ^ p * (16 * ((p : ℝ) ^ 2) ^ (2 * p) / ((p : ℝ) ^ p - 1) ^ (p - 1)) ≤ 1 / (4 * (p : ℝ)) := by
            rw [mul_div_assoc', div_le_iff₀ (pow_pos (by dsimp only [Q, q] at hQ_pos; push_cast at hQ_pos; exact hQ_pos) _)]
            have : (1 / (4 * (p : ℝ))) * ((p : ℝ) ^ p - 1) ^ (p - 1) = ((p : ℝ) ^ p - 1) ^ (p - 1) / (4 * (p : ℝ)) := by ring
            linarith [htail_box]
          have hbase_le1 : 16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1) ≤ 1 := by
            have h1 : (1 : ℝ) ≤ (256 * (p : ℝ) ^ 2) ^ p := one_le_pow₀ (by nlinarith [show (20 : ℝ) ≤ p by exact_mod_cast hp20])
            have h4p : (1 : ℝ) / (4 * (p : ℝ)) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [show (20 : ℝ) ≤ p by exact_mod_cast hp20]
            nlinarith [hbase_le, hbox', h4p]
          have hdrop : (16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1)) ^ d ≤ 16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1) := by
            simpa using pow_le_pow_of_le_one (by positivity) hbase_le1 hd1
          have h256_le : (256 * (k : ℝ)) ^ p ≤ (256 * (p : ℝ) ^ 2) ^ p :=
            pow_le_pow_left₀ (by positivity) (by nlinarith) p
          have h14p : 1 / (4 * (p : ℝ)) ≤ 1 / (p : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith [show (20 : ℝ) ≤ p by exact_mod_cast hp20]
          calc (256 * (k : ℝ)) ^ p * (16 * (k : ℝ) ^ (2 * p) / Q ^ (p - 1)) ^ d
              ≤ (256 * (p : ℝ) ^ 2) ^ p * (16 * ((p : ℝ) ^ 2) ^ (2 * p) / ((p : ℝ) ^ p - 1) ^ (p - 1)) :=
                mul_le_mul h256_le (hdrop.trans hbase_le) (by positivity) (by positivity)
            _ ≤ 1 / (4 * (p : ℝ)) := hbox'
            _ ≤ 1 / (p : ℝ) := h14p
        calc γ j * |hammingEig k Q ((j.1 + 1) * p) si|
            ≤ u_val (j.1 + 1) * (2 * ((k : ℝ) / Q) ^ (d * p + 1)) :=
              mul_le_mul (hγ j).2 hFsup (abs_nonneg _) (mul_nonneg (by positivity) (hP_pos _ (by omega)).le)
          _ ≤ ((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) * (1 / (p : ℝ)) :=
              hmain_step.trans (mul_le_mul_of_nonneg_left hsmall (by
                exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hP_pos _ (by omega)).le)))
          _ = ((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) / (p : ℝ) := by ring
      calc |S_hi| ≤ ∑ j : Fin (p - 1), |if i.1 < j.1 then γ j * hammingEig k Q ((j.1 + 1) * p) si else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (p - 1), ((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) / (p : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs with hlt
            · exact hterm_hi j hlt
            · rw [abs_zero]
              exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hP_pos _ (by omega)).le))
                (Nat.cast_nonneg p)
        _ = ((p - 1 : ℕ) : ℝ) * (((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) / (p : ℝ)) := by simp
        _ ≤ (p : ℝ) * (((2 * (k : ℝ) / Q) * l_val (i.1 + 1)) / (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le p 1))
              (div_nonneg (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hP_pos _ (by omega)).le))
                (Nat.cast_nonneg p))
        _ = (2 * (k : ℝ) / Q) * l_val (i.1 + 1) := mul_div_cancel₀ _ (Nat.cast_pos.mpr (by omega)).ne'
    -- Also (2 * k / Q) * l_val (i.1 + 1) ≤ u_val (i.1 + 1) / (4 * Q)
    have hShi_u : (2 * (k : ℝ) / Q) * l_val (i.1 + 1) ≤ u_val (i.1 + 1) / (4 * Q) := by
      dsimp only [l_val, u_val]
      have h1 : (Q / (16 * (k : ℝ))) ^ (i.1 + 1) ≤ (Q / (16 * (k : ℝ))) * (16 * Q) ^ i.1 := by
        rw [pow_succ']
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ i.1) (by positivity)
        rw [div_le_iff₀ (by positivity)]; nlinarith only [hk1R, hQ_pos]
      have h2 : (2 * (k : ℝ) / Q) * (Q / (16 * (k : ℝ))) = 1 / 8 := by
        field_simp [hQ_pos.ne', hk_pos.ne']; ring
      have h3 : (1 / 8 : ℝ) * (16 * Q) ^ i.1 ≤ (16 * Q) ^ (i.1 + 1) / (4 * Q) := by
        rw [pow_succ]; field_simp [hQ_pos.ne']; nlinarith [pow_pos (by positivity : 0 < 16 * Q) i.1]
      have hP_nn := (hP_pos (i.1 + 1) (by omega)).le
      calc (2 * (k : ℝ) / Q) * ((Q / (16 * (k : ℝ))) ^ (i.1 + 1) * P_val (i.1 + 1))
          ≤ (2 * (k : ℝ) / Q) * (((Q / (16 * (k : ℝ))) * (16 * Q) ^ i.1) * P_val (i.1 + 1)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hP_nn) (by positivity)
        _ = ((1 / 8) * (16 * Q) ^ i.1) * P_val (i.1 + 1) := by rw [← h2]; ring
        _ ≤ ((16 * Q) ^ (i.1 + 1) / (4 * Q)) * P_val (i.1 + 1) := mul_le_mul_of_nonneg_right h3 hP_nn
        _ = (16 * Q) ^ (i.1 + 1) * P_val (i.1 + 1) / (4 * Q) := by ring
    -- Conclude num ∈ [(6 * k / Q) * l_val, u_val / (2 * Q)] and divide by den ∈ [1/(2Q), 2k/Q]!
    have hnum_lo : (6 * (k : ℝ) / Q) * l_val (i.1 + 1) ≤ num := by
      have hsub : (8 * (k : ℝ) / Q) * l_val (i.1 + 1) - (2 * (k : ℝ) / Q) * l_val (i.1 + 1) =
          (6 * (k : ℝ) / Q) * l_val (i.1 + 1) := by ring
      rw [hnum_split]; linarith only [(abs_le.mp hShi_abs).1, hSlo_ge, hsub]
    have hnum_hi : num ≤ u_val (i.1 + 1) / (2 * Q) := by
      have hadd : u_val (i.1 + 1) / (4 * Q) + u_val (i.1 + 1) / (4 * Q) = u_val (i.1 + 1) / (2 * Q) := by ring
      rw [hnum_split]; linarith only [(abs_le.mp hShi_abs).2, hSlo_le, hShi_u, hadd]
    constructor
    · rw [le_div_iff₀ hden_pos]
      calc l_val (i.1 + 1) * (-hammingEig k Q ((i.1 + 1) * p) si)
          ≤ l_val (i.1 + 1) * (2 * (k : ℝ) / Q) :=
            mul_le_mul_of_nonneg_left hdiag.2 (mul_nonneg (by positivity) (hP_pos _ (by omega)).le)
        _ ≤ (6 * (k : ℝ) / Q) * l_val (i.1 + 1) := by
            have hl_nn : 0 ≤ l_val (i.1 + 1) := mul_nonneg (by positivity) (hP_pos _ (by omega)).le
            have h26 : 2 * (k : ℝ) / Q ≤ 6 * (k : ℝ) / Q :=
              div_le_div_of_nonneg_right (by linarith only [hk_pos]) hQ_pos.le
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right h26 hl_nn
        _ ≤ num := hnum_lo
    · rw [div_le_iff₀ hden_pos]
      calc num ≤ u_val (i.1 + 1) / (2 * Q) := hnum_hi
        _ = u_val (i.1 + 1) * (1 / (2 * Q)) := by ring
        _ ≤ u_val (i.1 + 1) * (-hammingEig k Q ((i.1 + 1) * p) si) :=
            mul_le_mul_of_nonneg_left hdiag.1 (mul_nonneg (by positivity) (hP_pos _ (by omega)).le)
  -- Apply Cesàro box fixed point!
  obtain ⟨γ_star, hγ_box, hγ_fix⟩ := affine_box_fixed_point
    (fun i : Fin (p - 1) => l_val (i.1 + 1))
    (fun i : Fin (p - 1) => u_val (i.1 + 1)) hlu M b hself
  -- Assemble γ : Fin p → ℝ with γ 0 = 1 and γ (j + 1) = γ_star j
  let γ_full : Fin p → ℝ := fun j => if h : j.1 = 0 then 1 else γ_star ⟨j.1 - 1, by omega⟩
  let t_full : Fin p → ℕ := fun j => j.1 * p
  have hdual : lovaszTheta (hammingGraph k q (modDistSet k p))ᶜ ≤
      ∑ j : Fin p, γ_full j * (Nat.choose k (t_full j) : ℝ) := by
    have hsum_eq : ∑ j : Fin (p - 1 + 1), γ_full ⟨j.1, by omega⟩ * (Nat.choose k (t_full ⟨j.1, by omega⟩) : ℝ) =
        ∑ j : Fin p, γ_full j * (Nat.choose k (t_full j) : ℝ) := by
      refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j _; exact ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [← hsum_eq]
    refine hSDP.hamming_dual_psd k q (p - 1) (modDistSet k p)
      (fun j : Fin (p - 1 + 1) => t_full ⟨j.1, by omega⟩)
      (fun j : Fin (p - 1 + 1) => γ_full ⟨j.1, by omega⟩)
      hq2 (by simp [t_full]) (by simp [γ_full])
      (fun j => ⟨by
        dsimp only [γ_full]; split_ifs with h0
        · exact zero_le_one
        · exact le_trans (mul_nonneg (by positivity) (hP_pos _ (by omega)).le) (hγ_box ⟨j.1 - 1, by omega⟩).1,
        by dsimp only [t_full, k]
           have : j.1 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
           have hp_le_sq : p ≤ p * p := Nat.le_mul_of_pos_left p (by omega)
           have : (p - 1) * p + p = p ^ 2 := by rw [Nat.sub_mul, one_mul, sq]; omega
           omega⟩)
      (fun d hd hdk => ?_)
    -- d ∈ modDistSet k p means d = r * p with 1 ≤ r ≤ p - 1, so k - d = (p - r) * p - 1 = s_{i+1}!
    simp only [modDistSet, Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdk'⟩, ⟨r_idx, rfl⟩⟩ := hd
    have hr1 : 1 ≤ r_idx := by nlinarith
    have hr_lt : r_idx < p := by
      by_contra hc; push_neg at hc
      have : p * p ≤ p * r_idx := Nat.mul_le_mul_left p hc
      dsimp only [k] at hdk'; rw [sq] at hdk'; omega
    let i : Fin (p - 1) := ⟨p - r_idx - 1, by omega⟩
    have hkd_eq : k - p * r_idx = (i.1 + 1) * p - 1 := by
      dsimp only [k, i]
      have h1 : p - r_idx - 1 + 1 = p - r_idx := by omega
      rw [h1, Nat.sub_mul, sq, mul_comm r_idx p]
      have : p * r_idx ≤ p * p := Nat.mul_le_mul_left p hr_lt.le
      have : 1 ≤ p * p - p * r_idx := by
        have : p * r_idx + p ≤ p * p := by
          have : r_idx + 1 ≤ p := hr_lt
          calc p * r_idx + p = p * (r_idx + 1) := by ring
            _ ≤ p * p := Nat.mul_le_mul_left p this
        omega
      omega
    rw [hkd_eq]
    -- Use hγ_fix at i: (M *ᵥ γ_star + b) i = γ_star i!
    have hfix_i := congrFun hγ_fix i
    have hsi_lt : (i.1 + 1) * p - 1 < k := by
      dsimp only [k]
      have : (i.1 + 1) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
      have hp_le_sq : p ≤ p * p := Nat.le_mul_of_pos_left p (by omega)
      have : (p - 1) * p + p = p ^ 2 := by rw [Nat.sub_mul, one_mul, sq]; omega
      omega
    have hsi1 : ((i.1 + 1) * p - 1) + 1 = (i.1 + 1) * p := by
      have : 1 ≤ (i.1 + 1) * p := Nat.mul_pos (by omega) (by omega)
      omega
    have hdiag := hammingEig_diag k ((i.1 + 1) * p - 1) Q hk3 hQ_ge_k4 hsi_lt
    rw [hsi1] at hdiag
    have hden_ne : (-hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1)) ≠ 0 :=
      (lt_of_lt_of_le (by positivity) hdiag.1).ne'
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, M, b] at hfix_i
    have hmul := congrArg (fun x => x * (-hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1))) hfix_i
    rw [add_mul, Finset.sum_mul, div_mul_cancel₀ _ hden_ne] at hmul
    have hterm_simp : ∀ j : Fin (p - 1),
        (if i = j then 0 else hammingEig k Q ((j.1 + 1) * p) ((i.1 + 1) * p - 1) /
          (-hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1))) * γ_star j *
          (-hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1)) =
        if j = i then 0 else γ_star j * hammingEig k Q ((j.1 + 1) * p) ((i.1 + 1) * p - 1) := by
      intro j; by_cases hij : i = j
      · subst hij; simp
      · have hj' : j ≠ i := Ne.symm hij
        simp only [hij, hj', ↓reduceIte]
        rw [mul_right_comm, div_mul_cancel₀ _ hden_ne, mul_comm]
    simp_rw [hterm_simp] at hmul
    -- Rewrite ∑_{j : Fin (p-1+1)} as j = 0 plus ∑_{j : Fin (p-1)}
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, t_full, γ_full, zero_mul, ↓reduceDIte, one_mul, Fin.val_succ,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
    have hsplit : ∑ j : Fin (p - 1), γ_star j * hammingEig k Q ((j.1 + 1) * p) ((i.1 + 1) * p - 1) =
        γ_star i * hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1) +
        ∑ j : Fin (p - 1), if j = i then 0 else γ_star j * hammingEig k Q ((j.1 + 1) * p) ((i.1 + 1) * p - 1) := by
      have hsingle : γ_star i * hammingEig k Q ((i.1 + 1) * p) ((i.1 + 1) * p - 1) =
          ∑ j : Fin (p - 1), if j = i then γ_star j * hammingEig k Q ((j.1 + 1) * p) ((i.1 + 1) * p - 1) else 0 := by simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]
    rw [hsplit]
    linarith
  -- Bound ∑ γ_full j * choose k (t_full j) ≤ 2^k * u_val (p - 1)
  have htheta_H_le : lovaszTheta (hammingGraph k q (modDistSet k p))ᶜ ≤ (2 : ℝ) ^ k * u_val (p - 1) := by
    refine hdual.trans ?_
    have hγ_le_u : ∀ j : Fin p, γ_full j ≤ u_val (p - 1) := by
      intro j; dsimp only [γ_full]
      have hu_mono : ∀ a b : ℕ, a ≤ b → b ≤ p - 1 → u_val a ≤ u_val b := by
        intro a b hab hb
        induction hdiff : b - a generalizing b with
        | zero =>
          have hba : b = a := by omega
          rw [hba]
        | succ d ih =>
          have hprev := ih (b - 1) (by omega) (by omega) (by omega)
          refine hprev.trans ?_
          dsimp only [u_val, P_val]
          have hsp : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.prod_insert (by simp; omega)]
          have hb_eq : b = (b - 1) + 1 := by omega
          conv_rhs => arg 1; rw [hb_eq, pow_succ]
          have hC1 : (1 : ℝ) ≤ C_val b := by
            dsimp only [C_val]
            exact Nat.one_le_cast.mpr (Nat.choose_pos (by
              have : p ≤ b * p := Nat.le_mul_of_pos_left p (by omega)
              omega))
          have h16Q : (1 : ℝ) ≤ 16 * Q := by
            have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ hk1R
            linarith only [this, hQ_ge_k4]
          have hPnn : 0 ≤ ∏ l ∈ Finset.Icc 1 (b - 1), C_val l := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
          have h1 : (16 * Q) ^ (b - 1) * ∏ l ∈ Finset.Icc 1 (b - 1), C_val l ≤
              ((16 * Q) ^ (b - 1) * (16 * Q)) * (C_val b * ∏ l ∈ Finset.Icc 1 (b - 1), C_val l) := by
            have ha : (16 * Q) ^ (b - 1) ≤ (16 * Q) ^ (b - 1) * (16 * Q) :=
              le_mul_of_one_le_right (by positivity) h16Q
            have hb' : ∏ l ∈ Finset.Icc 1 (b - 1), C_val l ≤ C_val b * ∏ l ∈ Finset.Icc 1 (b - 1), C_val l :=
              le_mul_of_one_le_left hPnn hC1
            exact mul_le_mul ha hb' hPnn (by positivity)
          exact h1
      split_ifs with h0
      · have : u_val 0 = 1 := by simp [u_val, P_val]
        rw [← this]; exact hu_mono 0 (p - 1) (Nat.zero_le _) le_rfl
      · exact (hγ_box ⟨j.1 - 1, by omega⟩).2.trans (hu_mono _ (p - 1) (by omega) le_rfl)
    calc ∑ j : Fin p, γ_full j * (Nat.choose k (t_full j) : ℝ)
        ≤ ∑ j : Fin p, u_val (p - 1) * (Nat.choose k (t_full j) : ℝ) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hγ_le_u j) (Nat.cast_nonneg _)
      _ = u_val (p - 1) * ∑ j : Fin p, (Nat.choose k (t_full j) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ u_val (p - 1) * (2 : ℝ) ^ k := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (hP_pos _ le_rfl).le)
          have hsum_2k : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) = (2 : ℝ) ^ k := by
            exact_mod_cast Nat.sum_range_choose k
          rw [← hsum_2k]
          have hinj : Function.Injective t_full := fun j₁ j₂ h => Fin.ext (by
            dsimp only [t_full] at h; exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h)
          rw [← Finset.sum_image (f := fun i => (Nat.choose k i : ℝ)) (fun _ _ _ _ h => hinj h)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro x hx
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range]
          dsimp only [t_full, k]
          have : j.1 * p ≤ (p - 1) * p := Nat.mul_le_mul_right p (by omega)
          have hp_le_sq : p ≤ p * p := Nat.le_mul_of_pos_left p (by omega)
          have : (p - 1) * p + p = p ^ 2 := by rw [Nat.sub_mul, one_mul, sq]; omega
          omega
      _ = (2 : ℝ) ^ k * u_val (p - 1) := mul_comm _ _
  -- Bound log (minrank H * ϑ(Hᶜ)) and log (minrank G * ϑ(Gᶜ)) using hasymp!
  -- First note: minrank H ≤ choose (k*q) (p - 1) ≤ (e * k * q)^(p - 1)
  -- and u_val (p - 1) ≤ (16 * q)^(p - 1) * (e * p^2 / (p - 1))^((p - 1)^2)
  -- So log(minrank H * ϑ(Hᶜ)) ≤ 3 * p^2 * log p + 20 * p^2 ≤ (3^(2/3) + ε) * T3(q^k)!
  -- And by random_embedding_transfer, ϑ(Gᶜ) ≤ e^k * ϑ(Hᶜ), adding only k ≤ p^2!
  have hlog_u : Real.log ((2 : ℝ) ^ k * u_val (p - 1)) ≤ 2 * (p : ℝ) ^ 2 * Real.log (p : ℝ) + 10 * (p : ℝ) ^ 2 := by
    have hu_le : (2 : ℝ) ^ k * u_val (p - 1) ≤
        (2 : ℝ) ^ (p ^ 2) * (16 * (p : ℝ) ^ p) ^ p * (Real.exp 1 * 2 * (p : ℝ)) ^ (p ^ 2) := by
      dsimp only [u_val, P_val]
      have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (p ^ 2) := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ 1)
      have h16Q : (16 * Q) ^ (p - 1) ≤ (16 * (p : ℝ) ^ p) ^ p := by
        have h1 : 16 * Q ≤ 16 * (p : ℝ) ^ p := by dsimp only [Q, q]; push_cast; linarith
        exact (pow_le_pow_left₀ (by positivity) h1 (p - 1)).trans
          (pow_le_pow_right₀ (by
            have : (1 : ℝ) ≤ (p : ℝ) ^ p := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
            linarith) (Nat.sub_le p 1))
      have hP_le : ∏ l ∈ Finset.Icc 1 (p - 1), C_val l ≤ (Real.exp 1 * 2 * (p : ℝ)) ^ (p ^ 2) := by
        have hcard : (Finset.Icc 1 (p - 1)).card = p - 1 := by rw [Nat.card_Icc]; omega
        calc ∏ l ∈ Finset.Icc 1 (p - 1), C_val l
            ≤ ∏ _l ∈ Finset.Icc 1 (p - 1), (Real.exp 1 * 2 * (p : ℝ)) ^ (p - 1) := by
              refine prod_le_prod_nn _ _ _ (fun _ _ => Nat.cast_nonneg _) fun l hl => ?_
              have hl' := Finset.mem_Icc.mp hl
              have hch := choose_le_exp_mul_div_pow (l * p - 1) (p - 1) (by omega) (by
                have : p ≤ l * p := Nat.le_mul_of_pos_left p hl'.1; omega)
              refine hch.trans (pow_le_pow_left₀ (by positivity) ?_ _)
              rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < p - 1))]
              have hlp : ((l * p - 1 : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 := by
                have : l * p - 1 ≤ p ^ 2 := by rw [sq]; exact (Nat.sub_le _ 1).trans (Nat.mul_le_mul_right p (by omega))
                exact_mod_cast this
              have hp2 : (p : ℝ) ≤ 2 * ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : p ≤ 2 * (p - 1))
              calc Real.exp 1 * ((l * p - 1 : ℕ) : ℝ)
                  ≤ Real.exp 1 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hlp (Real.exp_pos 1).le
                _ = Real.exp 1 * (p : ℝ) * (p : ℝ) := by ring
                _ ≤ Real.exp 1 * (p : ℝ) * (2 * ((p - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hp2 (by positivity)
                _ = Real.exp 1 * 2 * (p : ℝ) * ((p - 1 : ℕ) : ℝ) := by ring
          _ = ((Real.exp 1 * 2 * (p : ℝ)) ^ (p - 1)) ^ (p - 1) := by rw [Finset.prod_const, hcard]
          _ = (Real.exp 1 * 2 * (p : ℝ)) ^ ((p - 1) * (p - 1)) := (pow_mul _ _ _).symm
          _ ≤ (Real.exp 1 * 2 * (p : ℝ)) ^ (p ^ 2) :=
              pow_le_pow_right₀ (by have := Real.add_one_le_exp (1 : ℝ); nlinarith [show (20 : ℝ) ≤ p by exact_mod_cast hp20])
                (by rw [sq]; exact Nat.mul_le_mul (Nat.sub_le p 1) (Nat.sub_le p 1))
      calc (2 : ℝ) ^ k * ((16 * Q) ^ (p - 1) * ∏ l ∈ Finset.Icc 1 (p - 1), C_val l)
          ≤ (2 : ℝ) ^ (p ^ 2) * ((16 * (p : ℝ) ^ p) ^ p * (Real.exp 1 * 2 * (p : ℝ)) ^ (p ^ 2)) :=
            mul_le_mul h2k (mul_le_mul h16Q hP_le (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity))
              (mul_nonneg (by positivity) (hP_pos _ le_rfl).le) (by positivity)
        _ = _ := by ring
    have hu_pos : 0 < (2 : ℝ) ^ k * u_val (p - 1) :=
      mul_pos (by positivity) (mul_pos (by positivity) (hP_pos _ le_rfl))
    have hlog := Real.log_le_log hu_pos hu_le
    have hrhs_log : Real.log ((2 : ℝ) ^ (p ^ 2) * (16 * (p : ℝ) ^ p) ^ p * (Real.exp 1 * 2 * (p : ℝ)) ^ (p ^ 2)) =
        (p : ℝ) ^ 2 * Real.log 2 + (p : ℝ) * (Real.log 16 + (p : ℝ) * Real.log (p : ℝ)) +
          (p : ℝ) ^ 2 * (1 + Real.log 2 + Real.log (p : ℝ)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow,
        Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) (Nat.cast_pos.mpr (by omega)).ne',
        Real.log_mul (Real.exp_pos 1).ne' (by norm_num), Real.log_exp]
      push_cast; ring
    rw [hrhs_log] at hlog
    have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hln16 : Real.log 16 ≤ 4 := by
      have : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [this, Real.log_pow]; push_cast; linarith
    have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp20
    nlinarith only [hlog, hln2, hln16, hpR]
  have hlog_minH : Real.log (Nat.choose (k * q) (p - 1) : ℝ) ≤ (p : ℝ) ^ 2 * Real.log (p : ℝ) + 5 * (p : ℝ) ^ 2 := by
    have hp_le_k : p - 1 ≤ k := by
      dsimp only [k]
      have : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left p (by omega)
      omega
    have hch := choose_le_exp_mul_div_pow (k * q) (p - 1) (by omega)
      (hp_le_k.trans (Nat.le_mul_of_pos_right k (by omega)))
    have hch2 : (Nat.choose (k * q) (p - 1) : ℝ) ≤ (Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ p) ^ p := by
      refine hch.trans ?_
      have h1 : Real.exp 1 * ((k * q : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ p := by
        have hpm1 : (1 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p - 1)
        have hdiv := div_le_self (by positivity : 0 ≤ Real.exp 1 * ((k * q : ℕ) : ℝ)) hpm1
        refine hdiv.trans ?_
        have hkq : ((k * q : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ p := by
          dsimp only [k, q]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le (p ^ 2) 1)) (by positivity)
        have := mul_le_mul_of_nonneg_left hkq (Real.exp_pos 1).le
        linarith only [this]
      exact (pow_le_pow_left₀ (by positivity) h1 (p - 1)).trans
        (pow_le_pow_right₀ (by
          have hp20R : (20 : ℝ) ≤ p := by exact_mod_cast hp20
          have hpp : (1 : ℝ) ≤ (p : ℝ) ^ p := one_le_pow₀ (by linarith only [hp20R])
          have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp20R]
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          calc (1 : ℝ) = 1 * 1 * 1 := by ring
            _ ≤ Real.exp 1 * (p : ℝ) ^ 2 * (p : ℝ) ^ p :=
                mul_le_mul (mul_le_mul he1 hp2 (by norm_num) (Real.exp_pos 1).le) hpp (by norm_num) (by positivity))
          (Nat.sub_le p 1))
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos
      (hp_le_k.trans (Nat.le_mul_of_pos_right k (by omega))))) hch2
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp, Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog
    have hpR : (20 : ℝ) ≤ p := by exact_mod_cast hp20
    have hlogp_le : Real.log (p : ℝ) ≤ (p : ℝ) := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    nlinarith only [hlog, hpR, hlogp_le]
  -- Part 1: Hamming graph H
  have hT3_H : T3 (q ^ k) =
      (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ)) ^ ((2 : ℝ) / 3) *
      (Real.log (((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ))) ^ ((1 : ℝ) / 3) := by
    unfold T3
    have hlog_qk : Real.log ((q ^ k : ℕ) : ℝ) = ((p ^ 2 - 1 : ℕ) : ℝ) * (p : ℝ) * Real.log (p : ℝ) := by
      dsimp only [q, k]; push_cast; rw [Real.log_pow, Real.log_pow]; ring
    rw [hlog_qk]
  have hpart_H : Real.log ((minrank (ZMod p) (hammingGraph k q (modDistSet k p)) : ℝ) *
      lovaszTheta (hammingGraph k q (modDistSet k p))ᶜ) ≤ ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 (q ^ k) := by
    have hminH := hHA.hamming_binomial_minrank_le k q p (by omega) hq2 (by
      dsimp only [k]; rw [Nat.sub_add_cancel (by nlinarith : 1 ≤ p ^ 2)]; exact dvd_pow_self p (by norm_num))
    have : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
    have hth_pos : 0 < lovaszTheta (hammingGraph k q (modDistSet k p))ᶜ :=
      lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber _) (indepNumber_le_lovaszTheta _)
    have hmin_ge1 : (1 : ℝ) ≤ (minrank (ZMod p) (hammingGraph k q (modDistSet k p)) : ℝ) :=
      le_trans (one_le_shannonCapacity _) (hHA.shannon_le_minrank (ZMod p) _)
    rw [Real.log_mul (by linarith) hth_pos.ne']
    have h1 : Real.log (minrank (ZMod p) (hammingGraph k q (modDistSet k p)) : ℝ) ≤
        Real.log (Nat.choose (k * q) (p - 1) : ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast hminH)
    have h2 : Real.log (lovaszTheta (hammingGraph k q (modDistSet k p))ᶜ) ≤
        Real.log ((2 : ℝ) ^ k * u_val (p - 1)) := Real.log_le_log hth_pos htheta_H_le
    rw [hT3_H]
    have hp2_nn : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg (p : ℝ)
    linarith only [h1, h2, hlog_minH, hlog_u, hasymp, hp2_nn]
  -- Part 2: Transfer to G = modIntGraph (k * q) k p!
  have hpart_G : Real.log ((minrank (ZMod p) (modIntGraph (k * q) k p) : ℝ) *
      lovaszTheta (modIntGraph (k * q) k p)ᶜ) ≤ ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 (Nat.choose (k * q) k) := by
    have h2k_le : 2 * k ≤ k * q := by nlinarith
    have hp_le_k : p - 1 ≤ k := by
      dsimp only [k]
      have : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left p (by omega)
      omega
    have hk_mod : k % p = p - 1 := by
      dsimp only [k]
      have hp_le_sq : p ≤ p * p := Nat.le_mul_of_pos_left p (by omega)
      have h1' : p ^ 2 - 1 = (p - 1) * p + (p - 1) := by
        rw [Nat.sub_mul, one_mul, sq]; omega
      rw [h1', Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hminG := hHA.binomial_fitting_minrank_le (k * q) k p (p - 1) (ZMod p) hp_le_k h2k_le
      (fun t htk hlt hndvd => by
        have hluc := lucas_prime_power_congruence p 1 t le_rfl
        simp only [pow_one] at hluc; rw [hluc]
        have hmod_ne : t % p ≠ p - 1 := by
          intro heq
          have hmodEq : t ≡ k [MOD p] := by change t % p = k % p; rw [heq, hk_mod]
          exact hndvd ((Nat.modEq_iff_dvd' htk).mp hmodEq)
        simp [hmod_ne])
      (by
        have hluc := lucas_prime_power_congruence p 1 k le_rfl
        simp only [pow_one] at hluc; rw [hluc]
        simp [hk_mod])
    have hcard_pos : 0 < Fintype.card (JohnsonVertex (k * q) k) := by
      rw [card_johnsonVertex]; exact Nat.choose_pos (by nlinarith)
    have : Nonempty (JohnsonVertex (k * q) k) := Fintype.card_pos_iff.mp hcard_pos
    have hthG_pos : 0 < lovaszTheta (modIntGraph (k * q) k p)ᶜ :=
      lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber _) (indepNumber_le_lovaszTheta _)
    have hminG_ge1 : (1 : ℝ) ≤ (minrank (ZMod p) (modIntGraph (k * q) k p) : ℝ) :=
      le_trans (one_le_shannonCapacity _) (hHA.shannon_le_minrank (ZMod p) _)
    rw [Real.log_mul (by linarith) hthG_pos.ne']
    have h1 : Real.log (minrank (ZMod p) (modIntGraph (k * q) k p) : ℝ) ≤
        Real.log (Nat.choose (k * q) (p - 1) : ℝ) := Real.log_le_log (by linarith) (by exact_mod_cast hminG)
    have h2 : Real.log (lovaszTheta (modIntGraph (k * q) k p)ᶜ) ≤
        (k : ℝ) + Real.log ((2 : ℝ) ^ k * u_val (p - 1)) := by
      let : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
      have hthH_pos : 0 < lovaszTheta (hammingGraph k q (modDistSet k p))ᶜ :=
        lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber _) (indepNumber_le_lovaszTheta _)
      exact (hamming_johnson_log_theta_transfer hLovasz k q (modDistSet k p) (by omega) hq2).trans
        (add_le_add le_rfl (Real.log_le_log hthH_pos htheta_H_le))
    -- T3(q^k) ≤ T3(choose (k * q) k) since q^k ≤ choose (k * q) k!
    have hqk_le_ch : (q ^ k : ℕ) ≤ Nat.choose (k * q) k := by
      have h1' := pow_div_le_choose (k * q) k (by omega) (by nlinarith)
      have h2' : ((k * q : ℕ) : ℝ) / (k : ℝ) = (q : ℝ) := by push_cast; field_simp [hk_pos.ne']
      rw [h2'] at h1'
      exact_mod_cast h1'
    have hT3_le : T3 (q ^ k) ≤ T3 (Nat.choose (k * q) k) := by
      unfold T3
      have hlog1 : Real.log ((q ^ k : ℕ) : ℝ) ≤ Real.log (Nat.choose (k * q) k : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hqk_le_ch)
      have hlog_pos1 : 1 < Real.log ((q ^ k : ℕ) : ℝ) := by
        have : Real.exp 1 < ((q ^ k : ℕ) : ℝ) := by
          have : (20 : ℝ) ≤ (q ^ k : ℕ) := by
            have : 20 ≤ q ^ k := by
              calc 20 ≤ p := hp20
                _ ≤ p ^ p := Nat.le_self_pow (by omega) p
                _ ≤ (p ^ p) ^ k := Nat.le_self_pow (by omega) _
            exact_mod_cast this
          linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log ((q ^ k : ℕ) : ℝ) := Real.log_lt_log (Real.exp_pos 1) this
      have hll : Real.log (Real.log ((q ^ k : ℕ) : ℝ)) ≤ Real.log (Real.log (Nat.choose (k * q) k : ℝ)) :=
        Real.log_le_log (by linarith) hlog1
      exact mul_le_mul (Real.rpow_le_rpow (by linarith) hlog1 (by norm_num))
        (Real.rpow_le_rpow (Real.log_nonneg hlog_pos1.le) hll (by norm_num))
        (Real.rpow_nonneg (Real.log_nonneg hlog_pos1.le) _)
        (Real.rpow_nonneg (by linarith) _)
    have hk_le_p2 : (k : ℝ) ≤ (p : ℝ) ^ 2 := by exact_mod_cast (Nat.sub_le (p ^ 2) 1)
    have hstep : Real.log (minrank (ZMod p) (modIntGraph (k * q) k p) : ℝ) +
        Real.log (lovaszTheta (modIntGraph (k * q) k p)ᶜ) ≤
        ((3 : ℝ) ^ ((2 : ℝ) / 3) + ε) * T3 (q ^ k) := by
      rw [hT3_H]
      have hp2_nn : 0 ≤ (p : ℝ) ^ 2 := sq_nonneg (p : ℝ)
      linarith only [h1, h2, hlog_minH, hlog_u, hk_le_p2, hasymp, hp2_nn]
    exact hstep.trans (mul_le_mul_of_nonneg_left hT3_le (by positivity))
  exact ⟨hpart_H, hpart_G⟩

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``hamming_sharp_distance_set, ``hamming_johnson_log_theta_transfer,
      ``explicit_gap_hamming] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
