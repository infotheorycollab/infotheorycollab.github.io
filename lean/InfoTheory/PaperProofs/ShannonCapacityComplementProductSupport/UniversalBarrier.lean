import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.HammingJohnsonEmbedding
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BinaryDichotomy
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ArbitraryDPsd
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockFit
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
import Lean.Util.CollectAxioms

/-!
# Theorem 1: Universal Hybrid Complement-Product Barrier (`thm:universal-barrier`)

Proves uniformly over all generalized Johnson graphs `J(r, k, D)` (`1 ≤ k ≤ r/2`)
and all Hamming distance graphs `H(k, q, D)` (`q ≥ 2`, `k ≥ 1`) with arbitrary
distance set `D ⊆ {1, ..., k}` that as `N → ∞`:
- `ln (α(G) * ϑ(Gᶜ)) ≥ (3^{2/3} - o(1)) T_3(N)`
- `ln (Θ(G) * ϑ(Gᶜ)) ≥ (3^{2/3} - o(1)) T_3(N)`
- `ϑ(G) / Θ(G) ≤ ϑ(G) / α(G) ≤ N * exp(-(3^{2/3} - o(1)) T_3(N))`
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open InfoTheory InfoTheory.Known Polynomial

/-! ## Stage 1: Isometric Johnson-to-Hamming Embedding -/

/-- Isometric embedding of `H(k, r/k, D)` into `J(r, k, D)` for `1 ≤ k`, `2 * k ≤ r`. -/
theorem johnson_to_hamming_reduction (r k : ℕ) (D : Finset ℕ) (hk : 1 ≤ k) (hr : 2 * k ≤ r) :
    let q := r / k
    2 ≤ q ∧
    indepNumber (hammingGraph k q D) ≤ indepNumber (johnsonGraph r k D) ∧
    lovaszTheta (hammingGraph k q D)ᶜ ≤ lovaszTheta (johnsonGraph r k D)ᶜ ∧
    (k : ℝ) * Real.log (q : ℝ) ≤ Real.log (Nat.choose r k : ℝ) ∧
    Real.log (Nat.choose r k : ℝ) ≤ (k : ℝ) * Real.log (2 * Real.exp 1 * (q : ℝ)) := by
  classical
  intro q
  have hq2 : 2 ≤ q := Nat.le_div_iff_mul_le hk |>.mpr hr
  have hkq_le : k * q ≤ r := Nat.mul_div_le r k
  obtain ⟨emb, hemb_inj, hemb_dist⟩ := exists_hamming_johnson_isometric r k q (by omega) hkq_le
  have halpha : indepNumber (hammingGraph k q D) ≤ indepNumber (johnsonGraph r k D) :=
    indepNumber_le_of_injective emb hemb_inj fun x y ⟨hne, hmem⟩ =>
      ⟨fun h => hne (congrArg emb h), by rwa [hemb_dist] at hmem⟩
  have : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have htheta : lovaszTheta (hammingGraph k q D)ᶜ ≤ lovaszTheta (johnsonGraph r k D)ᶜ := by
    refine lovaszTheta_le_of_embedding emb hemb_inj fun x y hnadj => ?_
    simp only [SimpleGraph.compl_adj, not_and, not_not] at hnadj ⊢
    intro hne
    have hadj := hnadj (fun h => hne (congrArg emb h))
    exact ⟨hne, by rw [hemb_dist]; exact hadj.2⟩
  -- Bracket log N: k * log q ≤ log (choose r k) ≤ k * log (2 * e * q)
  have hlo : (k : ℝ) * Real.log (q : ℝ) ≤ Real.log (Nat.choose r k : ℝ) := by
    have hq_le : (q : ℝ) ≤ (r : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hk)]
      exact_mod_cast (by rw [mul_comm]; exact hkq_le : q * k ≤ r)
    have h1 : (q : ℝ) ^ k ≤ (Nat.choose r k : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hq_le k).trans (pow_div_le_choose r k hk (by omega))
    have h2 := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (by omega)) k) h1
    rwa [Real.log_pow] at h2
  have hhi : Real.log (Nat.choose r k : ℝ) ≤ (k : ℝ) * Real.log (2 * Real.exp 1 * (q : ℝ)) := by
    have hr_lt : (r : ℝ) / (k : ℝ) ≤ 2 * (q : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
      have h1 : r < k * (q + 1) := Nat.lt_mul_div_succ r hk
      have h2 : r ≤ 2 * q * k := by nlinarith
      exact_mod_cast h2
    have h1 : (Nat.choose r k : ℝ) ≤ (2 * Real.exp 1 * (q : ℝ)) ^ k := by
      refine (choose_le_exp_mul_div_pow r k hk (by omega)).trans ?_
      refine pow_le_pow_left₀ (by positivity) ?_ k
      calc Real.exp 1 * (r : ℝ) / (k : ℝ) = Real.exp 1 * ((r : ℝ) / (k : ℝ)) := by ring
        _ ≤ Real.exp 1 * (2 * (q : ℝ)) := mul_le_mul_of_nonneg_left hr_lt (Real.exp_pos 1).le
        _ = 2 * Real.exp 1 * (q : ℝ) := by ring
    have h2 := Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos (by omega))) h1
    rwa [Real.log_pow] at h2
  exact ⟨hq2, halpha, htheta, hlo, hhi⟩

/-! ## Stage 2: Reed–Solomon Gap Code Independent Set -/

/-- Existence of a power of 2 in `(q / 2, q]` for `q ≥ 2`. -/
lemma exists_pow_two_in_half (q : ℕ) (hq : 2 ≤ q) :
    ∃ t : ℕ, 1 ≤ t ∧ q < 2 * 2 ^ t ∧ 2 ^ t ≤ q := by
  refine ⟨Nat.log 2 q, ?_, ?_, ?_⟩
  · exact Nat.le_log_of_pow_le (by norm_num) (by simpa using hq)
  · have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
    rw [pow_succ'] at h; exact h
  · exact Nat.pow_log_le_self 2 (by omega)

/-- **Reed–Solomon gap code**: if `[a, b] ⊆ {1, ..., k}` has length `g = b - a + 1 ≥ 1`
and is disjoint from `D`, and `2 * b < q`, then `α(H(k, q, D)) ≥ (q / 2)^g`. -/
theorem reed_solomon_gap_indep (k q a b : ℕ) (D : Finset ℕ)
    (ha1 : 1 ≤ a) (hab : a ≤ b) (hbk : b ≤ k) (hq : 2 * b < q)
    (hdisj : ∀ d ∈ Finset.Icc a b, d ∉ D) :
    ((q : ℝ) / 2) ^ (b - a + 1) ≤ (indepNumber (hammingGraph k q D) : ℝ) := by
  classical
  set g := b - a + 1
  have hg1 : 1 ≤ g := by omega
  obtain ⟨t, ht1, hq_lt, hq0_le⟩ := exists_pow_two_in_half q (by omega)
  set q₀ := 2 ^ t
  have hb_lt_q0 : b < q₀ := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 t
  letI : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = q₀ := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 t (by omega)
  let eF : F ≃ Fin q₀ := Fintype.equivFinOfCardEq hF_card
  -- Evaluation points: α i = eF.symm ⟨i.1, ...⟩ for i : Fin b
  let α : Fin b → F := fun i => eF.symm ⟨i.1, lt_trans i.2 hb_lt_q0⟩
  have hα_inj : Function.Injective α := fun i j h => by
    have := eF.symm.injective h
    exact Fin.ext (congrArg (Fin.val (n := q₀)) this)
  -- Polynomial from coefficients c : Fin g → F
  let mkPoly : (Fin g → F) → Polynomial F := fun c =>
    ∑ j : Fin g, Polynomial.C (c j) * X ^ j.1
  have hmkPoly_coeff : ∀ (c : Fin g → F) (j : Fin g), (mkPoly c).coeff j.1 = c j := by
    intro c j
    dsimp only [mkPoly]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [show j.1 ≠ l.1 from fun h => hlj (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hmkPoly_deg : ∀ c : Fin g → F, (mkPoly c).natDegree < g := by
    intro c
    by_cases h0 : mkPoly c = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun j _ => ?_⟩
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (c j) j.1) j.2
  -- Word map: evaluate mkPoly c at α i for i < b, pad with 0 for i ≥ b
  let word : (Fin g → F) → (Fin k → Fin q) := fun c i =>
    if h : i.1 < b then ⟨(eF ((mkPoly c).eval (α ⟨i.1, h⟩))).1, lt_of_lt_of_le (eF _).2 hq0_le⟩
    else ⟨0, by omega⟩
  -- Any two distinct c₁, c₂ have hammingDist (word c₁) (word c₂) ∈ [a, b]
  have hdist_in : ∀ c₁ c₂ : Fin g → F, c₁ ≠ c₂ →
      a ≤ hammingDist (word c₁) (word c₂) ∧ hammingDist (word c₁) (word c₂) ≤ b := by
    intro c₁ c₂ hne
    have hP_ne : mkPoly c₁ - mkPoly c₂ ≠ 0 := by
      intro h0
      apply hne
      ext j
      have h1 : (mkPoly c₁ - mkPoly c₂).coeff j.1 = 0 := by rw [h0, Polynomial.coeff_zero]
      rw [Polynomial.coeff_sub, hmkPoly_coeff, hmkPoly_coeff, sub_eq_zero] at h1
      exact h1
    have hP_deg : (mkPoly c₁ - mkPoly c₂).natDegree < g := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
      exact max_lt (hmkPoly_deg c₁) (hmkPoly_deg c₂)
    -- Disagreement positions are a subset of { i : Fin k | i.1 < b }
    have hsub_b : Finset.univ.filter (fun i : Fin k => word c₁ i ≠ word c₂ i) ⊆
        Finset.univ.filter (fun i : Fin k => i.1 < b) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hnot
      simp [word, hnot] at hi
    have hcard_b : (Finset.univ.filter (fun i : Fin k => i.1 < b)).card = b := by
      have hbij : (Finset.univ.filter (fun i : Fin k => i.1 < b)).card = (Finset.range b).card := by
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro n hn; exact ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hbk⟩, by simp [Finset.mem_range.mp hn], rfl⟩
      simpa using hbij
    have hle_b : hammingDist (word c₁) (word c₂) ≤ b := by
      unfold hammingDist; rw [← hcard_b]; exact Finset.card_le_card hsub_b
    -- Agreement positions inside { i | i.1 < b } inject into roots of (mkPoly c₁ - mkPoly c₂)
    let agree : Finset (Fin b) := Finset.univ.filter (fun i : Fin b =>
      (mkPoly c₁).eval (α i) = (mkPoly c₂).eval (α i))
    have hagree_le : agree.card ≤ g - 1 := by
      have hsub_roots : agree.image α ⊆ (mkPoly c₁ - mkPoly c₂).roots.toFinset := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        have heq := (Finset.mem_filter.mp hi).2
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, heq, sub_self]
      have h1 : agree.card ≤ (mkPoly c₁ - mkPoly c₂).roots.card := by
        calc agree.card = (agree.image α).card := (Finset.card_image_of_injective agree hα_inj).symm
          _ ≤ (mkPoly c₁ - mkPoly c₂).roots.toFinset.card := Finset.card_le_card hsub_roots
          _ ≤ (mkPoly c₁ - mkPoly c₂).roots.card := Multiset.toFinset_card_le _
      have h2 := Polynomial.card_roots' (mkPoly c₁ - mkPoly c₂)
      omega
    have hdist_eq : hammingDist (word c₁) (word c₂) = b - agree.card := by
      unfold hammingDist
      have hbij : (Finset.univ.filter (fun i : Fin k => word c₁ i ≠ word c₂ i)).card =
          (Finset.univ.filter (fun i : Fin b => (mkPoly c₁).eval (α i) ≠ (mkPoly c₂).eval (α i))).card := by
        refine Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp (hsub_b hi)).2⟩) ?_ ?_ ?_
        · intro i hi
          have hlt := (Finset.mem_filter.mp (hsub_b hi)).2
          have hne' := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro heq
          apply hne'
          simp [word, hlt, heq]
        · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val (n := b)) h)
        · intro i hi
          have hne' := (Finset.mem_filter.mp hi).2
          refine ⟨⟨i.1, lt_of_lt_of_le i.2 hbk⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, word, i.2, ↓reduceDIte]
          intro heq
          apply hne'
          exact eF.injective (Fin.ext (congrArg (Fin.val (n := q)) heq))
      rw [hbij]
      have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin b)))
        (p := fun i : Fin b => (mkPoly c₁).eval (α i) = (mkPoly c₂).eval (α i))
      simp only [Finset.card_univ, Fintype.card_fin, ← ne_eq] at hcomp
      dsimp only [agree]
      omega
    exact ⟨by omega, hle_b⟩
  have hword_inj : Function.Injective word := by
    intro c₁ c₂ h
    by_contra hne
    have h1 := (hdist_in c₁ c₂ hne).1
    rw [h, hammingDist_self] at h1
    omega
  have hindep : IsIndepSet (hammingGraph k q D) (Finset.univ.image word) := by
    intro x hx y hy hadj
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c₂, -, rfl⟩ := Finset.mem_image.mp hy
    rcases hadj with ⟨hne, hmem⟩
    have hc_ne : c₁ ≠ c₂ := fun h => hne (congrArg word h)
    have hrange := hdist_in c₁ c₂ hc_ne
    exact hdisj (hammingDist (word c₁) (word c₂)) (Finset.mem_Icc.mpr hrange) hmem
  have hcard : q₀ ^ g ≤ indepNumber (hammingGraph k q D) := by
    have h1 : (Finset.univ.image word).card = q₀ ^ g := by
      rw [Finset.card_image_of_injective _ hword_inj, Finset.card_univ, Fintype.card_fun,
        hF_card, Fintype.card_fin]
    rw [← h1]
    exact card_le_indepNumber hindep
  have hq0_ge : (q : ℝ) / 2 ≤ (q₀ : ℝ) := by
    have hR : (q : ℝ) < 2 * (q₀ : ℝ) := by exact_mod_cast hq_lt
    linarith
  calc ((q : ℝ) / 2) ^ g ≤ (q₀ : ℝ) ^ g := pow_le_pow_left₀ (by positivity) hq0_ge g
    _ ≤ (indepNumber (hammingGraph k q D) : ℝ) := by exact_mod_cast hcard

/-! ## Stage 3: Telescoping Binomial Product & 3-Term AM–GM -/

/-- Elementary 3-term AM–GM: for `x, y, z ≥ 0`, `3 * (x * y * z)^(1/3) ≤ x + y + z`. -/
lemma three_term_amgm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    3 * (x * y * z) ^ ((1 : ℝ) / 3) ≤ x + y + z := by
  have h1 : (x * y * z) ^ ((1 : ℝ) / 3) ≤ (x + y + z) / 3 := by
    have hcube : (x * y * z) ≤ ((x + y + z) / 3) ^ 3 := by
      -- (a + b + c)^3 - 27 a b c = (1/2)(a + b + c)((a-b)^2 + (b-c)^2 + (c-a)^2) + ...
      -- Actually a^3 + b^3 + c^3 - 3 a b c = (a+b+c)/2 * ((a-b)^2 + (b-c)^2 + (c-a)^2) ≥ 0!
      -- Apply to a = x^(1/3), b = y^(1/3), c = z^(1/3)
      set a := x ^ ((1 : ℝ) / 3)
      set b := y ^ ((1 : ℝ) / 3)
      set c := z ^ ((1 : ℝ) / 3)
      have ha3 : a ^ 3 = x := by
        dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
      have hb3 : b ^ 3 = y := by
        dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
      have hc3 : c ^ 3 = z := by
        dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
      have hnn : 0 ≤ a + b + c := by positivity
      have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * a * b * c =
          (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by ring
      have hge : 3 * (a * b * c) ≤ x + y + z := by
        rw [← ha3, ← hb3, ← hc3]
        have : 0 ≤ (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 := by positivity
        linarith
      have hpow : (a * b * c) ^ 3 = x * y * z := by
        rw [mul_pow, mul_pow, ha3, hb3, hc3]
      rw [← hpow]
      have habc_le : a * b * c ≤ (x + y + z) / 3 := by linarith
      exact pow_le_pow_left₀ (by positivity) habc_le 3
    calc (x * y * z) ^ ((1 : ℝ) / 3)
        ≤ (((x + y + z) / 3) ^ 3) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hcube (by positivity)
      _ = (x + y + z) / 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  linarith

/-- Telescoping binomial product lower bound: for `d_0 = 0 < d_1 < ... < d_m` with every
gap `d_i - d_{i-1} ≤ g + 1`,
`∏_{i=1}^m choose d_i d_{i-1} ≥ (d_m / (e * (g + 1)))^{d_m}`. -/
lemma telescoping_binom_prod_ge (m g : ℕ) (d : Fin (m + 1) → ℕ)
    (hd0 : d 0 = 0) (hmono : StrictMono d)
    (hgap : ∀ l : Fin m, d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩ ≤ g + 1) :
    ((d (Fin.last m) : ℝ) / (Real.exp 1 * ((g : ℝ) + 1))) ^ (d (Fin.last m)) ≤
      ∏ l : Fin m, (Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) : ℝ) := by
  -- Identity: (∏ l, choose d_{l+1} d_l) * (∏ l, (d_{l+1} - d_l)!) = (d_m)!
  have htel : (∏ l : Fin m, Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩)) *
      (∏ l : Fin m, Nat.factorial (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩)) =
      Nat.factorial (d (Fin.last m)) := by
    induction m with
    | zero => simp [hd0]
    | succ m' ih =>
      -- Peel off the last factor l = Fin.last m'
      let d' : Fin (m' + 1) → ℕ := fun i => d ⟨i.1, by omega⟩
      have hih := ih d' hd0 (fun a b hab => hmono (Fin.lt_def.mpr hab))
        (fun l => hgap ⟨l.1, by omega⟩)
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      have hlast : Nat.choose (d (Fin.last (m' + 1))) (d ⟨m', by omega⟩) *
          Nat.factorial (d ⟨m', by omega⟩) *
          Nat.factorial (d (Fin.last (m' + 1)) - d ⟨m', by omega⟩) =
          Nat.factorial (d (Fin.last (m' + 1))) :=
        Nat.choose_mul_factorial_mul_factorial
          (hmono.monotone (Fin.le_def.mpr (by simp [Fin.last])))
      calc ((∏ l : Fin m', Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩)) *
              Nat.choose (d (Fin.last (m' + 1))) (d ⟨m', by omega⟩)) *
            ((∏ l : Fin m', Nat.factorial (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩)) *
              Nat.factorial (d (Fin.last (m' + 1)) - d ⟨m', by omega⟩))
          = ((∏ l : Fin m', Nat.choose (d' ⟨l.1 + 1, by omega⟩) (d' ⟨l.1, by omega⟩)) *
              (∏ l : Fin m', Nat.factorial (d' ⟨l.1 + 1, by omega⟩ - d' ⟨l.1, by omega⟩))) *
            (Nat.choose (d (Fin.last (m' + 1))) (d ⟨m', by omega⟩) *
              Nat.factorial (d (Fin.last (m' + 1)) - d ⟨m', by omega⟩)) := by ring
        _ = Nat.factorial (d ⟨m', by omega⟩) *
            (Nat.choose (d (Fin.last (m' + 1))) (d ⟨m', by omega⟩) *
              Nat.factorial (d (Fin.last (m' + 1)) - d ⟨m', by omega⟩)) := by rw [hih]; rfl
        _ = Nat.factorial (d (Fin.last (m' + 1))) := by rw [← hlast]; ring
  -- Bound ∏ (d_{l+1} - d_l)! ≤ (g + 1)^(d_m)
  have hsum_gaps : ∑ l : Fin m, (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩) = d (Fin.last m) := by
    clear htel
    induction m with
    | zero => simp [hd0]
    | succ m' ih =>
      let d' : Fin (m' + 1) → ℕ := fun i => d ⟨i.1, by omega⟩
      have hih := ih d' hd0 (fun a b hab => hmono (Fin.lt_def.mpr hab))
        (fun l => hgap ⟨l.1, by omega⟩)
      rw [Fin.sum_univ_castSucc]
      have hle : d ⟨m', by omega⟩ ≤ d (Fin.last (m' + 1)) :=
        hmono.monotone (Fin.le_def.mpr (by simp [Fin.last]))
      change (∑ l : Fin m', (d' ⟨l.1 + 1, by omega⟩ - d' ⟨l.1, by omega⟩)) +
        (d (Fin.last (m' + 1)) - d ⟨m', by omega⟩) = d (Fin.last (m' + 1))
      rw [hih]
      have hlast_eq : d' (Fin.last m') = d ⟨m', by omega⟩ := rfl
      rw [hlast_eq]
      omega
  have hden_le : (∏ l : Fin m, Nat.factorial (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩)) ≤
      (g + 1) ^ (d (Fin.last m)) := by
    rw [← hsum_gaps, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun l _ => ?_
    exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (hgap l) _)
  -- Bound (d_m / e)^{d_m} ≤ (d_m)! (from (d_m)^{d_m} / (d_m)! ≤ exp(d_m))
  have hfac_ge : ((d (Fin.last m) : ℝ) / Real.exp 1) ^ (d (Fin.last m)) ≤
      (Nat.factorial (d (Fin.last m)) : ℝ) := by
    have h1 := Real.pow_div_factorial_le_exp (d (Fin.last m) : ℝ) (Nat.cast_nonneg _) (d (Fin.last m))
    have h2 : Real.exp (d (Fin.last m) : ℝ) = (Real.exp 1) ^ (d (Fin.last m)) := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [h2, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))] at h1
    rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) _)]
    linarith
  have htelR : (∏ l : Fin m, (Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) : ℝ)) *
      (∏ l : Fin m, (Nat.factorial (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩) : ℝ)) =
      (Nat.factorial (d (Fin.last m)) : ℝ) := by
    have := congrArg (Nat.cast (R := ℝ)) htel
    simpa [Nat.cast_prod] using this
  have hden_pos : (0 : ℝ) < ∏ l : Fin m, (Nat.factorial (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩) : ℝ) :=
    Finset.prod_pos fun l _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hden_leR : (∏ l : Fin m, (Nat.factorial (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩) : ℝ)) ≤
      ((g : ℝ) + 1) ^ (d (Fin.last m)) := by
    have := Nat.cast_le (α := ℝ).mpr hden_le
    simpa [Nat.cast_prod] using this
  have hprod_eq : ∏ l : Fin m, (Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) : ℝ) =
      (Nat.factorial (d (Fin.last m)) : ℝ) /
        (∏ l : Fin m, (Nat.factorial (d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩) : ℝ)) :=
    eq_div_of_mul_eq hden_pos.ne' htelR
  rw [hprod_eq, div_pow, mul_pow, ← div_div]
  rw [div_pow] at hfac_ge
  exact div_le_div₀ (by positivity) hfac_ge hden_pos hden_leR

/-! ## Theorem 1 (`thm:universal-barrier`): Main Hamming & Johnson Universal Barrier -/

set_option maxHeartbeats 1600000 in
/-- Core Hamming-space version of Theorem 1:
for every `ε > 0`, there exists `N₀` such that for all `k ≥ 1`, `q ≥ 2`, `D : Finset ℕ`
with `N = q^k ≥ N₀`,
`(3^{2/3} - ε) * T_3(N) ≤ ln (α(H(k, q, D)) * ϑ(H(k, q, D)ᶜ))`. -/
theorem universal_barrier_hamming (hSDP : HammingSchemeSDP) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (k q : ℕ) (D : Finset ℕ),
      1 ≤ k → 2 ≤ q → N₀ ≤ q ^ k →
      ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) * T3 (q ^ k) ≤
        Real.log ((indepNumber (hammingGraph k q D) : ℝ) *
          lovaszTheta (hammingGraph k q D)ᶜ) := by
  intro ε hε
  obtain ⟨c_bin, k₀_bin, hc_bin, hbin⟩ := binary_dichotomy hSDP
  -- Choose S₀ large enough so all asymptotic error terms are bounded by ε
  have hlim_log43 : Filter.Tendsto (fun S : ℝ => (Real.log S) ^ ((4 : ℝ) / 3) / S ^ ((1 : ℝ) / 3))
      Filter.atTop (nhds 0) := by
    have h4 : Filter.Tendsto (fun S : ℝ => (Real.log S) ^ 4 / S) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
    have hcont : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
    have h1 := hcont.continuousAt.tendsto.comp h4
    rw [Real.zero_rpow (by norm_num)] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with S hS
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow (pow_nonneg (Real.log_nonneg hS.le) 4) (by linarith),
      ← Real.rpow_natCast (Real.log S) 4, ← Real.rpow_mul (Real.log_nonneg hS.le)]
    norm_num
  have hlim_ratio13 : Filter.Tendsto (fun S : ℝ => (Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3))
      Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
    have h1 := hcont.continuousAt.tendsto.comp
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0))
    rw [Real.zero_rpow (by norm_num)] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with S hS
    exact Real.div_rpow (Real.log_nonneg hS.le) (by linarith) _
  have hlim_ll : Filter.Tendsto (fun S : ℝ => (Real.log (Real.log S) + 10) / Real.log S)
      Filter.atTop (nhds 0) := by
    have hll : Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h10 : Filter.Tendsto (fun x : ℝ => (10 : ℝ) / x) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hsum : Filter.Tendsto (fun x : ℝ => (Real.log x + 10) / x) Filter.atTop (nhds (0 + 0)) := by
      simpa [add_div] using hll.add h10
    rw [add_zero] at hsum
    exact hsum.comp Real.tendsto_log_atTop
  -- Define explicit vanishing error functions η₁(S), η₂(S), η₃(S)
  let η₁ : ℝ → ℝ := fun S => (24 / c_bin) * ((Real.log S) ^ ((4 : ℝ) / 3) / S ^ ((1 : ℝ) / 3))
  let η₂ : ℝ → ℝ := fun S => 10 * ((Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3))
  let η₃ : ℝ → ℝ := fun S => (Real.log (Real.log S) + 10) / Real.log S
  have hη₁_lim : Filter.Tendsto η₁ Filter.atTop (nhds 0) := by
    simpa [η₁] using hlim_log43.const_mul (24 / c_bin)
  have hη₂_lim : Filter.Tendsto η₂ Filter.atTop (nhds 0) := by
    simpa [η₂] using hlim_ratio13.const_mul 10
  have hη₃_lim : Filter.Tendsto η₃ Filter.atTop (nhds 0) := hlim_ll
  have hmain_lim : Filter.Tendsto
      (fun S : ℝ => 3 * ((1 - η₁ S) ^ 4 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) ^ ((1 : ℝ) / 3))
      Filter.atTop (nhds ((3 : ℝ) ^ ((2 : ℝ) / 3))) := by
    have hval : 3 * ((1 - 0) ^ 4 * (1 - 2 * 0) * (1 - 0) * (1 / 3 - 0)) ^ ((1 : ℝ) / 3) =
        (3 : ℝ) ^ ((2 : ℝ) / 3) := by
      simp only [sub_zero, one_pow, mul_zero, one_mul, one_div]
      rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 3), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      conv_lhs => arg 1; rw [← Real.rpow_one (3 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [← hval]
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hη₁_lim).pow 4
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub (hη₂_lim.const_mul 2)
    have h3 := (tendsto_const_nhds (x := (1 : ℝ))).sub hη₂_lim
    have h4 := (tendsto_const_nhds (x := (1 / 3 : ℝ))).sub hη₃_lim
    have hprod := ((h1.mul h2).mul h3).mul h4
    exact (hprod.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by norm_num))).const_mul 3
  have hev : ∀ᶠ S : ℝ in Filter.atTop,
      Real.exp 20 ≤ S ∧
      (k₀_bin : ℝ) ≤ (3 / c_bin) * (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3)) ∧
      η₁ S ≤ 1 / 10 ∧
      η₂ S ≤ 1 / 10 ∧
      η₃ S ≤ 1 / 10 ∧
      Real.exp 20 ≤ (c_bin / 6) * S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3) ∧
      ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) ≤
        3 * ((1 - η₁ S) ^ 4 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) ^ ((1 : ℝ) / 3) := by
    have h1 := Filter.eventually_ge_atTop (Real.exp 20)
    have h2 : ∀ᶠ S : ℝ in Filter.atTop,
        (k₀_bin : ℝ) ≤ (3 / c_bin) * (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3)) := by
      have ht : Filter.Tendsto (fun S : ℝ => (3 / c_bin) * S ^ ((2 : ℝ) / 3))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (div_pos (by norm_num) hc_bin)
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3))
      filter_upwards [ht.eventually_ge_atTop (k₀_bin : ℝ), Filter.eventually_ge_atTop (Real.exp 1)] with S hS hSe
      have hS_pos : 0 < S := lt_of_lt_of_le (Real.exp_pos 1) hSe
      have hlog1 : 1 ≤ Real.log S := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hSe
      have hrp1 : 1 ≤ (Real.log S) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hlog1 (by norm_num)
      have hnn : 0 ≤ (3 / c_bin) * S ^ ((2 : ℝ) / 3) := by positivity
      calc (k₀_bin : ℝ) ≤ (3 / c_bin) * S ^ ((2 : ℝ) / 3) := hS
        _ ≤ (3 / c_bin) * S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3) := le_mul_of_one_le_right hnn hrp1
        _ = (3 / c_bin) * (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3)) := by ring
    have h3 : ∀ᶠ S : ℝ in Filter.atTop, η₁ S ≤ 1 / 10 := by
      filter_upwards [hη₁_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with S hS using hS.le
    have h4 : ∀ᶠ S : ℝ in Filter.atTop, η₂ S ≤ 1 / 10 := by
      filter_upwards [hη₂_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with S hS using hS.le
    have h5 : ∀ᶠ S : ℝ in Filter.atTop, η₃ S ≤ 1 / 10 := by
      filter_upwards [hη₃_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))] with S hS using hS.le
    have h6 : ∀ᶠ S : ℝ in Filter.atTop,
        Real.exp 20 ≤ (c_bin / 6) * S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3) := by
      filter_upwards [hlim_ratio13.eventually (gt_mem_nhds (show (0 : ℝ) < c_bin / (6 * Real.exp 20) by positivity)),
        Filter.eventually_gt_atTop (1 : ℝ)] with S hS hS1
      have hpos : 0 < (Real.log S) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (Real.log_pos hS1) _
      have hSpos : 0 < S ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by linarith) _
      rw [le_div_iff₀ hpos]
      rw [div_lt_iff₀ hSpos] at hS
      have hmul := mul_le_mul_of_nonneg_left hS.le (by positivity : (0 : ℝ) ≤ 6 * Real.exp 20)
      have hcancel : 6 * Real.exp 20 * (c_bin / (6 * Real.exp 20) * S ^ ((1 : ℝ) / 3)) =
          c_bin * S ^ ((1 : ℝ) / 3) := by field_simp [(Real.exp_pos 20).ne']
      linarith
    have h7 : ∀ᶠ S : ℝ in Filter.atTop,
        ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) ≤
          3 * ((1 - η₁ S) ^ 4 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) ^ ((1 : ℝ) / 3) := by
      filter_upwards [hmain_lim.eventually (lt_mem_nhds (by linarith : (3 : ℝ) ^ ((2 : ℝ) / 3) - ε < (3 : ℝ) ^ ((2 : ℝ) / 3)))]
        with S hS using hS.le
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with S h1 h2 h3 h4 h5 h6 h7 using ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  refine ⟨Nat.ceil (Real.exp (max S₀ 100)) + 1, fun k q D hk hq hN => ?_⟩
  set N := q ^ k
  set S := Real.log (N : ℝ)
  have hS_ge : max S₀ 100 ≤ S := by
    have h1 : Real.exp (max S₀ 100) ≤ (N : ℝ) := by
      have h2 : (Nat.ceil (Real.exp (max S₀ 100)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
      exact (Nat.le_ceil _).trans h2
    calc max S₀ 100 = Real.log (Real.exp (max S₀ 100)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨hS_exp20, hk0_le, hη₁_le, hη₂_le, hη₃_le, hX_large, hS_final⟩ :=
    hS₀ S ((le_max_left _ _).trans hS_ge)
  have hS_pos : 0 < S := by linarith [(le_max_right S₀ 100).trans hS_ge]
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith [(le_max_right S₀ 100).trans hS_ge])
  have hlogS_ge20 : 20 ≤ Real.log S := by
    calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
      _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
  have hT3_eq : T3 N = S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3) := rfl
  have hT3_pos : 0 < T3 N := mul_pos (Real.rpow_pos_of_pos hS_pos _) (Real.rpow_pos_of_pos hlogS_pos _)
  set H := hammingGraph k q D
  have : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have halpha_ge1 : (1 : ℝ) ≤ (indepNumber H : ℝ) := by exact_mod_cast one_le_indepNumber H
  have htheta_ge1 : (1 : ℝ) ≤ lovaszTheta Hᶜ :=
    le_trans (by exact_mod_cast one_le_indepNumber Hᶜ) (indepNumber_le_lovaszTheta Hᶜ)
  set A := Real.log (indepNumber H : ℝ)
  set B := Real.log (lovaszTheta Hᶜ)
  have hA_nn : 0 ≤ A := Real.log_nonneg halpha_ge1
  have hB_nn : 0 ≤ B := Real.log_nonneg htheta_ge1
  have hAB_eq : Real.log ((indepNumber H : ℝ) * lovaszTheta Hᶜ) = A + B :=
    Real.log_mul (by linarith) (by linarith)
  rw [hAB_eq]
  -- If A + B ≥ 3 * T3 N, we are done immediately since 3^{2/3} < 3!
  by_cases hbig : 3 * T3 N ≤ A + B
  · have h323_lt : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
      calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    nlinarith
  push_neg at hbig
  -- Step 1: Bound k ≤ (3 / c_bin) * T3 N via Lemma 1 (binary_dichotomy)
  have hk_le : (k : ℝ) ≤ (3 / c_bin) * T3 N := by
    by_cases hk_small : k < k₀_bin
    · exact (by exact_mod_cast hk_small.le : (k : ℝ) ≤ (k₀_bin : ℝ)).trans hk0_le
    · push_neg at hk_small
      have hbd := hbin k q D hk_small hq
      rw [hAB_eq] at hbd
      rw [div_mul_eq_mul_div, le_div_iff₀ hc_bin]
      nlinarith
  -- Step 2: Lower bound k ≥ S / (3 * T3 N)
  have hq_le_prod : (q : ℝ) ≤ (indepNumber H : ℝ) * lovaszTheta Hᶜ := by
    let φ : Fin q → (Fin k → Fin q) := fun a i => if i.1 = 0 then a else ⟨0, by omega⟩
    have hφ_inj : Function.Injective φ := fun a b h => by
      have := congrFun h ⟨0, hk⟩; simpa [φ] using this
    have hφ_dist : ∀ a b : Fin q, a ≠ b → hammingDist (φ a) (φ b) = 1 := by
      intro a b hab
      unfold hammingDist
      have hset : Finset.univ.filter (fun i : Fin k => φ a i ≠ φ b i) = {⟨0, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, φ]
        constructor
        · intro h; by_cases hi : i.1 = 0
          · exact Fin.ext hi
          · simp [hi] at h
        · intro h; subst h; simp [hab]
      rw [hset, Finset.card_singleton]
    by_cases h1D : 1 ∈ D
    · have hindep : IsIndepSet Hᶜ (Finset.univ.image φ) := by
        intro x hx y hy hadj
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
        simp only [SimpleGraph.compl_adj] at hadj
        have hab : a ≠ b := fun h => hadj.1 (congrArg φ h)
        exact hadj.2 ⟨hadj.1, by rw [hφ_dist a b hab]; exact h1D⟩
      have hq_le_th : (q : ℝ) ≤ lovaszTheta Hᶜ := by
        have h1 : q ≤ indepNumber Hᶜ := by
          have hc : (Finset.univ.image φ).card = q := by
            rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
          have := card_le_indepNumber hindep
          omega
        exact (by exact_mod_cast h1 : (q : ℝ) ≤ (indepNumber Hᶜ : ℝ)).trans (indepNumber_le_lovaszTheta Hᶜ)
      nlinarith
    · have hindep : IsIndepSet H (Finset.univ.image φ) := by
        intro x hx y hy hadj
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
        have hab : a ≠ b := fun h => hadj.1 (congrArg φ h)
        have h2 := hadj.2
        rw [hφ_dist a b hab] at h2
        exact h1D h2
      have hq_le_al : (q : ℝ) ≤ (indepNumber H : ℝ) := by
        have hc : (Finset.univ.image φ).card = q := by
          rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, Fintype.card_fin]
        have h1 : q ≤ indepNumber H := by have := card_le_indepNumber hindep; omega
        exact_mod_cast h1
      nlinarith
  have hlogq_le : Real.log (q : ℝ) ≤ 3 * T3 N := by
    have h1 := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hq_le_prod
    rw [hAB_eq] at h1; linarith
  have hS_eq_klogq : S = (k : ℝ) * Real.log (q : ℝ) := by
    dsimp only [S, N]; rw [Nat.cast_pow, Real.log_pow]
  have hk_ge : S / (3 * T3 N) ≤ (k : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    calc S = (k : ℝ) * Real.log (q : ℝ) := hS_eq_klogq
      _ ≤ (k : ℝ) * (3 * T3 N) := mul_le_mul_of_nonneg_left hlogq_le (Nat.cast_nonneg k)
  have hST3 : S / T3 N = (S / Real.log S) ^ ((1 : ℝ) / 3) := by
    rw [hT3_eq, Real.div_rpow hS_pos.le hlogS_pos.le]
    have h1 : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add hS_pos]; norm_num
    conv_lhs => arg 1; rw [h1]
    field_simp [(Real.rpow_pos_of_pos hS_pos _).ne', (Real.rpow_pos_of_pos hlogS_pos _).ne']
  have hk_ge3 : 3 ≤ k := by
    have h1 : (3 : ℝ) ≤ S / (3 * T3 N) := by
      rw [le_div_iff₀ (by positivity)]
      have h2 : 9 * T3 N ≤ S := by
        have h3 : (Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3) ≤ 1 / 100 := by
          dsimp only [η₂] at hη₂_le; linarith
        have h4 : (Real.log S) ^ ((1 : ℝ) / 3) ≤ (1 / 100) * S ^ ((1 : ℝ) / 3) :=
          (div_le_iff₀ (Real.rpow_pos_of_pos hS_pos _)).mp h3
        have h5 : S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) = S := by
          rw [← Real.rpow_add hS_pos]; norm_num
        rw [hT3_eq]
        nlinarith [Real.rpow_pos_of_pos hS_pos ((2 : ℝ) / 3)]
      linarith
    have h2 : (3 : ℝ) ≤ (k : ℝ) := h1.trans hk_ge
    exact_mod_cast h2
  set Q : ℝ := (q : ℝ) - 1
  have hQ_pos : 0 < Q := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  set X : ℝ := Real.log Q
  have hlogq_ge : (c_bin / 3) * (S / Real.log S) ^ ((1 : ℝ) / 3) ≤ Real.log (q : ℝ) := by
    have h1 : S / ((3 / c_bin) * T3 N) ≤ Real.log (q : ℝ) := by
      rw [div_le_iff₀ (by positivity), hS_eq_klogq, mul_comm (Real.log (q : ℝ))]
      exact mul_le_mul_of_nonneg_right hk_le (Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ q)))
    have h2 : S / ((3 / c_bin) * T3 N) = (c_bin / 3) * (S / T3 N) := by field_simp [hc_bin.ne']
    rw [h2, hST3] at h1; exact h1
  have hX_ge_half : (c_bin / 6) * S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3) ≤ X := by
    have hq_ge2Q : (q : ℝ) / 2 ≤ Q := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hX_ge : Real.log (q : ℝ) - Real.log 2 ≤ X := by
      have := Real.log_le_log (by positivity) hq_ge2Q
      rwa [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (by norm_num)] at this
    rw [Real.div_rpow hS_pos.le hlogS_pos.le] at hlogq_ge
    have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hexp20_ge : (2 : ℝ) ≤ Real.exp 20 := by
      have h1 := Real.add_one_le_exp (20 : ℝ); linarith
    have h2eq : (c_bin / 3) * (S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) =
        2 * ((c_bin / 6) * S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) := by ring
    linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 20) (hX_large.trans hX_ge_half)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log S := by
    have hk_le_S : (k : ℝ) ≤ S := by
      have h3 : 3 * (Real.log S) ^ ((1 : ℝ) / 3) ≤ c_bin * S ^ ((1 : ℝ) / 3) := by
        have hpos : 0 < (Real.log S) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlogS_pos _
        have h := (le_div_iff₀ hpos).mp hX_large
        have hexp20 : (18 : ℝ) ≤ Real.exp 20 := by linarith [Real.add_one_le_exp (20 : ℝ)]
        have h1 : 18 * (Real.log S) ^ ((1 : ℝ) / 3) ≤ (c_bin / 6) * S ^ ((1 : ℝ) / 3) :=
          (mul_le_mul_of_nonneg_right hexp20 hpos.le).trans h
        linarith
      have h5 : S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) = S := by rw [← Real.rpow_add hS_pos]; norm_num
      have h2 : (3 / c_bin) * T3 N ≤ S := by
        rw [hT3_eq]
        have hmul := mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hS_pos ((2 : ℝ) / 3)).le
        rw [div_mul_eq_mul_div, div_le_iff₀ hc_bin]
        calc 3 * (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3))
            = S ^ ((2 : ℝ) / 3) * (3 * (Real.log S) ^ ((1 : ℝ) / 3)) := by ring
          _ ≤ S ^ ((2 : ℝ) / 3) * (c_bin * S ^ ((1 : ℝ) / 3)) := hmul
          _ = (S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3)) * c_bin := by ring
          _ = S * c_bin := by rw [h5]
      exact hk_le.trans h2
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) hk_le_S
  -- Show 4 * log k ≤ η₁(S) * X (hence ≤ X / 10, so Q ≥ k^4 and X - 4 log k ≥ (1 - η₁ S) * X!)
  have h4logk_le : 4 * Real.log (k : ℝ) ≤ η₁ S * X := by
    have h1 : 4 * Real.log S ≤ η₁ S * ((c_bin / 6) * S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) := by
      dsimp only [η₁]
      have hpos1 : 0 < S ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hS_pos _
      have hpos2 : 0 < (Real.log S) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hlogS_pos _
      have hpow : (Real.log S) ^ ((4 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3) = Real.log S := by
        rw [← Real.rpow_sub hlogS_pos]; norm_num
      have hrhs : (24 / c_bin) * ((Real.log S) ^ ((4 : ℝ) / 3) / S ^ ((1 : ℝ) / 3)) *
          ((c_bin / 6) * S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) =
          4 * ((Real.log S) ^ ((4 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) := by
        field_simp [hc_bin.ne', hpos1.ne', hpos2.ne']; ring
      rw [hrhs, hpow]
    have hη₁_nn : 0 ≤ η₁ S := by dsimp only [η₁]; positivity
    calc 4 * Real.log (k : ℝ) ≤ 4 * Real.log S := by linarith
      _ ≤ η₁ S * ((c_bin / 6) * S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) := h1
      _ ≤ η₁ S * X := mul_le_mul_of_nonneg_left hX_ge_half hη₁_nn
  have hlog2_le : Real.log 2 ≤ η₁ S * X := by
    have hln2 : Real.log 2 ≤ 4 * Real.log (k : ℝ) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      have := Real.log_le_log (by norm_num) hk2
      linarith [Real.log_pos one_lt_two]
    exact hln2.trans h4logk_le
  have hQ_ge_k4 : (k : ℝ) ^ 4 ≤ Q := by
    have h4 : 4 * Real.log (k : ℝ) ≤ X := by nlinarith
    calc (k : ℝ) ^ 4 = Real.exp (Real.log ((k : ℝ) ^ 4)) := (Real.exp_log (by positivity)).symm
      _ = Real.exp (4 * Real.log (k : ℝ)) := by rw [Real.log_pow]; push_cast; rfl
      _ ≤ Real.exp X := Real.exp_le_exp.mpr h4
      _ = Q := Real.exp_log hQ_pos
  -- Step 3: Enumerate D ∩ Icc 1 k as strictly increasing d_0 = 0 < d_1 < ... < d_m ≤ k
  let D_valid : Finset ℕ := D.filter (fun x => 1 ≤ x ∧ x ≤ k)
  set m := D_valid.card
  let eD : Fin m ≃o D_valid := D_valid.orderIsoOfFin rfl
  let d : Fin (m + 1) → ℕ := fun i =>
    if h : i.1 = 0 then 0 else (eD ⟨i.1 - 1, by omega⟩).1
  have hd0 : d 0 = 0 := by simp [d]
  have hmono : StrictMono d := by
    intro i j hij
    dsimp only [d]
    split_ifs with hi hj
    · exfalso; exact ne_of_lt hij (Fin.ext (by omega))
    · have hmem := (eD ⟨j.1 - 1, by omega⟩).2
      exact (Finset.mem_filter.mp hmem).2.1
    · omega
    · exact eD.strictMono (by simp [Fin.lt_def]; omega)
  have hdD : ∀ i : Fin (m + 1), i ≠ 0 → d i ∈ D := by
    intro i hi
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    dsimp only [d]; simp only [hi0, ↓reduceDIte]
    exact (Finset.mem_filter.mp (eD ⟨i.1 - 1, by omega⟩).2).1
  have hdk : ∀ i : Fin (m + 1), d i ≤ k := by
    intro i; dsimp only [d]
    split_ifs
    · exact Nat.zero_le k
    · exact (Finset.mem_filter.mp (eD ⟨i.1 - 1, by omega⟩).2).2.2
  -- Apply Lemma 2 (arbitrary_D_psd_certificate)!
  have hpsd := arbitrary_D_psd_certificate hSDP k q m D d hk_ge3 hq hQ_ge_k4 hd0 hmono hdD hdk
  have hbm_le_theta : psdWeight k Q d (Fin.last m) ≤ lovaszTheta Hᶜ :=
    hpsd.1.trans hpsd.2
  -- Define longest missing gap g = max_{0 ≤ i ≤ m} (d_{i+1} - d_i - 1) where d_{m+1} = k + 1
  let dExt : ℕ → ℕ := fun i => if h : i ≤ m then d ⟨i, by omega⟩ else k + 1
  let gapVal : Fin (m + 1) → ℕ := fun i => dExt (i.1 + 1) - dExt i.1 - 1
  obtain ⟨i_max, -, hi_max⟩ := Finset.exists_max_image Finset.univ gapVal Finset.univ_nonempty
  set g := gapVal i_max
  -- Every gap is ≤ g, so k ≤ m + (m + 1) * g
  have hgap_le : ∀ l : Fin m, d ⟨l.1 + 1, by omega⟩ - d ⟨l.1, by omega⟩ ≤ g + 1 := by
    intro l
    have h1 : gapVal ⟨l.1, by omega⟩ ≤ g := hi_max ⟨l.1, by omega⟩ (Finset.mem_univ _)
    dsimp only [gapVal, dExt] at h1
    simp only [show l.1 + 1 ≤ m by omega, show l.1 ≤ m by omega, ↓reduceDIte] at h1
    omega
  have hlast_gap : k - d (Fin.last m) ≤ g := by
    have h1 : gapVal (Fin.last m) ≤ g := hi_max (Fin.last m) (Finset.mem_univ _)
    dsimp only [gapVal, dExt, Fin.last] at h1
    simp only [show ¬ m + 1 ≤ m by omega, le_rfl, ↓reduceDIte] at h1
    have hlast_eq : d ⟨m, by omega⟩ = d (Fin.last m) := rfl
    rw [hlast_eq] at h1
    omega
  have hk_le_mg : k ≤ m + (m + 1) * g := by
    have hsum : d (Fin.last m) ≤ m * (g + 1) := by
      have htel : ∀ n : ℕ, (hn : n ≤ m) → d ⟨n, by omega⟩ ≤ n * (g + 1) := by
        intro n hn
        induction n with
        | zero => simp [hd0]
        | succ n' ihn =>
          have h1 := ihn (by omega)
          have h2 := hgap_le ⟨n', by omega⟩
          dsimp only at h2
          rw [Nat.succ_mul]
          omega
      exact htel m le_rfl
    have h3 : k ≤ d (Fin.last m) + g := by omega
    nlinarith
  -- Step 4: Lower bound A ≥ g * (X - log 2) via Reed-Solomon gap code!
  have hA_ge_RS : (g : ℝ) * (X - Real.log 2) ≤ A := by
    by_cases hg0 : g = 0
    · rw [hg0, Nat.cast_zero, zero_mul]; exact hA_nn
    · have hg1 : 1 ≤ g := Nat.pos_of_ne_zero hg0
      set a_gap := dExt i_max.1 + 1
      set b_gap := dExt (i_max.1 + 1) - 1
      have hab : a_gap ≤ b_gap := by
        dsimp only [a_gap, b_gap, g, gapVal] at hg1 ⊢; omega
      have hbg_len : b_gap - a_gap + 1 = g := by
        dsimp only [a_gap, b_gap, g, gapVal] at hg1 ⊢; omega
      have hbk : b_gap ≤ k := by
        dsimp only [b_gap, dExt]
        split_ifs with h
        · exact (Nat.sub_le _ 1).trans (hdk ⟨i_max.1 + 1, by omega⟩)
        · omega
      have hdisj : ∀ x ∈ Finset.Icc a_gap b_gap, x ∉ D := by
        intro x hx hxD
        have hx' := Finset.mem_Icc.mp hx
        have hx_valid : x ∈ D_valid := Finset.mem_filter.mpr ⟨hxD, by omega, by omega⟩
        let idx := eD.symm ⟨x, hx_valid⟩
        have hidx_eq : d ⟨idx.1 + 1, by omega⟩ = x := by
          dsimp only [d]; simp [idx]
        have hgt_i : dExt i_max.1 < d ⟨idx.1 + 1, by omega⟩ := by
          rw [hidx_eq]; dsimp only [a_gap] at hx'; omega
        have hlt_i1 : d ⟨idx.1 + 1, by omega⟩ < dExt (i_max.1 + 1) := by
          rw [hidx_eq]; dsimp only [b_gap] at hx'
          dsimp only [dExt] at hx' ⊢
          split_ifs at hx' ⊢ with h
          · have hpos : 1 ≤ d ⟨i_max.1 + 1, by omega⟩ := by
              have := hmono (show (0 : Fin (m + 1)) < ⟨i_max.1 + 1, by omega⟩ by simp [Fin.lt_def])
              omega
            omega
          · omega
        have h1 : i_max.1 < idx.1 + 1 := by
          by_contra hc; push_neg at hc
          have hle := hmono.monotone (show (⟨idx.1 + 1, by omega⟩ : Fin (m + 1)) ≤ i_max from hc)
          dsimp only [dExt] at hgt_i
          simp only [show i_max.1 ≤ m by omega, ↓reduceDIte] at hgt_i
          have him : (⟨i_max.1, by omega⟩ : Fin (m + 1)) = i_max := Fin.eta i_max _
          rw [him] at hgt_i
          omega
        by_cases hm_eq : i_max.1 + 1 ≤ m
        · have h2 : idx.1 + 1 < i_max.1 + 1 := by
            by_contra hc; push_neg at hc
            have hle := hmono.monotone (show (⟨i_max.1 + 1, by omega⟩ : Fin (m + 1)) ≤ ⟨idx.1 + 1, by omega⟩ from hc)
            dsimp only [dExt] at hlt_i1
            simp only [hm_eq, ↓reduceDIte] at hlt_i1
            omega
          omega
        · omega
      have h2b_lt_q : 2 * b_gap < q := by
        have h1 : (2 * b_gap : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 * b_gap ≤ 2 * k)
        have h2 : 2 * (k : ℝ) < (k : ℝ) ^ 4 := by
          have hk3R : (3 : ℝ) ≤ k := by exact_mod_cast hk_ge3
          nlinarith [sq_nonneg ((k : ℝ) - 3)]
        have h3 : (2 * b_gap : ℝ) < (q : ℝ) := by linarith [hQ_ge_k4]
        exact_mod_cast h3
      have hrs := reed_solomon_gap_indep k q a_gap b_gap D (by omega) hab hbk h2b_lt_q hdisj
      rw [hbg_len] at hrs
      have hQ_le_q : Q / 2 ≤ (q : ℝ) / 2 := by linarith
      have h1 : (Q / 2) ^ g ≤ (indepNumber H : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hQ_le_q g).trans hrs
      have h2 := Real.log_le_log (pow_pos (by positivity) g) h1
      rw [Real.log_pow, Real.log_div hQ_pos.ne' (by norm_num)] at h2
      exact h2
  -- Step 5: Lower bound B via Lemma 2 + telescoping binomial product!
  have hprod_bij_eq :
      (∏ l ∈ Finset.range m, psdStep d l) =
        ∏ l : Fin m, (Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) : ℝ) := by
    refine Finset.prod_bij (fun l hl => (⟨l, Finset.mem_range.mp hl⟩ : Fin m)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro l₁ _ l₂ _ h; exact congrArg Fin.val h
    · intro l _; exact ⟨l.1, Finset.mem_range.mpr l.2, Fin.eta l _⟩
    · intro l hl
      have hl' := Finset.mem_range.mp hl
      simp [psdStep, hl']
  have hprod_ge1 : (1 : ℝ) ≤ ∏ l : Fin m, (Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) : ℝ) := by
    have hnat : 1 ≤ ∏ l : Fin m, Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) :=
      Finset.prod_pos fun l _ => Nat.choose_pos
        (hmono (show (⟨l.1, by omega⟩ : Fin (m + 1)) < ⟨l.1 + 1, by omega⟩ by simp [Fin.lt_def])).le
    simpa [Nat.cast_prod] using (Nat.one_le_cast (α := ℝ).mpr hnat)
  have hB_ge_PSD : (m : ℝ) * (X - 4 * Real.log (k : ℝ)) +
      (d (Fin.last m) : ℝ) * Real.log ((d (Fin.last m) : ℝ) / (Real.exp 1 * ((g : ℝ) + 1))) ≤ B := by
    have hlog := Real.log_le_log (psdWeight_pos k Q d hk hQ_pos hmono (Fin.last m)) hbm_le_theta
    unfold psdWeight at hlog
    simp only [Fin.val_last] at hlog
    rw [hprod_bij_eq] at hlog
    rw [Real.log_mul (by positivity) (lt_of_lt_of_le zero_lt_one hprod_ge1).ne',
      Real.log_pow, Real.log_div hQ_pos.ne' (by positivity), Real.log_pow] at hlog
    have htel := telescoping_binom_prod_ge m g d hd0 hmono hgap_le
    by_cases hdm0 : d (Fin.last m) = 0
    · rw [hdm0, Nat.cast_zero, zero_mul, add_zero]
      have hlog_nn : 0 ≤ Real.log (∏ l : Fin m, (Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) : ℝ)) :=
        Real.log_nonneg hprod_ge1
      push_cast at hlog
      linarith
    · have hdm_pos : (0 : ℝ) < d (Fin.last m) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdm0)
      have hlog_tel := Real.log_le_log (pow_pos (div_pos hdm_pos (by positivity)) _) htel
      rw [Real.log_pow] at hlog_tel
      push_cast at hlog
      linarith
  -- Step 6: Finish with 3-term AM-GM!
  have hkX_ge : (1 - η₁ S) * S ≤ (k : ℝ) * X := by
    have hq_ge2Q : (q : ℝ) / 2 ≤ Q := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have hX_ge : Real.log (q : ℝ) - Real.log 2 ≤ X := by
      have := Real.log_le_log (by positivity) hq_ge2Q
      rwa [Real.log_div (Nat.cast_pos.mpr (by omega)).ne' (by norm_num)] at this
    have h1 : S - (k : ℝ) * Real.log 2 ≤ (k : ℝ) * X := by
      rw [hS_eq_klogq]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h2 : (k : ℝ) * Real.log 2 ≤ η₁ S * S := by
      have h3 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (η₁ S * X) :=
        mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg k)
      have hX_le : X ≤ Real.log (q : ℝ) := Real.log_le_log hQ_pos (by linarith)
      have hkX_le : (k : ℝ) * X ≤ S := by
        rw [hS_eq_klogq]; exact mul_le_mul_of_nonneg_left hX_le (Nat.cast_nonneg k)
      have hη₁_nn : 0 ≤ η₁ S := by dsimp only [η₁]; positivity
      nlinarith
    linarith
  have hA_simp : (1 - η₁ S) * (g : ℝ) * X ≤ A := by
    have : (1 - η₁ S) * X ≤ X - Real.log 2 := by linarith
    calc (1 - η₁ S) * (g : ℝ) * X = (g : ℝ) * ((1 - η₁ S) * X) := by ring
      _ ≤ (g : ℝ) * (X - Real.log 2) := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg g)
      _ ≤ A := hA_ge_RS
  have hB_m : (1 - η₁ S) * (m : ℝ) * X ≤ B := by
    have h1 : (1 - η₁ S) * X ≤ X - 4 * Real.log (k : ℝ) := by linarith
    have hlog := Real.log_le_log (psdWeight_pos k Q d hk hQ_pos hmono (Fin.last m)) hbm_le_theta
    unfold psdWeight at hlog
    simp only [Fin.val_last] at hlog
    rw [hprod_bij_eq] at hlog
    rw [Real.log_mul (by positivity) (lt_of_lt_of_le zero_lt_one hprod_ge1).ne',
      Real.log_pow, Real.log_div hQ_pos.ne' (by positivity), Real.log_pow] at hlog
    have hlog_nn : 0 ≤ Real.log (∏ l : Fin m, (Nat.choose (d ⟨l.1 + 1, by omega⟩) (d ⟨l.1, by omega⟩) : ℝ)) :=
      Real.log_nonneg hprod_ge1
    push_cast at hlog
    have hm1 : (1 - η₁ S) * (m : ℝ) * X ≤ (m : ℝ) * (X - 4 * Real.log (k : ℝ)) := by
      calc (1 - η₁ S) * (m : ℝ) * X = (m : ℝ) * ((1 - η₁ S) * X) := by ring
        _ ≤ (m : ℝ) * (X - 4 * Real.log (k : ℝ)) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
    linarith
  -- Deduce g ≤ η₂ S * k and m ≤ η₂ S * k
  have hg_le_k : (g : ℝ) ≤ η₂ S * (k : ℝ) := by
    have h1 : (g : ℝ) * ((1 - η₁ S) * X) ≤ 3 * T3 N := by linarith
    have h2 : (g : ℝ) * ((1 - η₁ S) ^ 2 * S) ≤ 3 * T3 N * (k : ℝ) := by
      calc (g : ℝ) * ((1 - η₁ S) ^ 2 * S)
          = (g : ℝ) * (1 - η₁ S) * ((1 - η₁ S) * S) := by ring
        _ ≤ (g : ℝ) * (1 - η₁ S) * ((k : ℝ) * X) :=
            mul_le_mul_of_nonneg_left hkX_ge (mul_nonneg (Nat.cast_nonneg g) (by linarith))
        _ = (k : ℝ) * ((g : ℝ) * ((1 - η₁ S) * X)) := by ring
        _ ≤ (k : ℝ) * (3 * T3 N) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ = 3 * T3 N * (k : ℝ) := by ring
    have h3 : (g : ℝ) ≤ (3 / (1 - η₁ S) ^ 2) * (T3 N / S) * (k : ℝ) := by
      have hden_pos : 0 < (1 - η₁ S) ^ 2 * S := mul_pos (pow_pos (by linarith) 2) hS_pos
      have := (le_div_iff₀ hden_pos).mpr h2
      convert this using 1; field_simp [hS_pos.ne', (by linarith : 1 - η₁ S ≠ 0)]
    have hTS : T3 N / S = (Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3) := by
      rw [hT3_eq]
      have h1' : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
      conv_lhs => arg 2; rw [h1']
      field_simp [(Real.rpow_pos_of_pos hS_pos _).ne']
    have hcoeff : 3 / (1 - η₁ S) ^ 2 ≤ 10 := by
      have hden : (81 : ℝ) / 100 ≤ (1 - η₁ S) ^ 2 := by nlinarith only [hη₁_le]
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hTS] at h3
    dsimp only [η₂]
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (Nat.cast_nonneg k))
  have hm_le_k : (m : ℝ) ≤ η₂ S * (k : ℝ) := by
    have h1 : (m : ℝ) * ((1 - η₁ S) * X) ≤ 3 * T3 N := by linarith
    have h2 : (m : ℝ) * ((1 - η₁ S) ^ 2 * S) ≤ 3 * T3 N * (k : ℝ) := by
      calc (m : ℝ) * ((1 - η₁ S) ^ 2 * S)
          = (m : ℝ) * (1 - η₁ S) * ((1 - η₁ S) * S) := by ring
        _ ≤ (m : ℝ) * (1 - η₁ S) * ((k : ℝ) * X) :=
            mul_le_mul_of_nonneg_left hkX_ge (mul_nonneg (Nat.cast_nonneg m) (by linarith))
        _ = (k : ℝ) * ((m : ℝ) * ((1 - η₁ S) * X)) := by ring
        _ ≤ (k : ℝ) * (3 * T3 N) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        _ = 3 * T3 N * (k : ℝ) := by ring
    have h3 : (m : ℝ) ≤ (3 / (1 - η₁ S) ^ 2) * (T3 N / S) * (k : ℝ) := by
      have hden_pos : 0 < (1 - η₁ S) ^ 2 * S := mul_pos (pow_pos (by linarith) 2) hS_pos
      have := (le_div_iff₀ hden_pos).mpr h2
      convert this using 1; field_simp [hS_pos.ne', (by linarith : 1 - η₁ S ≠ 0)]
    have hTS : T3 N / S = (Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3) := by
      rw [hT3_eq]
      have h1' : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
      conv_lhs => arg 2; rw [h1']
      field_simp [(Real.rpow_pos_of_pos hS_pos _).ne']
    have hcoeff : 3 / (1 - η₁ S) ^ 2 ≤ 10 := by
      have hden : (81 : ℝ) / 100 ≤ (1 - η₁ S) ^ 2 := by nlinarith only [hη₁_le]
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hTS] at h3
    dsimp only [η₂]
    exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (Nat.cast_nonneg k))
  -- From k ≤ m + (m + 1) * g and g, m ≤ (1/10) k: g ≥ 1, m ≥ 1, m * g ≥ (1 - 2 η₂ S) * k, d_m ≥ (1 - η₂ S) * k
  have hg_pos : 0 < (g : ℝ) := by
    by_contra hc; push_neg at hc
    have hg0 : g = 0 := by
      have : (g : ℝ) ≤ 0 := hc
      exact_mod_cast (le_antisymm this (Nat.cast_nonneg g))
    rw [hg0, mul_zero, add_zero] at hk_le_mg
    have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le_mg
    have hk_posR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    nlinarith only [this, hm_le_k, hη₂_le, hk_posR]
  have hmg_ge : (1 - 2 * η₂ S) * (k : ℝ) ≤ (m : ℝ) * (g : ℝ) := by
    have hk_le_mgR : (k : ℝ) ≤ (m : ℝ) + ((m : ℝ) + 1) * (g : ℝ) := by exact_mod_cast hk_le_mg
    linarith only [hk_le_mgR, hg_le_k, hm_le_k]
  have hdm_ge : (1 - η₂ S) * (k : ℝ) ≤ (d (Fin.last m) : ℝ) := by
    have h1 : (k : ℝ) - (d (Fin.last m) : ℝ) ≤ (g : ℝ) := by
      have : k ≤ d (Fin.last m) + g := by omega
      have hR : (k : ℝ) ≤ (d (Fin.last m) : ℝ) + (g : ℝ) := by exact_mod_cast this
      linarith only [hR]
    linarith only [h1, hg_le_k]
  set u : ℝ := (k : ℝ) / (g : ℝ)
  have hu_ge : (1 / η₂ S) ≤ u := by
    dsimp only [u]
    rw [div_le_div_iff₀ (by dsimp only [η₂]; positivity) hg_pos]
    linarith only [hg_le_k]
  have hlog_tel_ge' : (1 / 3 - η₃ S) * Real.log S ≤
      Real.log ((d (Fin.last m) : ℝ) / (Real.exp 1 * ((g : ℝ) + 1))) := by
    have hg1 : (1 : ℝ) ≤ (g : ℝ) := by
      have : 1 ≤ g := by
        by_contra hc; have : g = 0 := by omega
        rw [this, Nat.cast_zero] at hg_pos; exact lt_irrefl _ hg_pos
      exact_mod_cast this
    have he_lt3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
    have hden_le : Real.exp 1 * ((g : ℝ) + 1) ≤ 6 * (g : ℝ) := by nlinarith only [he_lt3, hg1]
    have hdm_half : (1 / 2 : ℝ) * (k : ℝ) ≤ (d (Fin.last m) : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith only [hdm_ge, hη₂_le, hk_nn]
    have hratio_ge : (1 / 12 : ℝ) * u ≤ (d (Fin.last m) : ℝ) / (Real.exp 1 * ((g : ℝ) + 1)) := by
      dsimp only [u]
      calc (1 / 12 : ℝ) * ((k : ℝ) / (g : ℝ)) = ((1 / 2 : ℝ) * (k : ℝ)) / (6 * (g : ℝ)) := by ring
        _ ≤ (d (Fin.last m) : ℝ) / (Real.exp 1 * ((g : ℝ) + 1)) :=
            div_le_div₀ (by positivity) hdm_half (by positivity) hden_le
    have hratio_S : (1 / 120 : ℝ) * (S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) ≤
        (d (Fin.last m) : ℝ) / (Real.exp 1 * ((g : ℝ) + 1)) := by
      have h1 : (1 / 120 : ℝ) * (S ^ ((1 : ℝ) / 3) / (Real.log S) ^ ((1 : ℝ) / 3)) = (1 / 12 : ℝ) * (1 / η₂ S) := by
        dsimp only [η₂]; field_simp [(Real.rpow_pos_of_pos hS_pos _).ne', (Real.rpow_pos_of_pos hlogS_pos _).ne']; ring
      rw [h1]
      exact (mul_le_mul_of_nonneg_left hu_ge (by norm_num)).trans hratio_ge
    have hlog := Real.log_le_log (by positivity) hratio_S
    rw [Real.log_mul (by norm_num) (by positivity),
      Real.log_div (Real.rpow_pos_of_pos hS_pos _).ne' (Real.rpow_pos_of_pos hlogS_pos _).ne',
      Real.log_rpow hS_pos, Real.log_rpow hlogS_pos] at hlog
    have hlog120 : -(10 : ℝ) ≤ Real.log (1 / 120 : ℝ) := by
      rw [one_div, Real.log_inv]
      have h120 : (120 : ℝ) ≤ Real.exp 10 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
        have : (2 : ℝ) ^ 10 ≤ Real.exp 10 := by
          calc (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h2e 10
            _ = Real.exp 10 := by rw [← Real.exp_nat_mul]; norm_num
        linarith only [this]
      have := Real.log_le_log (by norm_num) h120
      rw [Real.log_exp] at this; linarith only [this]
    have hll_nn : 0 ≤ Real.log (Real.log S) := Real.log_nonneg (by
      have h20 : (20 : ℝ) ≤ Real.log S := by
        calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
          _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
      linarith only [h20])
    have hη3_mul : η₃ S * Real.log S = Real.log (Real.log S) + 10 := by
      dsimp only [η₃]; exact div_mul_cancel₀ _ hlogS_pos.ne'
    linarith only [hlog, hlog120, hll_nn, hη3_mul]
  -- Apply 3-term AM-GM!
  let x_am := (1 - η₁ S) * (g : ℝ) * X
  let y_am := (1 - η₁ S) * ((1 - 2 * η₂ S) * u) * X
  let z_am := (1 - η₂ S) * (k : ℝ) * ((1 / 3 - η₃ S) * Real.log S)
  have hx_nn : 0 ≤ x_am := mul_nonneg (mul_nonneg (by linarith only [hη₁_le]) (Nat.cast_nonneg g)) hX_pos.le
  have hy_nn : 0 ≤ y_am := by
    dsimp only [y_am]
    exact mul_nonneg (mul_nonneg (by linarith only [hη₁_le]) (mul_nonneg (by linarith only [hη₂_le]) (by positivity))) hX_pos.le
  have hz_nn : 0 ≤ z_am := by
    dsimp only [z_am]
    exact mul_nonneg (mul_nonneg (by linarith only [hη₂_le]) (Nat.cast_nonneg k)) (mul_nonneg (by linarith only [hη₃_le]) hlogS_pos.le)
  have hsum_le_AB : x_am + y_am + z_am ≤ A + B := by
    have hm_ge_u : (1 - 2 * η₂ S) * u ≤ (m : ℝ) := by
      dsimp only [u]
      rw [mul_div_assoc', div_le_iff₀ hg_pos]
      exact hmg_ge
    have hB_y : y_am + z_am ≤ B := by
      have hy1 : y_am ≤ (m : ℝ) * (X - 4 * Real.log (k : ℝ)) := by
        calc y_am = ((1 - 2 * η₂ S) * u) * ((1 - η₁ S) * X) := by dsimp only [y_am]; ring
          _ ≤ (m : ℝ) * (X - 4 * Real.log (k : ℝ)) :=
              mul_le_mul hm_ge_u (by linarith only [h4logk_le])
                (mul_nonneg (by linarith only [hη₁_le]) hX_pos.le) (Nat.cast_nonneg m)
      have hz1 : z_am ≤ (d (Fin.last m) : ℝ) * Real.log ((d (Fin.last m) : ℝ) / (Real.exp 1 * ((g : ℝ) + 1))) := by
        exact mul_le_mul hdm_ge hlog_tel_ge' (mul_nonneg (by linarith only [hη₃_le]) hlogS_pos.le) (Nat.cast_nonneg _)
      linarith only [hy1, hz1, hB_ge_PSD]
    linarith only [hA_simp, hB_y]
  have hamgm := three_term_amgm x_am y_am z_am hx_nn hy_nn hz_nn
  have hprod_ge : ((1 - η₁ S) ^ 4 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) *
      (S ^ 2 * Real.log S) ≤ x_am * y_am * z_am := by
    have hgu : (g : ℝ) * u = (k : ℝ) := mul_div_cancel₀ _ hg_pos.ne'
    have hxyz : x_am * y_am * z_am =
        ((1 - η₁ S) ^ 2 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) *
        (((k : ℝ) * X) ^ 2 * Real.log S) := by
      dsimp only [x_am, y_am, z_am]
      have : (g : ℝ) * u = (k : ℝ) := hgu
      calc (1 - η₁ S) * (g : ℝ) * X * ((1 - η₁ S) * ((1 - 2 * η₂ S) * u) * X) *
            ((1 - η₂ S) * (k : ℝ) * ((1 / 3 - η₃ S) * Real.log S))
          = ((1 - η₁ S) ^ 2 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) *
            ((((g : ℝ) * u) * (k : ℝ) * X ^ 2) * Real.log S) := by ring
        _ = ((1 - η₁ S) ^ 2 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) *
            (((k : ℝ) * X) ^ 2 * Real.log S) := by rw [this]; ring
    rw [hxyz]
    have hkX_sq : (1 - η₁ S) ^ 2 * S ^ 2 ≤ ((k : ℝ) * X) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) hS_pos.le) hkX_ge 2
    have hfac_nn : 0 ≤ (1 - η₁ S) ^ 2 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by linarith)) (by linarith)
    calc ((1 - η₁ S) ^ 4 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) * (S ^ 2 * Real.log S)
        = ((1 - η₁ S) ^ 2 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) * (((1 - η₁ S) ^ 2 * S ^ 2) * Real.log S) := by ring
      _ ≤ ((1 - η₁ S) ^ 2 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) * (((k : ℝ) * X) ^ 2 * Real.log S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkX_sq hlogS_pos.le) hfac_nn
  have hrpow_T3 : (S ^ 2 * Real.log S) ^ ((1 : ℝ) / 3) = T3 N := by
    rw [Real.mul_rpow (sq_nonneg S) hlogS_pos.le, ← Real.rpow_natCast S 2, ← Real.rpow_mul hS_pos.le, hT3_eq]
    norm_num
  have h1 : 3 * ((1 - η₁ S) ^ 4 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S)) ^ ((1 : ℝ) / 3) * T3 N ≤
      3 * (x_am * y_am * z_am) ^ ((1 : ℝ) / 3) := by
    have hcoeff_nn : 0 ≤ (1 - η₁ S) ^ 4 * (1 - 2 * η₂ S) * (1 - η₂ S) * (1 / 3 - η₃ S) :=
      mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (by linarith only [hη₁_le]) 4)
        (by linarith only [hη₂_le])) (by linarith only [hη₂_le])) (by linarith only [hη₃_le])
    rw [← hrpow_T3, mul_assoc, ← Real.mul_rpow hcoeff_nn (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg hcoeff_nn (by positivity)) hprod_ge (by positivity)) (by norm_num)
  exact (mul_le_mul_of_nonneg_right hS_final hT3_pos.le).trans (h1.trans (hamgm.trans hsum_le_AB))

/-- **Theorem 1 (`thm:universal-barrier`) for generalized Johnson graphs `J(r, k, D)`**:
for every `ε > 0`, there exists `N₀` such that for all `1 ≤ k`, `2 * k ≤ r`, `D : Finset ℕ`
with `N = choose r k ≥ N₀`,
`(3^{2/3} - ε) * T_3(N) ≤ ln (α(J(r, k, D)) * ϑ(J(r, k, D)ᶜ))`. -/
theorem universal_barrier_johnson (hSDP : HammingSchemeSDP) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (r k : ℕ) (D : Finset ℕ),
      1 ≤ k → 2 * k ≤ r → N₀ ≤ Nat.choose r k →
      ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) * T3 (Nat.choose r k) ≤
        Real.log ((indepNumber (johnsonGraph r k D) : ℝ) *
          lovaszTheta (johnsonGraph r k D)ᶜ) := by
  intro ε hε
  by_cases hε_big : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ ε
  · refine ⟨10, fun r k D hk hr hN => ?_⟩
    have : Nonempty (JohnsonVertex r k) := by
      obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin r))) (n := k) (by simp; omega)
      exact ⟨⟨s, hs⟩⟩
    have h1 : (1 : ℝ) ≤ (indepNumber (johnsonGraph r k D) : ℝ) := by exact_mod_cast one_le_indepNumber _
    have h2 : (1 : ℝ) ≤ lovaszTheta (johnsonGraph r k D)ᶜ :=
      (by exact_mod_cast one_le_indepNumber _ : (1 : ℝ) ≤ _).trans (indepNumber_le_lovaszTheta _)
    have hlog_nn : 0 ≤ Real.log ((indepNumber (johnsonGraph r k D) : ℝ) * lovaszTheta (johnsonGraph r k D)ᶜ) :=
      Real.log_nonneg (by nlinarith)
    have hT3_nn : 0 ≤ T3 (Nat.choose r k) := by
      unfold T3
      have hN1 : (1 : ℝ) ≤ (Nat.choose r k : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.choose r k)
      exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1) _) (Real.rpow_nonneg (Real.log_nonneg (by
        have h10 : (10 : ℝ) ≤ (Nat.choose r k : ℝ) := by exact_mod_cast hN
        have he : Real.exp 1 ≤ 10 := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Nat.choose r k : ℝ) := Real.log_le_log (Real.exp_pos 1) (he.trans h10))) _)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hT3_nn).trans hlog_nn
  have hε_small : ε < (3 : ℝ) ^ ((2 : ℝ) / 3) := lt_of_not_ge hε_big
  obtain ⟨c_bin, k₀_bin, hc_bin, hbin⟩ := binary_dichotomy hSDP
  obtain ⟨N₀_H, hH_barrier⟩ := universal_barrier_hamming hSDP (ε / 2) (by linarith)
  -- Choose S₀ large enough that if k ≤ (3 / c_bin) * T3(N), then
  -- S_H ≥ S - k * log(2e) ≥ (1 - δ) * S so T3(N_H) ≥ (1 - ε / 10) * T3(N) and N_H ≥ N₀_H!
  have hlim_ratio : Filter.Tendsto (fun S : ℝ => (Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3))
      Filter.atTop (nhds 0) := by
    have hcont : Continuous (fun x : ℝ => x ^ ((1 : ℝ) / 3)) :=
      continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
    have h1 := hcont.continuousAt.tendsto.comp
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Filter.Tendsto (fun S : ℝ => Real.log S / S) Filter.atTop (nhds 0))
    rw [Real.zero_rpow (by norm_num)] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with S hS
    exact Real.div_rpow (Real.log_nonneg hS.le) (by linarith) _
  let δ_fn : ℝ → ℝ := fun S => (3 * Real.log (2 * Real.exp 1) / c_bin) * ((Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3))
  have hδ_lim : Filter.Tendsto δ_fn Filter.atTop (nhds 0) := by
    simpa [δ_fn] using hlim_ratio.const_mul (3 * Real.log (2 * Real.exp 1) / c_bin)
  have hev : ∀ᶠ S : ℝ in Filter.atTop,
      Real.exp 20 ≤ S ∧
      (k₀_bin : ℝ) ≤ (3 / c_bin) * (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3)) ∧
      δ_fn S ≤ 1 / 2 ∧
      Real.log (max (N₀_H : ℝ) 1) + 1 ≤ (1 - δ_fn S) * S ∧
      ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) ≤
        ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2) * (1 - δ_fn S) ^ ((2 : ℝ) / 3) * (1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3) := by
    have h1 := Filter.eventually_ge_atTop (Real.exp 20)
    have h2 : ∀ᶠ S : ℝ in Filter.atTop,
        (k₀_bin : ℝ) ≤ (3 / c_bin) * (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3)) := by
      have ht : Filter.Tendsto (fun S : ℝ => (3 / c_bin) * S ^ ((2 : ℝ) / 3))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (div_pos (by norm_num) hc_bin)
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3))
      filter_upwards [ht.eventually_ge_atTop (k₀_bin : ℝ), Filter.eventually_ge_atTop (Real.exp 1)] with S hS hSe
      have hS_pos : 0 < S := lt_of_lt_of_le (Real.exp_pos 1) hSe
      have hlog1 : 1 ≤ Real.log S := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hSe
      have hrp1 : 1 ≤ (Real.log S) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hlog1 (by norm_num)
      have hnn : 0 ≤ (3 / c_bin) * S ^ ((2 : ℝ) / 3) := by positivity
      calc (k₀_bin : ℝ) ≤ (3 / c_bin) * S ^ ((2 : ℝ) / 3) := hS
        _ ≤ (3 / c_bin) * S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3) := le_mul_of_one_le_right hnn hrp1
        _ = (3 / c_bin) * (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3)) := by ring
    have h3 : ∀ᶠ S : ℝ in Filter.atTop, δ_fn S ≤ 1 / 2 := by
      filter_upwards [hδ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with S hS using hS.le
    have h4 : ∀ᶠ S : ℝ in Filter.atTop, Real.log (max (N₀_H : ℝ) 1) + 1 ≤ (1 - δ_fn S) * S := by
      filter_upwards [h3, Filter.eventually_ge_atTop (2 * (Real.log (max (N₀_H : ℝ) 1) + 1))] with S hδ hS
      have hnn : 0 ≤ Real.log (max (N₀_H : ℝ) 1) + 1 := by
        have : 0 ≤ Real.log (max (N₀_H : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
        linarith
      nlinarith
    have h5 : ∀ᶠ S : ℝ in Filter.atTop,
        ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) ≤
          ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2) * (1 - δ_fn S) ^ ((2 : ℝ) / 3) *
            (1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3) := by
      have hlim_rhs : Filter.Tendsto
          (fun S : ℝ => ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2) * (1 - δ_fn S) ^ ((2 : ℝ) / 3) *
            (1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3))
          Filter.atTop (nhds ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2)) := by
        have h_a := ((tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim).rpow_const (p := (2 : ℝ) / 3) (Or.inl (by norm_num))
        have h_b := ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop)).rpow_const
          (p := (1 : ℝ) / 3) (Or.inl (by norm_num))
        simpa using ((h_a.const_mul ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2)).mul h_b)
      filter_upwards [hlim_rhs.eventually (lt_mem_nhds (by linarith : (3 : ℝ) ^ ((2 : ℝ) / 3) - ε < (3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2))]
        with S hS using hS.le
    filter_upwards [h1, h2, h3, h4, h5] with S h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  rw [Filter.eventually_atTop] at hev
  obtain ⟨S₀, hS₀⟩ := hev
  refine ⟨Nat.ceil (Real.exp (max S₀ 100)) + 1, fun r k D hk hr hN => ?_⟩
  set N := Nat.choose r k
  set S := Real.log (N : ℝ)
  have hS_ge : max S₀ 100 ≤ S := by
    have h1 : Real.exp (max S₀ 100) ≤ (N : ℝ) := by
      have h2 : (Nat.ceil (Real.exp (max S₀ 100)) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : Nat.ceil _ ≤ N)
      exact (Nat.le_ceil _).trans h2
    calc max S₀ 100 = Real.log (Real.exp (max S₀ 100)) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  obtain ⟨hS_exp20, hk0_le, hδ_le, hNH_log, hfinal⟩ := hS₀ S ((le_max_left _ _).trans hS_ge)
  have hS_pos : 0 < S := by linarith [(le_max_right S₀ 100).trans hS_ge]
  have hlogS_pos : 0 < Real.log S := Real.log_pos (by linarith [(le_max_right S₀ 100).trans hS_ge])
  have hT3_pos : 0 < T3 N := mul_pos (Real.rpow_pos_of_pos hS_pos _) (Real.rpow_pos_of_pos hlogS_pos _)
  -- Reduce to H = H(k, q, D) with q = r / k
  have hred := johnson_to_hamming_reduction r k D hk hr
  set q := r / k
  rcases hred with ⟨hq2, halpha_le, htheta_le, hS_lo, hS_hi⟩
  have : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  have halphaH_pos : (0 : ℝ) < indepNumber (hammingGraph k q D) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber _))
  have hthetaH_pos : 0 < lovaszTheta (hammingGraph k q D)ᶜ :=
    lt_of_lt_of_le (by exact_mod_cast one_le_indepNumber (hammingGraph k q D)ᶜ)
      (indepNumber_le_lovaszTheta _)
  have hmono_log : Real.log ((indepNumber (hammingGraph k q D) : ℝ) * lovaszTheta (hammingGraph k q D)ᶜ) ≤
      Real.log ((indepNumber (johnsonGraph r k D) : ℝ) * lovaszTheta (johnsonGraph r k D)ᶜ) :=
    Real.log_le_log (mul_pos halphaH_pos hthetaH_pos)
      (mul_le_mul (by exact_mod_cast halpha_le) htheta_le hthetaH_pos.le
        (Nat.cast_nonneg _))
  -- If k > (3 / c_bin) * T3 N, Lemma 1 already gives ≥ 3 * T3 N!
  by_cases hk_big : (3 / c_bin) * T3 N < (k : ℝ)
  · have hk_ge_k0 : k₀_bin ≤ k := by
      have : (k₀_bin : ℝ) ≤ (k : ℝ) := hk0_le.trans hk_big.le
      exact_mod_cast this
    have hbd := hbin k q D hk_ge_k0 hq2
    have h3T3 : 3 * T3 N ≤ c_bin * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk_big.le hc_bin.le
      have hcancel : c_bin * ((3 / c_bin) * T3 N) = 3 * T3 N := by field_simp [hc_bin.ne']
      linarith
    have h323_lt : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
      calc (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ (3 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 3 := Real.rpow_one 3
    nlinarith [hT3_pos, h323_lt, h3T3, hbd, hmono_log]
  push_neg at hk_big
  -- Otherwise k ≤ (3 / c_bin) * T3 N, so S_H = k log q ≥ (1 - δ_fn S) * S!
  set S_H := Real.log ((q ^ k : ℕ) : ℝ)
  have hSH_eq : S_H = (k : ℝ) * Real.log (q : ℝ) := by
    dsimp only [S_H]; rw [Nat.cast_pow, Real.log_pow]
  have hSH_ge : (1 - δ_fn S) * S ≤ S_H := by
    have h1 : S ≤ S_H + (k : ℝ) * Real.log (2 * Real.exp 1) := by
      rw [hSH_eq]
      have hlog_mul : Real.log (2 * Real.exp 1 * (q : ℝ)) = Real.log (2 * Real.exp 1) + Real.log (q : ℝ) :=
        Real.log_mul (by positivity) (Nat.cast_pos.mpr (by omega)).ne'
      rw [hlog_mul] at hS_hi
      linarith
    have h2 : (k : ℝ) * Real.log (2 * Real.exp 1) ≤ δ_fn S * S := by
      have hTS : T3 N = ((Real.log S) ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3)) * S := by
        unfold T3
        have h1' : S = S ^ ((2 : ℝ) / 3) * S ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hS_pos]; norm_num
        conv_rhs => arg 2; rw [h1']
        change S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3) = _
        field_simp [(Real.rpow_pos_of_pos hS_pos _).ne']
      have hlog2e_pos : 0 < Real.log (2 * Real.exp 1) := Real.log_pos (by have := Real.add_one_le_exp (1 : ℝ); linarith)
      calc (k : ℝ) * Real.log (2 * Real.exp 1)
          ≤ ((3 / c_bin) * T3 N) * Real.log (2 * Real.exp 1) := mul_le_mul_of_nonneg_right hk_big hlog2e_pos.le
        _ = δ_fn S * S := by rw [hTS]; dsimp only [δ_fn]; ring
    linarith
  have hNH_ge : N₀_H ≤ q ^ k := by
    have h1 : Real.log (max (N₀_H : ℝ) 1) ≤ S_H := by linarith
    have h2 : max (N₀_H : ℝ) 1 ≤ ((q ^ k : ℕ) : ℝ) := by
      calc max (N₀_H : ℝ) 1 = Real.exp (Real.log (max (N₀_H : ℝ) 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp S_H := Real.exp_le_exp.mpr h1
        _ = ((q ^ k : ℕ) : ℝ) := Real.exp_log (by positivity)
    have h3 : (N₀_H : ℝ) ≤ ((q ^ k : ℕ) : ℝ) := (le_max_left _ _).trans h2
    exact_mod_cast h3
  have hH_bd := hH_barrier k q D hk hq2 hNH_ge
  -- Compare T3(q^k) with T3(N):
  have hT3_comp : (1 - δ_fn S) ^ ((2 : ℝ) / 3) * (1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3) * T3 N ≤
      T3 (q ^ k) := by
    have hSH_half : S / 2 ≤ S_H := by nlinarith
    have hSH_pos : 0 < S_H := by linarith
    have hlogSH : Real.log S - Real.log 2 ≤ Real.log S_H := by
      have := Real.log_le_log (by positivity) hSH_half
      rwa [Real.log_div hS_pos.ne' (by norm_num)] at this
    have hlogSH' : (1 - Real.log 2 / Real.log S) * Real.log S ≤ Real.log S_H := by
      have : (1 - Real.log 2 / Real.log S) * Real.log S = Real.log S - Real.log 2 := by
        field_simp [hlogS_pos.ne']
      linarith
    have hlog2_le : Real.log 2 / Real.log S ≤ 1 := by
      rw [div_le_one hlogS_pos]
      have hln2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      have h20 : (20 : ℝ) ≤ Real.log S := by
        calc (20 : ℝ) = Real.log (Real.exp 20) := (Real.log_exp 20).symm
          _ ≤ Real.log S := Real.log_le_log (Real.exp_pos 20) hS_exp20
      linarith
    have h1 := Real.rpow_le_rpow (mul_nonneg (by linarith) hS_pos.le) hSH_ge (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h2 := Real.rpow_le_rpow (mul_nonneg (by linarith) hlogS_pos.le) hlogSH' (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [Real.mul_rpow (by linarith) hS_pos.le] at h1
    rw [Real.mul_rpow (by linarith) hlogS_pos.le] at h2
    unfold T3
    calc (1 - δ_fn S) ^ ((2 : ℝ) / 3) * (1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3) *
          (S ^ ((2 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3))
        = ((1 - δ_fn S) ^ ((2 : ℝ) / 3) * S ^ ((2 : ℝ) / 3)) *
          ((1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3) * (Real.log S) ^ ((1 : ℝ) / 3)) := by ring
      _ ≤ S_H ^ ((2 : ℝ) / 3) * (Real.log S_H) ^ ((1 : ℝ) / 3) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  have h1 : ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) * T3 N ≤
      ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2) * T3 (q ^ k) := by
    have hcoeff_nn : 0 ≤ (3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2 := by linarith
    calc ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) * T3 N
        ≤ (((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2) * (1 - δ_fn S) ^ ((2 : ℝ) / 3) *
            (1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3)) * T3 N :=
          mul_le_mul_of_nonneg_right hfinal hT3_pos.le
      _ = ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2) *
          ((1 - δ_fn S) ^ ((2 : ℝ) / 3) * (1 - Real.log 2 / Real.log S) ^ ((1 : ℝ) / 3) * T3 N) := by ring
      _ ≤ ((3 : ℝ) ^ ((2 : ℝ) / 3) - ε / 2) * T3 (q ^ k) :=
          mul_le_mul_of_nonneg_left hT3_comp hcoeff_nn
  exact h1.trans (hH_bd.trans hmono_log)


/-- The two product bounds and the two equivalent ratio bounds in Theorem 1. -/
def UniversalHybridBounds {V : Type*} [Fintype V] (G : SimpleGraph V) (N : ℕ) (a : ℝ) : Prop :=
  a ≤ Real.log ((indepNumber G : ℝ) * lovaszTheta Gᶜ) ∧
  Real.log ((indepNumber G : ℝ) * lovaszTheta Gᶜ) ≤
    Real.log (shannonCapacity G * lovaszTheta Gᶜ) ∧
  lovaszTheta G / shannonCapacity G ≤ lovaszTheta G / (indepNumber G : ℝ) ∧
  lovaszTheta G / (indepNumber G : ℝ) ≤ (N : ℝ) * Real.exp (-a)

/-- Combine the log-product estimate with the capacity lower bound and the theta product. -/
theorem universalHybridBounds_of_log_product {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (N : ℕ) (a : ℝ)
    (hprod : lovaszTheta G * lovaszTheta Gᶜ = (N : ℝ))
    (hlog : a ≤ Real.log ((indepNumber G : ℝ) * lovaszTheta Gᶜ)) :
    UniversalHybridBounds G N a := by
  have hα : 0 < (indepNumber G : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le (one_le_indepNumber G))
  have hαC : 0 < (indepNumber Gᶜ : ℝ) := by
    exact_mod_cast (Nat.zero_lt_one.trans_le (one_le_indepNumber Gᶜ))
  have hθ : 0 < lovaszTheta G := hα.trans_le (indepNumber_le_lovaszTheta G)
  have hθC : 0 < lovaszTheta Gᶜ := hαC.trans_le (indepNumber_le_lovaszTheta Gᶜ)
  have hαΘ : (indepNumber G : ℝ) ≤ shannonCapacity G := le_shannonCapacity G
  have hpositive : 0 < (indepNumber G : ℝ) * lovaszTheta Gᶜ := mul_pos hα hθC
  have hexp : Real.exp a ≤ (indepNumber G : ℝ) * lovaszTheta Gᶜ := by
    have h := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hpositive] at h
  refine ⟨hlog, Real.log_le_log hpositive (mul_le_mul_of_nonneg_right hαΘ hθC.le),
    div_le_div_of_nonneg_left hθ.le hα hαΘ, ?_⟩
  calc
    lovaszTheta G / (indepNumber G : ℝ)
      = (N : ℝ) / ((indepNumber G : ℝ) * lovaszTheta Gᶜ) := by
          apply (eq_div_iff hpositive.ne').mpr
          rw [← hprod, ← mul_assoc, div_mul_cancel₀ _ hα.ne']
    _ ≤ (N : ℝ) / Real.exp a := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hexp
    _ = (N : ℝ) * Real.exp (-a) := by rw [Real.exp_neg, div_eq_mul_inv]

/-- Theorem 1 for Hamming graphs, including the capacity and ratio conclusions. -/
theorem universal_barrier_hamming_complete (hSDP : HammingSchemeSDP)
    (hLovasz : LovaszComplementBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (k q : ℕ) (D : Finset ℕ),
      1 ≤ k → 2 ≤ q → N₀ ≤ q ^ k →
      UniversalHybridBounds (hammingGraph k q D) (q ^ k)
        (((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) * T3 (q ^ k)) := by
  intro ε hε
  obtain ⟨N₀, h⟩ := universal_barrier_hamming hSDP ε hε
  refine ⟨N₀, fun k q D hk hq hN => ?_⟩
  let : Nonempty (Fin k → Fin q) := ⟨fun _ => ⟨0, by omega⟩⟩
  exact universalHybridBounds_of_log_product _ _ _ (by
    rw [Nat.cast_pow]
    exact hLovasz.hamming_vt k q D) (h k q D hk hq hN)

/-- Theorem 1 for Johnson graphs, including the capacity and ratio conclusions. -/
theorem universal_barrier_johnson_complete (hSDP : HammingSchemeSDP)
    (hLovasz : LovaszComplementBounds) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (r k : ℕ) (D : Finset ℕ),
      1 ≤ k → 2 * k ≤ r → N₀ ≤ Nat.choose r k →
      UniversalHybridBounds (johnsonGraph r k D) (Nat.choose r k)
        (((3 : ℝ) ^ ((2 : ℝ) / 3) - ε) * T3 (Nat.choose r k)) := by
  intro ε hε
  obtain ⟨N₀, h⟩ := universal_barrier_johnson hSDP ε hε
  refine ⟨N₀, fun r k D hk hr hN => ?_⟩
  have : Nonempty (JohnsonVertex r k) := by
    obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin r))) (n := k) (by simp; omega)
    exact ⟨⟨s, hs⟩⟩
  exact universalHybridBounds_of_log_product _ _ _ (hLovasz.johnson_vt r k D) (h r k D hk hr hN)

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  for decl in [``universal_barrier_hamming_complete, ``universal_barrier_johnson_complete] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
