import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.Prefix
import InfoTheory.PaperProofs.IharaConstantPpavSimplexSupport.Congruences

/-!
# Main Results: Exact Prefix Realization, Tsfasman–Vlăduţ Simplex, and Sharp Drinfeld–Vlăduţ Bound

Proves:
- **Theorem 1 (`theorem_main_prefix`, `thm:main-prefix`):** For every prime power `q` and every
  finitely supported strict interior profile `b`, for all sufficiently large `g` there are at least
  `exp(c g²)` ordinary, geometrically simple PPAVs `A ∈ 𝒫_q` of dimension `g` with distinct
  Frobenius polynomials and exact virtual place counts `B_d(A) = B_d(ℙ¹_{𝔽_q}) + ⌊g b_d⌋` for all
  `1 ≤ d ≤ c g` (and `B_d(A) ∈ ℤ_{≥ 0}` for all `d ≥ 1`).
- **Theorem 2 (`theorem_simplex`, `thm:simplex`):** A nonnegative sequence `b = (b_d)_{d ≥ 1}`
  lies in the Tsfasman–Vlăduţ simplex `Δ_q` if and only if there exists a sequence `(A_n)` in `𝒫_q`
  with `dim A_n → ∞` and `B_d(A_n) / dim A_n → b_d` for every `d ≥ 1`.
- **Corollary 1 (`corollary_dv_sharp`, `cor:dv-sharp`):** `sup_{(A_n) ⊂ 𝒫_q, g_n → ∞} limsup B_1(A_n)/g_n = √q - 1`,
  and the supremum is attained.
-/

noncomputable section

open Real Complex Filter Topology Metric Set Finset BigOperators

namespace InfoTheory.PaperProofs.IharaConstantPpavSimplex

/-! ### Helper 1: Counting Residue-Class Choices in `[-D e^{λ j / 2}, D e^{λ j / 2}]` -/

/-- Number of integers `k` with `|x + k * D| ≤ R` (where `D ≥ 1`, `R ≥ D`) is at least `⌊2 R / D⌋`. -/
private lemma card_int_residue_in_interval {D : ℕ} (hD : 1 ≤ D) (x : ℝ) {L : ℝ} (hL : 1 ≤ L) :
    ∃ S : Finset ℤ,
      Nat.floor (2 * L) ≤ S.card ∧
      ∀ k ∈ S, |x + (k : ℝ) * (D : ℝ)| ≤ (D : ℝ) * L := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  set y : ℝ := x / (D : ℝ)
  set lo : ℤ := Int.ceil (-L - y)
  set hi : ℤ := Int.floor (L - y)
  have hlo_le : lo ≤ hi := by
    have h1 : (lo : ℝ) < -L - y + 1 := Int.ceil_lt_add_one (-L - y)
    have h2 : L - y - 1 < (hi : ℝ) := Int.sub_one_lt_floor (L - y)
    have h3 : (lo : ℝ) < (hi : ℝ) + 1 := by linarith
    have h4 : lo < hi + 1 := by exact_mod_cast h3
    omega
  refine ⟨Finset.Icc lo hi, ?_, ?_⟩
  · -- Card of Icc lo hi is (hi - lo + 1).toNat ≥ ⌊2L⌋
    have hcard : ((Finset.Icc lo hi).card : ℤ) = hi + 1 - lo := by
      rw [Int.card_Icc]; omega
    have hlo_neg : -lo = Int.floor (L + y) := by
      symm
      rw [Int.floor_eq_iff]
      have h1 := Int.le_ceil (-L - y)
      have h2 := Int.ceil_lt_add_one (-L - y)
      constructor <;> (push_cast; linarith)
    have hsum_ge : Int.floor (2 * L) ≤ hi + 1 - lo := by
      have h1 : (2 * L : ℝ) = (L - y) + (L + y) := by ring
      have h2 : Int.floor ((L - y) + (L + y)) ≤ Int.floor (L - y) + Int.floor (L + y) + 1 := by
        have ha := Int.lt_floor_add_one (L - y)
        have hb := Int.lt_floor_add_one (L + y)
        have hc := Int.floor_le ((L - y) + (L + y))
        have hd : (Int.floor ((L - y) + (L + y)) : ℝ) < (Int.floor (L - y) + Int.floor (L + y) + 2 : ℤ) := by
          push_cast; linarith
        have he : Int.floor ((L - y) + (L + y)) < Int.floor (L - y) + Int.floor (L + y) + 2 := by
          exact_mod_cast hd
        omega
      rw [h1]
      linarith [h2, hlo_neg]
    have hnat_floor : (Nat.floor (2 * L) : ℤ) = Int.floor (2 * L) :=
      Int.natCast_floor_eq_floor (by linarith)
    have hle_z : (Nat.floor (2 * L) : ℤ) ≤ ((Finset.Icc lo hi).card : ℤ) := by
      rw [hnat_floor, hcard]; exact hsum_ge
    exact_mod_cast hle_z
  · intro k hk
    have h1 : (lo : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have h2 : (k : ℝ) ≤ (hi : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hlo_ge : -L - y ≤ (lo : ℝ) := Int.le_ceil (-L - y)
    have hhi_le : (hi : ℝ) ≤ L - y := Int.floor_le (L - y)
    have habs : |y + (k : ℝ)| ≤ L := by rw [abs_le]; constructor <;> linarith
    have hmul : x + (k : ℝ) * (D : ℝ) = (D : ℝ) * (y + (k : ℝ)) := by
      simp only [y]; field_simp [hDpos.ne']
    rw [hmul, abs_mul, abs_of_pos hDpos]
    exact mul_le_mul_of_nonneg_left habs hDpos.le

/-- Sequential basis rounding (Step 1 of Theorem 1): constructs a finite family of tuples
`t : ℕ → ℝ` matching `t₀` on `1..K`, bounded by `D e^{λ j / 2}` on `(K+1)..g`, avoiding
`t (K+1) = 0` when `avoidZero = true`, and yielding monic integer polynomials congruent to
`Pbar (mod D)` of cardinality at least `∏_{j=K+1}^g ⌊e^{λ j / 2}⌋`. -/
private lemma sequential_rounding {q : ℕ} (prof : StrictInteriorProfile q) (a : ℕ → ℝ)
    {g K D : ℕ} (hD : 1 ≤ D) (hKg : K + 1 ≤ g)
    (Pbar : Polynomial (ZMod D)) (hPbar_monic : Pbar.Monic) (hPbar_deg : Pbar.natDegree = g)
    (t₀ : ℕ → ℝ)
    (hp_int : ∀ m ∈ Finset.Icc 1 K, ∃ pm : ℤ,
      (prefixPoly q prof a g t₀).coeff (g - m) = (pm : ℝ) ∧
      (pm : ZMod D) = Pbar.coeff (g - m))
    {lam : ℝ} (hlam : 0 < lam) (avoidZero : Bool) :
    ∃ T : Finset (Fin g → ℝ),
      (∏ j ∈ Finset.Icc (K + 1) g, Nat.floor (Real.exp (lam * (j : ℝ) / 2))) ≤ T.card ∧
      ∀ τ ∈ T,
        let t : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ ⟨j - 1, by omega⟩ else 0
        (∀ j ∈ Finset.Icc 1 K, t j = t₀ j) ∧
        (∀ j ∈ Finset.Icc (K + 1) g, |t j| ≤ (D : ℝ) * Real.exp (lam * (j : ℝ) / 2)) ∧
        (avoidZero = true → t (K + 1) ≠ 0) ∧
        ∃ P : Polynomial ℤ,
          P.Monic ∧ P.natDegree = g ∧
          P.map (Int.castRingHom (ZMod D)) = Pbar ∧
          P.map (Int.castRingHom ℝ) = prefixPoly q prof a g t := by
  classical
  -- Induct on m from K to g, building partial vectors of length m (stored in Fin g → ℝ, 0 for index ≥ m)
  suffices hind : ∀ m : ℕ, K ≤ m → m ≤ g →
      ∃ T : Finset (Fin g → ℝ),
        (∏ j ∈ Finset.Icc (K + 1) m, Nat.floor (Real.exp (lam * (j : ℝ) / 2))) ≤ T.card ∧
        ∀ τ ∈ T,
          let t : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ ⟨j - 1, by omega⟩ else 0
          (∀ j : ℕ, m < j → j ≤ g → t j = 0) ∧
          (∀ j ∈ Finset.Icc 1 K, t j = t₀ j) ∧
          (∀ j ∈ Finset.Icc (K + 1) m, |t j| ≤ (D : ℝ) * Real.exp (lam * (j : ℝ) / 2)) ∧
          (avoidZero = true → K + 1 ≤ m → t (K + 1) ≠ 0) ∧
          (∀ j ∈ Finset.Icc 1 m, ∃ pj : ℤ,
            (prefixPoly q prof a g t).coeff (g - j) = (pj : ℝ) ∧
            (pj : ZMod D) = Pbar.coeff (g - j)) by
    obtain ⟨T, hcard, hspec⟩ := hind g (by omega) le_rfl
    refine ⟨T, hcard, fun τ hτ => ?_⟩
    obtain ⟨_, hagree, hbound, havoid, hcoeff⟩ := hspec τ hτ
    set t : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ ⟨j - 1, by omega⟩ else 0
    refine ⟨hagree, hbound, fun ha => havoid ha hKg, ?_⟩
    -- Build the integer polynomial P from the integer coefficients of prefixPoly t
    have hmon := prefixPoly_monic_and_deg q prof a g t
    have hall_int : ∀ k ≤ g, ∃ ck : ℤ, (prefixPoly q prof a g t).coeff k = (ck : ℝ) ∧
        (ck : ZMod D) = Pbar.coeff k := by
      intro k hk
      by_cases hkg : k = g
      · have hlc1 : (prefixPoly q prof a g t).coeff g = 1 := by
          simpa [hmon.2] using hmon.1.coeff_natDegree
        have hlc2 : Pbar.coeff g = 1 := by
          simpa [hPbar_deg] using hPbar_monic.coeff_natDegree
        exact ⟨1, by rw [hkg, hlc1, Int.cast_one], by rw [hkg, hlc2, Int.cast_one]⟩
      · have hj : g - k ∈ Finset.Icc 1 g := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨pj, hpj1, hpj2⟩ := hcoeff (g - k) hj
        rw [Nat.sub_sub_self hk] at hpj1 hpj2
        exact ⟨pj, hpj1, hpj2⟩
    choose cfn hcfn using fun k (hk : k ≤ g) => hall_int k hk
    let P : Polynomial ℤ := ∑ k ∈ Finset.range (g + 1),
      Polynomial.C (if hk : k ≤ g then cfn k hk else 0) * Polynomial.X ^ k
    have hP_coeff : ∀ k : ℕ, P.coeff k = if hk : k ≤ g then cfn k hk else 0 := by
      intro k
      have hsum_c : P.coeff k =
          ∑ i ∈ Finset.range (g + 1), (Polynomial.C (if hi : i ≤ g then cfn i hi else 0) * Polynomial.X ^ i).coeff k :=
        map_sum (Polynomial.lcoeff ℤ k) _ _
      rw [hsum_c]
      by_cases hkg : k ≤ g
      · rw [dif_pos hkg, Finset.sum_eq_single k]
        · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, dif_pos hkg]
        · intro i _ hik; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hik), mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [dif_neg hkg]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hik : i ≠ k := by have := Finset.mem_range.mp hi; omega
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hik), mul_zero]
    have hP_map_R : P.map (Int.castRingHom ℝ) = prefixPoly q prof a g t := by
      ext k
      rw [Polynomial.coeff_map, hP_coeff k]
      by_cases hkg : k ≤ g
      · rw [dif_pos hkg]; exact (hcfn k hkg).1.symm
      · rw [dif_neg hkg, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hmon.2]; omega)]
    have hP_deg : P.natDegree = g := by
      have h1 := Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective) P
      rw [← h1, hP_map_R, hmon.2]
    have hP_monic : P.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg]
      have hlc1 : (prefixPoly q prof a g t).coeff g = 1 := by
        simpa [hmon.2] using hmon.1.coeff_natDegree
      have h1 : (P.coeff g : ℝ) = 1 := by
        have := congrArg (fun Q => Q.coeff g) hP_map_R
        rw [Polynomial.coeff_map, hlc1] at this
        simpa using this
      exact_mod_cast h1
    have hP_map_D : P.map (Int.castRingHom (ZMod D)) = Pbar := by
      ext k
      rw [Polynomial.coeff_map, hP_coeff k]
      by_cases hkg : k ≤ g
      · rw [dif_pos hkg]; exact (hcfn k hkg).2
      · rw [dif_neg hkg, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPbar_deg]; omega)]
    exact ⟨P, hP_monic, hP_deg, hP_map_D, hP_map_R⟩
  intro m hKm hmg
  induction m, hKm using Nat.le_induction with
  | base =>
    -- Base case m = K: single tuple τ₀ matching t₀ on 1..K and 0 elsewhere
    let τ₀ : Fin g → ℝ := fun i => if i.1 + 1 ≤ K then t₀ (i.1 + 1) else 0
    refine ⟨{τ₀}, by simp, fun τ hτ => ?_⟩
    rw [Finset.mem_singleton.mp hτ]
    have ht_eq : ∀ j : ℕ, (if hj : 1 ≤ j ∧ j ≤ g then τ₀ ⟨j - 1, by omega⟩ else 0) =
        if j ∈ Finset.Icc 1 K then t₀ j else 0 := by
      intro j
      by_cases h1 : 1 ≤ j ∧ j ≤ g
      · simp only [h1, ↓reduceDIte, τ₀, Nat.sub_add_cancel h1.1, Finset.mem_Icc]
        by_cases hK : j ≤ K
        · simp [h1.1, hK]
        · simp [hK]
      · simp only [h1, ↓reduceDIte, Finset.mem_Icc]
        have hnot : ¬ (1 ≤ j ∧ j ≤ K) := fun ⟨a, b⟩ => h1 ⟨a, by omega⟩
        simp [hnot]
    refine ⟨fun j hj1 hj2 => by dsimp only; rw [ht_eq j, if_neg (by simp only [Finset.mem_Icc]; omega)],
      fun j hj => by dsimp only; rw [ht_eq j, if_pos hj],
      fun j hj => by simp only [Finset.mem_Icc] at hj; omega,
      fun _ h => by omega, ?_⟩
    intro j hj
    -- Coefficient (g - j) of prefixPoly only depends on t_1, ..., t_K!
    obtain ⟨pj, hpj1, hpj2⟩ := hp_int j hj
    refine ⟨pj, ?_, hpj2⟩
    rw [← hpj1]
    unfold prefixPoly
    simp only [Polynomial.coeff_add]
    rw [show (∑ i ∈ Finset.Icc 1 g, Polynomial.C (if hi : 1 ≤ i ∧ i ≤ g then τ₀ ⟨i - 1, by omega⟩ else 0) *
          PRef q prof a (g - i)).coeff (g - j) =
        ∑ i ∈ Finset.Icc 1 g, (Polynomial.C (if hi : 1 ≤ i ∧ i ≤ g then τ₀ ⟨i - 1, by omega⟩ else 0) *
          PRef q prof a (g - i)).coeff (g - j) from map_sum (Polynomial.lcoeff ℝ (g - j)) _ _,
      show (∑ i ∈ Finset.Icc 1 g, Polynomial.C (t₀ i) * PRef q prof a (g - i)).coeff (g - j) =
        ∑ i ∈ Finset.Icc 1 g, (Polynomial.C (t₀ i) * PRef q prof a (g - i)).coeff (g - j) from
        map_sum (Polynomial.lcoeff ℝ (g - j)) _ _]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Polynomial.coeff_C_mul]
    by_cases hiK : i ≤ K
    · have hi_mem : i ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, hiK⟩
      rw [ht_eq i, if_pos hi_mem]
    · have hdeg : (PRef q prof a (g - i)).natDegree < g - j := by
        rw [PRef_natDegree]; have := (Finset.mem_Icc.mp hj).2; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, mul_zero]
  | succ m hKm ih =>
    obtain ⟨Tprev, hcard_prev, hspec_prev⟩ := ih (by omega)
    -- For each τ ∈ Tprev, extend at coordinate m (which corresponds to j = m + 1)
    have hL_ge1 : (1 : ℝ) ≤ Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2) :=
      Real.one_le_exp (by positivity)
    -- Helper: for any τ ∈ Tprev, produce a Finset of valid real values for t_{m+1}
    have hext : ∀ τ ∈ Tprev,
        ∃ V : Finset ℝ,
          Nat.floor (Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) ≤ V.card ∧
          ∀ val ∈ V,
            |val| ≤ (D : ℝ) * Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2) ∧
            (avoidZero = true → m + 1 = K + 1 → val ≠ 0) ∧
            let τ' : Fin g → ℝ := Function.update τ ⟨m, by omega⟩ val
            let t' : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ' ⟨j - 1, by omega⟩ else 0
            ∃ pm : ℤ, (prefixPoly q prof a g t').coeff (g - (m + 1)) = (pm : ℝ) ∧
              (pm : ZMod D) = Pbar.coeff (g - (m + 1)) := by
      intro τ hτ
      set t_prev : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ ⟨j - 1, by omega⟩ else 0
      set α : ℝ := (prefixPoly q prof a g t_prev).coeff (g - (m + 1))
      set r0 : ℤ := ((Pbar.coeff (g - (m + 1))).val : ℤ)
      obtain ⟨S, hScard, hSbound⟩ := card_int_residue_in_interval hD ((r0 : ℝ) - α) hL_ge1
      let fval : ℤ → ℝ := fun k => (r0 : ℝ) - α + (k : ℝ) * (D : ℝ)
      have hfval_inj : Function.Injective fval := fun k1 k2 heq => by
        simp only [fval] at heq
        have hDne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have : (k1 : ℝ) = (k2 : ℝ) := mul_right_cancel₀ hDne (by linarith)
        exact_mod_cast this
      let V0 : Finset ℝ := S.image fval
      have hV0_card : Nat.floor (2 * Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) ≤ V0.card := by
        rw [Finset.card_image_of_injective S hfval_inj]; exact hScard
      let V : Finset ℝ := if avoidZero = true ∧ m + 1 = K + 1 then V0.erase 0 else V0
      have hV_card : Nat.floor (Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) ≤ V.card := by
        have h2L : Nat.floor (Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) + 1 ≤
            Nat.floor (2 * Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Nat.floor_add_one (by positivity)]
          exact Nat.floor_mono (by linarith)
        simp only [V]
        split_ifs
        · have herase : V0.card - 1 ≤ (V0.erase 0).card := Finset.pred_card_le_card_erase
          omega
        · omega
      refine ⟨V, hV_card, fun val hval => ?_⟩
      have hval0 : val ∈ V0 := by
        simp only [V] at hval; split_ifs at hval
        · exact Finset.mem_of_mem_erase hval
        · exact hval
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hval0
      refine ⟨hSbound k hkS, fun ha hmK => ?_, ?_⟩
      · simp only [V, ha, hmK, and_self, ↓reduceIte] at hval
        exact (Finset.mem_erase.mp hval).1
      · -- Compute coeff (g - (m + 1)) of prefixPoly t' = α + fval k = r0 + k * D
        set τ' : Fin g → ℝ := Function.update τ ⟨m, by omega⟩ (fval k)
        set t' : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ' ⟨j - 1, by omega⟩ else 0
        have ht'_diff : (prefixPoly q prof a g t').coeff (g - (m + 1)) = α + fval k := by
          have ht_prev_m : t_prev (m + 1) = 0 := (hspec_prev τ hτ).1 (m + 1) (by omega) hmg
          have ht'_at : ∀ j ∈ Finset.Icc 1 g, t' j = if j = m + 1 then fval k else t_prev j := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjg : j ≤ g := (Finset.mem_Icc.mp hj).2
            simp only [t', t_prev, hj1, hjg, and_self, ↓reduceDIte, τ']
            by_cases hjm : j = m + 1
            · rw [if_pos hjm]
              have hfin : (⟨j - 1, by omega⟩ : Fin g) = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hfin, Function.update_self]
            · rw [if_neg hjm]
              have hfin : (⟨j - 1, by omega⟩ : Fin g) ≠ ⟨m, by omega⟩ := fun h => hjm (by
                have := congrArg Fin.val h; dsimp at this; omega)
              rw [Function.update_of_ne hfin]
          unfold α prefixPoly
          simp only [Polynomial.coeff_add]
          have hsum1 : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t' j) * PRef q prof a (g - j)).coeff (g - (m + 1)) =
              ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t' j) * PRef q prof a (g - j)).coeff (g - (m + 1)) :=
            map_sum (Polynomial.lcoeff ℝ (g - (m + 1))) _ _
          have hsum2 : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t_prev j) * PRef q prof a (g - j)).coeff (g - (m + 1)) =
              ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t_prev j) * PRef q prof a (g - j)).coeff (g - (m + 1)) :=
            map_sum (Polynomial.lcoeff ℝ (g - (m + 1))) _ _
          rw [hsum1, hsum2]
          -- Subtract the two sums: only j = m + 1 differs, and (PRef (g - (m + 1))).coeff (g - (m + 1)) = 1!
          have hsub : ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t' j) * PRef q prof a (g - j)).coeff (g - (m + 1)) -
              ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t_prev j) * PRef q prof a (g - j)).coeff (g - (m + 1)) =
              fval k := by
            rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (m + 1)]
            · rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
                ht'_at (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmg⟩), if_pos rfl, ht_prev_m, zero_mul, sub_zero]
              have hlc : (PRef q prof a (g - (m + 1))).coeff (g - (m + 1)) = 1 := by
                simpa [PRef_natDegree q prof a (g - (m + 1))] using (PRef_monic q prof a (g - (m + 1))).coeff_natDegree
              rw [hlc, mul_one]
            · intro j hj hne
              rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ht'_at j hj, if_neg hne, sub_self]
            · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨by omega, hmg⟩) hnot
          linarith
        refine ⟨r0 + k * (D : ℤ), ?_, ?_⟩
        · rw [ht'_diff]; simp only [fval]; push_cast; ring
        · push_cast
          haveI : NeZero D := ⟨by omega⟩
          have hDz : ((D : ℕ) : ZMod D) = 0 := ZMod.natCast_self D
          rw [hDz, mul_zero, add_zero]
          simp only [r0, Int.cast_natCast, ZMod.natCast_zmod_val]
    choose Vfn hVcard hVspec using hext
    -- Build Tnext = Tprev.attach.biUnion (fun ⟨τ, hτ⟩ => (Vfn τ hτ).image (Function.update τ ⟨m, _⟩))
    let Tnext : Finset (Fin g → ℝ) :=
      Tprev.attach.biUnion fun x => (Vfn x.1 x.2).image (Function.update x.1 ⟨m, by omega⟩)
    -- Disjointness: τ ∈ Tprev has τ ⟨m, _⟩ = 0, so Function.update τ ⟨m, _⟩ val uniquely determines (τ, val)!
    have hTnext_card : (∏ j ∈ Finset.Icc (K + 1) (m + 1), Nat.floor (Real.exp (lam * (j : ℝ) / 2))) ≤ Tnext.card := by
      have hdisj : Set.PairwiseDisjoint (Tprev.attach : Set {x // x ∈ Tprev})
          (fun x => (Vfn x.1 x.2).image (Function.update x.1 ⟨m, by omega⟩)) := by
        intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro τ' h1 h2
        obtain ⟨v1, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨v2, _, heq⟩ := Finset.mem_image.mp h2
        apply hxy
        apply Subtype.ext
        ext i
        by_cases him : i = ⟨m, by omega⟩
        · subst him
          have h1' := (hspec_prev x.1 x.2).1 (m + 1) (by omega) hmg
          have h2' := (hspec_prev y.1 y.2).1 (m + 1) (by omega) hmg
          dsimp only at h1' h2'
          rw [dif_pos ⟨Nat.succ_pos m, hmg⟩] at h1' h2'
          simp only [Nat.add_sub_cancel] at h1' h2'
          rw [h1', h2']
        · have := congrFun heq i
          rw [Function.update_of_ne him, Function.update_of_ne him] at this
          exact this.symm
      rw [Finset.card_biUnion hdisj]
      have hprod_split : ∏ j ∈ Finset.Icc (K + 1) (m + 1), Nat.floor (Real.exp (lam * (j : ℝ) / 2)) =
          (∏ j ∈ Finset.Icc (K + 1) m, Nat.floor (Real.exp (lam * (j : ℝ) / 2))) *
            Nat.floor (Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) := by
        have hIcc : Finset.Icc (K + 1) (m + 1) = insert (m + 1) (Finset.Icc (K + 1) m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]
      rw [hprod_split]
      calc (∏ j ∈ Finset.Icc (K + 1) m, Nat.floor (Real.exp (lam * (j : ℝ) / 2))) *
              Nat.floor (Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2))
          ≤ Tprev.card * Nat.floor (Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) :=
            Nat.mul_le_mul_right _ hcard_prev
        _ = ∑ _x ∈ Tprev.attach, Nat.floor (Real.exp (lam * ((m + 1 : ℕ) : ℝ) / 2)) := by
            rw [Finset.sum_const, Finset.card_attach, smul_eq_mul]
        _ ≤ ∑ x ∈ Tprev.attach, ((Vfn x.1 x.2).image (Function.update x.1 ⟨m, by omega⟩)).card := by
            refine Finset.sum_le_sum fun x _ => ?_
            have hinj : Function.Injective (Function.update x.1 ⟨m, by omega⟩) := fun v1 v2 heq => by
              have := congrFun heq ⟨m, by omega⟩; simpa using this
            rw [Finset.card_image_of_injective _ hinj]
            exact hVcard x.1 x.2
    refine ⟨Tnext, hTnext_card, fun τ' hτ' => ?_⟩
    obtain ⟨⟨τ, hτ⟩, _, hmem⟩ := Finset.mem_biUnion.mp hτ'
    obtain ⟨val, hval, rfl⟩ := Finset.mem_image.mp hmem
    obtain ⟨h0_prev, hagree_prev, hbound_prev, havoid_prev, hcoeff_prev⟩ := hspec_prev τ hτ
    obtain ⟨hval_bound, hval_avoid, hval_coeff⟩ := hVspec τ hτ val hval
    have ht_eq : ∀ j : ℕ, j ≠ m + 1 →
        (if hj : 1 ≤ j ∧ j ≤ g then Function.update τ ⟨m, by omega⟩ val ⟨j - 1, by omega⟩ else 0) =
        (if hj : 1 ≤ j ∧ j ≤ g then τ ⟨j - 1, by omega⟩ else 0) := by
      intro j hne
      by_cases hj : 1 ≤ j ∧ j ≤ g
      · rw [dif_pos hj, dif_pos hj]
        have hfin : (⟨j - 1, by omega⟩ : Fin g) ≠ ⟨m, by omega⟩ := fun h => hne (by
          have := congrArg Fin.val h; dsimp at this; omega)
        rw [Function.update_of_ne hfin]
      · rw [dif_neg hj, dif_neg hj]
    have ht_at_m : (if hj : 1 ≤ m + 1 ∧ m + 1 ≤ g then
        Function.update τ ⟨m, by omega⟩ val ⟨m + 1 - 1, by omega⟩ else 0) = val := by
      simp [hmg]
    refine ⟨fun j hj1 hj2 => by dsimp only; rw [ht_eq j (by omega)]; exact h0_prev j (by omega) hj2,
      fun j hj => by dsimp only; rw [ht_eq j (by have := (Finset.mem_Icc.mp hj).2; omega)]; exact hagree_prev j hj,
      fun j hj => ?_, fun ha _ => ?_, fun j hj => ?_⟩
    · dsimp only
      by_cases hjm : j = m + 1
      · subst hjm; rwa [ht_at_m]
      · rw [ht_eq j hjm]; exact hbound_prev j (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩)
    · dsimp only
      by_cases hmK : m + 1 = K + 1
      · rw [← hmK, ht_at_m]; exact hval_avoid ha hmK
      · rw [ht_eq (K + 1) (Ne.symm hmK)]; exact havoid_prev ha (by omega)
    · by_cases hjm : j = m + 1
      · subst hjm; exact hval_coeff
      · have hj_prev : j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by
          have := (Finset.mem_Icc.mp hj).2; omega⟩
        obtain ⟨pj, hpj1, hpj2⟩ := hcoeff_prev j hj_prev
        refine ⟨pj, ?_, hpj2⟩
        rw [← hpj1]
        -- Updating t_{m+1} doesn't change coeff (g - j) for j ≤ m since deg P_{g-(m+1)} = g - (m+1) < g - j
        unfold prefixPoly
        simp only [Polynomial.coeff_add]
        rw [show (∑ i ∈ Finset.Icc 1 g, Polynomial.C (if hi : 1 ≤ i ∧ i ≤ g then
              Function.update τ ⟨m, by omega⟩ val ⟨i - 1, by omega⟩ else 0) * PRef q prof a (g - i)).coeff (g - j) =
            ∑ i ∈ Finset.Icc 1 g, (Polynomial.C (if hi : 1 ≤ i ∧ i ≤ g then
              Function.update τ ⟨m, by omega⟩ val ⟨i - 1, by omega⟩ else 0) * PRef q prof a (g - i)).coeff (g - j) from
            map_sum (Polynomial.lcoeff ℝ (g - j)) _ _,
          show (∑ i ∈ Finset.Icc 1 g, Polynomial.C (if hi : 1 ≤ i ∧ i ≤ g then
              τ ⟨i - 1, by omega⟩ else 0) * PRef q prof a (g - i)).coeff (g - j) =
            ∑ i ∈ Finset.Icc 1 g, (Polynomial.C (if hi : 1 ≤ i ∧ i ≤ g then
              τ ⟨i - 1, by omega⟩ else 0) * PRef q prof a (g - i)).coeff (g - j) from
            map_sum (Polynomial.lcoeff ℝ (g - j)) _ _]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Polynomial.coeff_C_mul]
        by_cases him : i = m + 1
        · subst him
          have hdeg : (PRef q prof a (g - (m + 1))).natDegree < g - j := by
            rw [PRef_natDegree]; have := (Finset.mem_Icc.mp hj_prev).2; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, mul_zero]
        · rw [ht_eq i him]

/-! ### Helper 2: Root Interlacing via IVT (Step 2 of Theorem 1, Condition (HZ2)) -/

/-- Strictly increasing property of `TMapReal` on `ℝ`. -/
private lemma TMapReal_strictMono {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) : StrictMono (TMapReal q prof a) := by
  have hdiff := TMapReal_differentiableAt hq prof ha
  have hbounds := TMapReal_deriv_bounds hq prof ha
  exact strictMono_of_deriv_pos fun x => by linarith [(hbounds x).1]

/-- If a real polynomial `P` of degree `g` alternates strict sign at `g + 1` strictly decreasing
points `y 0 > y 1 > ⋯ > y g` inside `[-2s, 2s]`, then every complex root of `P` is real and lies
strictly inside `(-2s, 2s)`. -/
private lemma complex_roots_real_in_open_interval_of_sign_changes {g : ℕ} (hg : 1 ≤ g)
    {R : ℝ} (hR : 0 < R) {P : Polynomial ℤ} (hmon : P.Monic) (hdeg : P.natDegree = g)
    (y : ℕ → ℝ) (hy_dec : ∀ k < g, y (k + 1) < y k)
    (hy_lo : -R ≤ y g) (hy_hi : y 0 ≤ R)
    (hsign : ∀ k ≤ g, 0 < (-1 : ℝ) ^ k * (P.map (Int.castRingHom ℝ)).eval (y k)) :
    ∀ α ∈ P.aroots ℂ, α.im = 0 ∧ |α.re| < R := by
  set PR : Polynomial ℝ := P.map (Int.castRingHom ℝ)
  have hPR_ne : PR ≠ 0 := by
    intro h0
    have h1 := Polynomial.natDegree_map_eq_of_injective (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective) P
    change PR.natDegree = P.natDegree at h1
    rw [h0, Polynomial.natDegree_zero] at h1
    omega
  -- By IVT on each [y (k+1), y k], find a real root r k ∈ (y (k+1), y k)
  have hex_root : ∀ k < g, ∃ r : ℝ, y (k + 1) < r ∧ r < y k ∧ PR.eval r = 0 := by
    intro k hk
    have hlt : y (k + 1) < y k := hy_dec k hk
    have hs1 := hsign k (by omega)
    have hs2 := hsign (k + 1) (by omega)
    have hcont : ContinuousOn (fun x => PR.eval x) (Set.Icc (y (k + 1)) (y k)) :=
      PR.continuous.continuousOn
    by_cases heven : Even k
    · have h1 : (-1 : ℝ) ^ k = 1 := Even.neg_one_pow heven
      have h2 : (-1 : ℝ) ^ (k + 1) = -1 := by rw [pow_succ, h1]; ring
      rw [h1, one_mul] at hs1
      rw [h2, neg_one_mul] at hs2
      have hmem : (0 : ℝ) ∈ Set.Ioo (PR.eval (y (k + 1))) (PR.eval (y k)) := ⟨by linarith, hs1⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Ioo hlt.le hcont hmem
      exact ⟨r, hr_mem.1, hr_mem.2, hr0⟩
    · have hodd : Odd k := Nat.not_even_iff_odd.mp heven
      have h1 : (-1 : ℝ) ^ k = -1 := Odd.neg_one_pow hodd
      have h2 : (-1 : ℝ) ^ (k + 1) = 1 := by rw [pow_succ, h1]; ring
      rw [h1, neg_one_mul] at hs1
      rw [h2, one_mul] at hs2
      have hmem : (0 : ℝ) ∈ Set.Ioo (PR.eval (y k)) (PR.eval (y (k + 1))) := ⟨by linarith, hs2⟩
      obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Ioo' hlt.le hcont hmem
      exact ⟨r, hr_mem.1, hr_mem.2, hr0⟩
  choose rfn hr_lo hr_hi hr_zero using hex_root
  -- The g roots (rfn k : ℂ) are pairwise distinct and all lie in P.aroots ℂ
  have hy_anti : ∀ i j : ℕ, i ≤ j → j ≤ g → y j ≤ y i := by
    intro i j hij hjg
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ k hik ih => exact (hy_dec k (by omega)).le.trans (ih (by omega))
  let S : Finset ℂ := (Finset.range g).attach.image fun k => ((rfn k.1 (Finset.mem_range.mp k.2) : ℝ) : ℂ)
  have hS_inj : Set.InjOn (fun k : {x // x ∈ Finset.range g} => ((rfn k.1 (Finset.mem_range.mp k.2) : ℝ) : ℂ))
      ↑(Finset.range g).attach := by
    intro k1 _ k2 _ heq
    have hre : rfn k1.1 (Finset.mem_range.mp k1.2) = rfn k2.1 (Finset.mem_range.mp k2.2) :=
      Complex.ofReal_injective heq
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hr_lo k1.1 (Finset.mem_range.mp k1.2)
      have h2 := hr_hi k2.1 (Finset.mem_range.mp k2.2)
      have h3 := hy_anti (k1.1 + 1) k2.1 (by omega) (by have := Finset.mem_range.mp k2.2; omega)
      linarith
    · have h1 := hr_lo k2.1 (Finset.mem_range.mp k2.2)
      have h2 := hr_hi k1.1 (Finset.mem_range.mp k1.2)
      have h3 := hy_anti (k2.1 + 1) k1.1 (by omega) (by have := Finset.mem_range.mp k1.2; omega)
      linarith
  have hS_card : S.card = g := by
    rw [Finset.card_image_of_injOn hS_inj, Finset.card_attach, Finset.card_range]
  have hS_sub : ∀ α ∈ S, α ∈ P.aroots ℂ := by
    intro α hα
    obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hα
    refine Polynomial.mem_aroots.mpr ⟨hmon.ne_zero, ?_⟩
    have hzero := hr_zero k (Finset.mem_range.mp hk)
    have hmap : (P.map (algebraMap ℤ ℂ)).eval ((rfn k (Finset.mem_range.mp hk) : ℝ) : ℂ) =
        ((PR.eval (rfn k (Finset.mem_range.mp hk)) : ℝ) : ℂ) := by
      have hcomp : P.map (algebraMap ℤ ℂ) = PR.map (algebraMap ℝ ℂ) := by
        simp only [PR, Polynomial.map_map]; rfl
      rw [hcomp]
      simpa using
        Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (x := rfn k (Finset.mem_range.mp hk)) (p := PR)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hmap, hzero, Complex.ofReal_zero]
  -- Since (P.aroots ℂ).card ≤ g and S.val ≤ P.aroots ℂ with S.card = g, S.val = P.aroots ℂ!
  have hP_roots_card : (P.aroots ℂ).card ≤ g := by
    calc (P.aroots ℂ).card ≤ (P.map (algebraMap ℤ ℂ)).natDegree := Polynomial.card_roots' _
      _ = g := by
        rw [Polynomial.natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective), hdeg]
  have hval_le : S.val ≤ P.aroots ℂ := (Multiset.le_iff_subset S.nodup).mpr fun α hα => hS_sub α hα
  have hval_eq : S.val = P.aroots ℂ :=
    Multiset.eq_of_le_of_card_le hval_le (by rw [Finset.card_def] at hS_card; omega)
  intro α hα
  rw [← hval_eq] at hα
  obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hα)
  have hk_lt : k < g := Finset.mem_range.mp hk
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re, abs_lt]
  have hlo := hr_lo k hk_lt
  have hhi := hr_hi k hk_lt
  have hy1 := hy_anti 0 k (Nat.zero_le k) (by omega)
  have hy2 := hy_anti (k + 1) g (by omega) le_rfl
  constructor <;> linarith

/-! ### Helper 3: Two-Case Trinomial Avoidance (Step 3 of Theorem 1, Condition (HZ1)) -/

/-- When `a ≡ 0`, `LRef q prof a g = 1 + q^g X^{2g}`. -/
private lemma LRef_zero_profile {q : ℕ} (hq : 2 ≤ q) (prof : StrictInteriorProfile q)
    {a : ℕ → ℝ} (ha : prof.InBox a) (ha0 : ∀ d ∈ Finset.Icc 1 prof.D₀, a d = 0) {g : ℕ} (hg : 1 ≤ g) :
    LRef q prof a g = 1 + Polynomial.C ((q : ℂ) ^ g) * Polynomial.X ^ (2 * g) := by
  have hT_id : ∀ u : ℝ, TMapReal q prof a u = u := by
    intro u
    have hF_id : ∀ θ : ℂ, FMap q prof.D₀ a θ = θ := by
      intro θ; unfold FMap
      have hsum0 : ∑ d ∈ Finset.Icc 1 prof.D₀, (a d : ℂ) * ∑' k : ℕ,
          ((Real.sqrt q : ℂ) ^ (-(d * (k + 1) : ℤ)) / ((k + 1 : ℕ) : ℂ)) *
            Complex.sin ((d * (k + 1) : ℂ) * θ) = 0 :=
        Finset.sum_eq_zero fun d hd => by rw [ha0 d hd, Complex.ofReal_zero, zero_mul]
      rw [hsum0, sub_zero]
    have hR := TMapReal_right_inv hq prof ha u
    rw [hF_id] at hR
    exact_mod_cast hR
  apply Polynomial.funext
  intro z
  rw [LRef_eval, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  simp_rw [hT_id]
  by_cases hz : z = 0
  · subst hz; simp [zero_pow (by omega : 2 * g ≠ 0)]
  · have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
    have hsne : (Real.sqrt q : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
    have hsz : (Real.sqrt q : ℂ) * z ≠ 0 := mul_ne_zero hsne hz
    -- Factor out (s z)^{2g} and use ∏_{j=0}^{2g-1} (X - e^{i u_j}) = X^{2g} + 1!
    let P : Polynomial ℂ := Polynomial.X ^ (2 * g) + 1
    let Q : Polynomial ℂ := ∏ j ∈ Finset.range (2 * g),
      (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * (uNode g j : ℂ))))
    have hPQ : Q = P := by
      have hQ_mon : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
      have hP_mon : P.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
      have hQ_deg : Q.natDegree = 2 * g := by
        unfold Q; rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => Polynomial.monic_X_sub_C _)]
        simp
      have hP_deg : P.natDegree = 2 * g := Polynomial.natDegree_X_pow_add_C
      have hroot : ∀ j ∈ Finset.range (2 * g), P.IsRoot (Complex.exp (Complex.I * (uNode g j : ℂ))) := by
        intro j _
        simp only [Polynomial.IsRoot, P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, ← Complex.exp_nat_mul]
        have hg_neC : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have harg : ((2 * g : ℕ) : ℂ) * (Complex.I * (uNode g j : ℂ)) =
            (Real.pi : ℂ) * Complex.I + (j : ℂ) * (2 * Real.pi * Complex.I) := by
          unfold uNode; push_cast; field_simp [hg_neC]; ring
        rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I, mul_one]; ring
      have hinj : Set.InjOn (fun j : ℕ => Complex.exp (Complex.I * (uNode g j : ℂ))) ↑(Finset.range (2 * g)) := by
        intro j1 hj1 j2 hj2 heq
        simp only [Finset.mem_coe, Finset.mem_range] at hj1 hj2
        dsimp only at heq
        have hsin0 : Real.sin ((uNode g j1 - uNode g j2) / 2) = 0 := by
          have hn := norm_exp_I_sub_exp_I (uNode g j1) (uNode g j2)
          rw [heq, sub_self, norm_zero] at hn; exact abs_eq_zero.mp (by linarith)
        rw [Real.sin_eq_zero_iff] at hsin0
        obtain ⟨k, hk⟩ := hsin0
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hlt : |(uNode g j1 - uNode g j2) / 2| < Real.pi := by
          unfold uNode
          have hdiff : ((2 * (j1 : ℝ) + 1) * Real.pi / (2 * (g : ℝ)) -
              (2 * (j2 : ℝ) + 1) * Real.pi / (2 * (g : ℝ))) / 2 =
              ((j1 : ℝ) - (j2 : ℝ)) / (2 * (g : ℝ)) * Real.pi := by field_simp [hg_ne]; ring
          rw [hdiff, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (g : ℝ))]
          have habs : |(j1 : ℝ) - (j2 : ℝ)| < 2 * (g : ℝ) := by
            have h1' : (j1 : ℝ) < 2 * (g : ℝ) := by exact_mod_cast hj1
            have h2' : (j2 : ℝ) < 2 * (g : ℝ) := by exact_mod_cast hj2
            rw [abs_lt]; constructor <;> linarith
          calc |(j1 : ℝ) - (j2 : ℝ)| / (2 * (g : ℝ)) * Real.pi
              < 1 * Real.pi := by gcongr; rwa [div_lt_one (by positivity)]
            _ = Real.pi := one_mul _
        have hk0 : k = 0 := by
          by_contra hkne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
          have h2 : Real.pi ≤ |(k : ℝ) * Real.pi| := by
            rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
          rw [hk] at h2; linarith
        subst hk0; simp only [Int.cast_zero, zero_mul] at hk
        have hu_eq : uNode g j1 = uNode g j2 := by linarith
        unfold uNode at hu_eq
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hj_eq : (j1 : ℝ) = (j2 : ℝ) := by
          have h2g_ne : (2 : ℝ) * (g : ℝ) ≠ 0 := by positivity
          have h' : (2 * (j1 : ℝ) + 1) * Real.pi = (2 * (j2 : ℝ) + 1) * Real.pi := by
            have := congrArg (· * (2 * (g : ℝ))) hu_eq
            rwa [div_mul_cancel₀ _ h2g_ne, div_mul_cancel₀ _ h2g_ne] at this
          have := mul_right_cancel₀ hpi_ne h'
          linarith
        exact_mod_cast hj_eq
      have hdvd : Q ∣ P := Finset.prod_dvd_of_coprime
        (fun j1 hj1 j2 hj2 hne =>
          Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (IsUnit.mk0 _ (sub_ne_zero.mpr (fun h => hne (hinj hj1 hj2 h)))))
        (fun j hj => Polynomial.dvd_iff_isRoot.mpr (hroot j hj))
      obtain ⟨R, hR⟩ := hdvd
      have hR_ne : R ≠ 0 := fun h0 => by rw [h0, mul_zero] at hR; exact hP_mon.ne_zero hR
      have hR_deg : R.natDegree = 0 := by
        have hdeg := congrArg Polynomial.natDegree hR
        rw [hP_deg, Polynomial.natDegree_mul hQ_mon.ne_zero hR_ne, hQ_deg] at hdeg; omega
      have hR_one : R = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg]
        have hlc := congrArg Polynomial.leadingCoeff hR
        rw [hP_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_mon.leadingCoeff, one_mul] at hlc
        have : R.coeff 0 = 1 := by rw [← hR_deg, ← Polynomial.leadingCoeff, ← hlc]
        rw [this, map_one]
      rw [hR, hR_one, mul_one]
    have hprod_eq : ∏ j ∈ Finset.range (2 * g), (1 - (Real.sqrt q : ℂ) * Complex.exp (Complex.I * (uNode g j : ℂ)) * z) =
        ((Real.sqrt q : ℂ) * z) ^ (2 * g) * Q.eval (((Real.sqrt q : ℂ) * z)⁻¹) := by
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hpow : ((Real.sqrt q : ℂ) * z) ^ (2 * g) = ∏ _j ∈ Finset.range (2 * g), ((Real.sqrt q : ℂ) * z) := by simp
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      field_simp [hsz]
    rw [hprod_eq, hPQ]
    simp only [P, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    have hsq : ((Real.sqrt q : ℂ) ^ 2) ^ g = (q : ℂ) ^ g := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]
    rw [mul_add, ← mul_pow, mul_inv_cancel₀ hsz, one_pow, mul_one, mul_pow, pow_mul, hsq]

/-- The two Gao inequalities hold uniformly at the growing prefix length `KPrefix`. -/
private lemma gao_prefix_thresholds {q p l : ℕ} (hq2 : 2 ≤ q) (hp : p.Prime)
    (hl_prime : l.Prime) (prof : StrictInteriorProfile q) :
  ∃ G₁ : ℕ, ∀ g ≥ G₁,
    let K := KPrefix q prof g
    3 ≤ g ∧ K + 3 ≤ g ∧ K + 1 ≤ g / 2 ∧
    ((K + 1 : ℝ) * (p : ℝ) ^ ((g : ℝ) / 2) < (p : ℝ) ^ (g - K)) ∧
    ((K + 1 : ℝ) * (l : ℝ) ^ (((g - 1 : ℕ) : ℝ) / 2) < (l : ℝ) ^ (g - 1 - K)) := by
  -- Since K ≤ g/8, g - K ≥ 7g/8 and g/2 = 4g/8, so p^{3g/8} / (g+1) → ∞!
  have hpow_lim : ∀ (b : ℕ), 2 ≤ b →
      ∃ G : ℕ, ∀ g ≥ G, ((g : ℝ) + 1) < (b : ℝ) ^ ((3 : ℝ) / 8 * (g : ℝ) - 1) := by
    intro b hb
    have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
    have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have hlim2 : Filter.Tendsto (fun g : ℕ => ((g : ℝ) + 1) * Real.exp (-(3 / 8 * Real.log (b : ℝ) * (g : ℝ))))
        Filter.atTop (𝓝 0) := by
      have hpos : 0 < 3 / 8 * Real.log (b : ℝ) := by positivity
      have h1 : Filter.Tendsto (fun g : ℕ => (3 / 8 * Real.log (b : ℝ) * (g : ℝ)) ^ 1 *
          Real.exp (-(3 / 8 * Real.log (b : ℝ) * (g : ℝ)))) Filter.atTop (𝓝 0) :=
        hlim.comp (Filter.Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop)
      have h2 : Filter.Tendsto (fun g : ℕ => Real.exp (-(3 / 8 * Real.log (b : ℝ) * (g : ℝ))))
          Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop))
      have h3 := (h1.const_mul (1 / (3 / 8 * Real.log (b : ℝ)))).add h2
      rw [mul_zero, add_zero] at h3
      refine h3.congr fun g => ?_
      rw [pow_one]; field_simp [hpos.ne']
    obtain ⟨G, hG⟩ := (Metric.tendsto_atTop.mp hlim2) ((b : ℝ)⁻¹) (by positivity)
    refine ⟨G, fun g hg => ?_⟩
    have h := hG g hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hrpow : (b : ℝ) ^ ((3 : ℝ) / 8 * (g : ℝ) - 1) =
        Real.exp (3 / 8 * Real.log (b : ℝ) * (g : ℝ)) * (b : ℝ)⁻¹ := by
      rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv,
        Real.rpow_def_of_pos (by positivity)]
      congr 2; ring
    rw [hrpow]
    have hmul := mul_lt_mul_of_pos_right h (Real.exp_pos (3 / 8 * Real.log (b : ℝ) * (g : ℝ)))
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    linarith
  obtain ⟨Gp, hGp⟩ := hpow_lim p hp.two_le
  obtain ⟨Gl, hGl⟩ := hpow_lim l hl_prime.two_le
  refine ⟨max 16 (max Gp Gl), fun g hg => ?_⟩
  have hg16 : 16 ≤ g := le_trans (le_max_left _ _) hg
  have hK8 := KPrefix_le_eighth hq2 prof g
  set K := KPrefix q prof g
  have hK_nat : 8 * K ≤ g := by
    have : (8 * K : ℝ) ≤ (g : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
    have h1 := hGp g (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hg)
    have h2 : ((K : ℝ) + 1) ≤ (g : ℝ) + 1 := by linarith
    have hexp : (3 : ℝ) / 8 * (g : ℝ) - 1 ≤ ((g - K : ℕ) : ℝ) - (g : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega : K ≤ g)]; linarith
    have hrp : (p : ℝ) ^ ((3 : ℝ) / 8 * (g : ℝ) - 1) ≤ (p : ℝ) ^ (((g - K : ℕ) : ℝ) - (g : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hp1 hexp
    have hrp2 : (p : ℝ) ^ (((g - K : ℕ) : ℝ) - (g : ℝ) / 2) = (p : ℝ) ^ (g - K) / (p : ℝ) ^ ((g : ℝ) / 2) := by
      rw [Real.rpow_sub hp_pos, Real.rpow_natCast]
    rw [hrp2] at hrp
    have hlt : ((K : ℝ) + 1) < (p : ℝ) ^ (g - K) / (p : ℝ) ^ ((g : ℝ) / 2) := lt_of_le_of_lt h2 (lt_of_lt_of_le h1 hrp)
    rwa [lt_div_iff₀ (Real.rpow_pos_of_pos hp_pos _)] at hlt
  · have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl_prime.pos
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_prime.one_le
    have h1 := hGl g (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hg)
    have h2 : ((K : ℝ) + 1) ≤ (g : ℝ) + 1 := by linarith
    have hexp : (3 : ℝ) / 8 * (g : ℝ) - 1 ≤ ((g - 1 - K : ℕ) : ℝ) - ((g - 1 : ℕ) : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega : K ≤ g - 1), Nat.cast_sub (by omega : 1 ≤ g)]; push_cast; linarith
    have hrp : (l : ℝ) ^ ((3 : ℝ) / 8 * (g : ℝ) - 1) ≤
        (l : ℝ) ^ (((g - 1 - K : ℕ) : ℝ) - ((g - 1 : ℕ) : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hl1 hexp
    have hrp2 : (l : ℝ) ^ (((g - 1 - K : ℕ) : ℝ) - ((g - 1 : ℕ) : ℝ) / 2) =
        (l : ℝ) ^ (g - 1 - K) / (l : ℝ) ^ (((g - 1 : ℕ) : ℝ) / 2) := by
      rw [Real.rpow_sub hl_pos, Real.rpow_natCast]
    rw [hrp2] at hrp
    have hlt : ((K : ℝ) + 1) < (l : ℝ) ^ (g - 1 - K) / (l : ℝ) ^ (((g - 1 : ℕ) : ℝ) / 2) :=
      lt_of_le_of_lt h2 (lt_of_lt_of_le h1 hrp)
    rwa [lt_div_iff₀ (Real.rpow_pos_of_pos hl_pos _)] at hlt

/-- **Lemma 3 at the manuscript's growing prefix length.** For all sufficiently large
degrees, the three simultaneous residue conditions hold for every integer prefix. -/
theorem lemma_congruences_eventually (hGao : GaoPrescribedPrefixIrred)
    {q p r ℓ l : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : q = p ^ r)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓp : ℓ ≠ p) (hℓdvd : ℓ ∣ (4 * q - 1))
    (hl : l.Prime) (hlp : l ≠ p) (hlℓ : l ≠ ℓ) (prof : StrictInteriorProfile q) :
    ∃ G : ℕ, ∀ g ≥ G, ∀ prefixCoeffs : ℕ → ℤ,
      let K := KPrefix q prof g
      let D := p * l * ℓ ^ 2
      ∃ Pbar : Polynomial (ZMod D),
        Pbar.Monic ∧ Pbar.natDegree = g ∧
        (∀ j ∈ Finset.Icc 1 K, Pbar.coeff (g - j) = (prefixCoeffs j : ZMod D)) ∧
        ∀ P : Polynomial ℤ,
          P.Monic → P.natDegree = g →
          P.map (Int.castRingHom (ZMod D)) = Pbar →
          Irreducible (P.map (Int.castRingHom (ZMod p))) ∧
          Int.gcd (P.eval 0) q = 1 ∧
          (∃ Q : Polynomial (ZMod l), Q.Monic ∧ Q.natDegree = g - 1 ∧ Irreducible Q ∧
            P.map (Int.castRingHom (ZMod l)) = Polynomial.X * Q) ∧
          padicValInt ℓ (resultantQuad P q) = 1 := by
  have hq2 : 2 ≤ q := by
    rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨G, hG⟩ := gao_prefix_thresholds hq2 hp hl prof
  refine ⟨G, fun g hg prefixCoeffs => ?_⟩
  obtain ⟨hg3, hK, hKhalf, hGp, hGl⟩ := hG g hg
  apply lemma_congruences hGao hp hr hq hℓ hℓ2 hℓp hℓdvd hl hlp hlℓ
    hg3 ?_ hKhalf hGp hGl prefixCoeffs
  omega

/-! ### Theorem 1 (`thm:main-prefix`): Exact Prefix Realization With Exponential Multiplicity -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 1 (`thm:main-prefix`):**
For every prime power `q = p^r` and every finitely supported strict interior profile `prof`,
there exist constants `c > 0` and `G₀` such that for every `g ≥ G₀`, there exist at least
`exp(c g²)` ordinary, geometrically simple PPAVs `A ∈ 𝒫_q` of dimension `g` with pairwise distinct
Frobenius polynomials and exact virtual place counts
`B_d(A) = B_d(ℙ¹_{𝔽_q}) + ⌊g b_d⌋` for all `1 ≤ d ≤ c g`. -/
theorem theorem_main_prefix {q p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : q = p ^ r)
    (prof : StrictInteriorProfile q) (hGao : GaoPrescribedPrefixIrred) (M : PPAVModel q) :
    ∃ c : ℝ, 0 < c ∧ ∃ G₀ : ℕ, ∀ g : ℕ, G₀ ≤ g →
      ∃ S : Finset M.Carrier,
        Real.exp (c * (g : ℝ) ^ 2) ≤ (S.card : ℝ) ∧
        (∀ A ∈ S, M.dim A = g ∧ InClassPq M A ∧
          ∀ d ∈ Finset.Icc 1 (Nat.floor (c * (g : ℝ))),
            virtualPlaceCountC q (M.frobPoly A) d =
              p1PlaceCountC q d + (Nat.floor ((g : ℝ) * prof.b d) : ℂ)) ∧
        (∀ A ∈ S, ∀ B ∈ S, A ≠ B → M.frobPoly A ≠ M.frobPoly B) := by
  have hq2 : 2 ≤ q := by
    rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  -- Fix odd prime ℓ | (4q - 1) and third prime l ∉ {p, ℓ}
  obtain ⟨ℓ, hℓ_prime, hℓ_ne2, hℓ_nep, hℓ_dvd⟩ := exists_odd_prime_dvd_four_q_sub_one hp hr hq
  obtain ⟨l, hl_prime, hl_nep, hl_neℓ⟩ := exists_third_prime p ℓ
  set D : ℕ := p * l * ℓ ^ 2
  have hD_pos : 1 ≤ D := by
    have h1 := hp.pos; have h2 := hl_prime.pos; have h3 := hℓ_prime.pos
    have h0 : 0 < D := by positivity
    omega
  -- Obtain G_pref from Lemma 2
  obtain ⟨G_pref, hG_pref⟩ := lemma_prefix hq2 prof
  -- Define c = min(δ/2, 63 λ / 512) > 0
  set δ : ℝ := deltaConst q prof
  set η : ℝ := etaConst q prof
  set lam : ℝ := lambdaConst q prof
  set c : ℝ := min (δ / 2) (63 * lam / 512)
  have hδ_pos : 0 < δ := deltaConst_pos hq2 prof
  have hη_pos : 0 < η := etaConst_pos hq2 prof
  have hlam_pos : 0 < lam := lambdaConst_pos hq2 prof
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  have hc_le_δ2 : c ≤ δ / 2 := min_le_left _ _
  have hc_le_lam : c ≤ 63 * lam / 512 := min_le_right _ _
  -- Collect all finite threshold conditions on g:
  -- (T1) Gao bounds for p and l
  obtain ⟨G₁, hG₁⟩ := gao_prefix_thresholds hq2 hp hl_prime prof
  -- (T2) Perturbation ratio < 1 for Step 2
  have hpert_thresh : ∃ G₂ : ℕ, ∀ g ≥ G₂,
      (C2Const q prof / c2Const q prof) *
        ((2 * C1Const q prof / (Real.exp lam - 1)) * Real.exp (-(η * (g : ℝ) / 2)) +
         ((D : ℝ) / (1 - Real.exp (-(lam / 2)))) * Real.exp (-(lam * δ * (g : ℝ) / 2))) < 1 := by
    have h1 : Filter.Tendsto (fun g : ℕ => Real.exp (-(η * (g : ℝ) / 2))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.Tendsto.const_mul_atTop (by positivity : 0 < η / 2) tendsto_natCast_atTop_atTop).congr fun g => by ring))
    have h2 : Filter.Tendsto (fun g : ℕ => Real.exp (-(lam * δ * (g : ℝ) / 2))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        ((Filter.Tendsto.const_mul_atTop (by positivity : 0 < lam * δ / 2) tendsto_natCast_atTop_atTop).congr fun g => by ring))
    have hlim := ((h1.const_mul (2 * C1Const q prof / (Real.exp lam - 1))).add
      (h2.const_mul ((D : ℝ) / (1 - Real.exp (-(lam / 2)))))).const_mul (C2Const q prof / c2Const q prof)
    simp only [mul_zero, add_zero] at hlim
    obtain ⟨G₂, hG₂⟩ := (Metric.tendsto_atTop.mp hlim) 1 (by norm_num)
    refine ⟨G₂, fun g hg => ?_⟩
    have h := hG₂ g hg
    have hexp_gt1 : 1 < Real.exp lam := Real.one_lt_exp_iff.mpr hlam_pos
    have hexp_lt1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hc2 := c2Const_pos q prof; have hC2 := C2Const_pos q prof; have hC1 := C1Const_pos hq2 prof
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
      refine mul_nonneg (div_nonneg hC2.le hc2.le) (add_nonneg ?_ ?_)
      · exact mul_nonneg (div_nonneg (by positivity) (by linarith)) (Real.exp_pos _).le
      · exact mul_nonneg (div_nonneg (Nat.cast_nonneg D) (by linarith)) (Real.exp_pos _).le)] at h
    exact h
  obtain ⟨G₂, hG₂⟩ := hpert_thresh
  -- (T3) Multiplicity threshold e^{λ K / 4} ≥ 2 and K ≥ c g
  have hmult_thresh : ∃ G₃ : ℕ, ∀ g ≥ G₃,
      (2 : ℝ) ≤ Real.exp (lam * (KPrefix q prof g : ℝ) / 4) ∧
      Nat.floor (c * (g : ℝ)) ≤ KPrefix q prof g := by
    have hK_lim : Filter.Tendsto (fun g : ℕ => (KPrefix q prof g : ℝ)) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono (fun g => ?_)
        ((Filter.Tendsto.const_mul_atTop hδ_pos tendsto_natCast_atTop_atTop).atTop_add
          (tendsto_const_nhds (x := (-1 : ℝ))))
      have h := Nat.lt_floor_add_one (δ * (g : ℝ))
      unfold KPrefix; linarith
    have hexp_lim : Filter.Tendsto (fun g : ℕ => Real.exp (lam * (KPrefix q prof g : ℝ) / 4))
        Filter.atTop Filter.atTop :=
      Real.tendsto_exp_atTop.comp
        ((Filter.Tendsto.const_mul_atTop (by positivity : 0 < lam / 4) hK_lim).congr fun g => by ring)
    obtain ⟨Ga, hGa⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hexp_lim 2)
    obtain ⟨Gb, hGb⟩ := exists_nat_gt (2 / δ)
    refine ⟨max Ga Gb, fun g hg => ⟨hGa g (le_trans (le_max_left _ _) hg), ?_⟩⟩
    have hgb : 2 / δ < (g : ℝ) := lt_of_lt_of_le hGb (by exact_mod_cast le_trans (le_max_right _ _) hg)
    have h1 : 2 < δ * (g : ℝ) := by rw [div_lt_iff₀ hδ_pos] at hgb; linarith
    have h2 : c * (g : ℝ) ≤ δ * (g : ℝ) - 1 := by nlinarith
    have h3 : (Nat.floor (c * (g : ℝ)) : ℝ) ≤ (KPrefix q prof g : ℝ) := by
      have ha := Nat.floor_le (by positivity : 0 ≤ c * (g : ℝ))
      have hb := Nat.lt_floor_add_one (δ * (g : ℝ))
      unfold KPrefix; linarith
    exact_mod_cast h3
  obtain ⟨G₃, hG₃⟩ := hmult_thresh
  -- (T4) Tail positivity threshold s^{δ g} - 9g - 3 > 0
  have htail_thresh : ∃ G₄ : ℕ, ∀ g ≥ G₄,
      0 < (Real.sqrt q) ^ (δ * (g : ℝ)) - 9 * (g : ℝ) - 3 := by
    have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
    have hs_gt1 : 1 < Real.sqrt q := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
    have hlogs : 0 < Real.log (Real.sqrt q) := Real.log_pos hs_gt1
    have hpos : 0 < δ * Real.log (Real.sqrt q) := mul_pos hδ_pos hlogs
    have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h1 : Filter.Tendsto (fun g : ℕ => (9 * (g : ℝ) + 3) * Real.exp (-(δ * Real.log (Real.sqrt q) * (g : ℝ))))
        Filter.atTop (𝓝 0) := by
      have ha : Filter.Tendsto (fun g : ℕ => (δ * Real.log (Real.sqrt q) * (g : ℝ)) ^ 1 *
          Real.exp (-(δ * Real.log (Real.sqrt q) * (g : ℝ)))) Filter.atTop (𝓝 0) :=
        hlim.comp (Filter.Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop)
      have hb : Filter.Tendsto (fun g : ℕ => Real.exp (-(δ * Real.log (Real.sqrt q) * (g : ℝ))))
          Filter.atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop hpos tendsto_natCast_atTop_atTop))
      have hc := (ha.const_mul (9 / (δ * Real.log (Real.sqrt q)))).add (hb.const_mul 3)
      simp only [mul_zero, add_zero] at hc
      refine hc.congr fun g => ?_
      rw [pow_one]; field_simp [hpos.ne']
    obtain ⟨G₄, hG₄⟩ := (Metric.tendsto_atTop.mp h1) 1 (by norm_num)
    refine ⟨G₄, fun g hg => ?_⟩
    have h := hG₄ g hg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    have hrp : (Real.sqrt q) ^ (δ * (g : ℝ)) = Real.exp (δ * Real.log (Real.sqrt q) * (g : ℝ)) := by
      rw [Real.rpow_def_of_pos hs_pos]; congr 1; ring
    rw [hrp]
    have hmul := mul_lt_mul_of_pos_right h (Real.exp_pos (δ * Real.log (Real.sqrt q) * (g : ℝ)))
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
    linarith
  obtain ⟨G₄, hG₄⟩ := htail_thresh
  -- (T5) Trinomial avoidance threshold when b ≢ 0
  classical
  have htrinom_thresh : ∃ G₅ : ℕ, ∀ g ≥ G₅,
      (∃ d ∈ Finset.Icc 1 prof.D₀, 0 < prof.b d) →
      ∃ d₀ ∈ Finset.Icc 1 prof.D₀, d₀ ≤ KPrefix q prof g ∧
        1 ≤ Nat.floor ((g : ℝ) * prof.b d₀) ∧
        ∀ d ∈ Finset.Icc 1 prof.D₀, d < d₀ → prof.b d = 0 := by
    by_cases hne : ∃ d ∈ Finset.Icc 1 prof.D₀, 0 < prof.b d
    · let Spos : Finset ℕ := (Finset.Icc 1 prof.D₀).filter (fun d => 0 < prof.b d)
      have hSne : Spos.Nonempty := by
        obtain ⟨d, hd, hpos⟩ := hne
        exact ⟨d, Finset.mem_filter.mpr ⟨hd, hpos⟩⟩
      set d₀ : ℕ := Spos.min' hSne
      have hd₀_mem : d₀ ∈ Spos := Finset.min'_mem Spos hSne
      have hd₀_Icc : d₀ ∈ Finset.Icc 1 prof.D₀ := (Finset.mem_filter.mp hd₀_mem).1
      have hd₀_pos : 0 < prof.b d₀ := (Finset.mem_filter.mp hd₀_mem).2
      obtain ⟨Ga, hGa⟩ := exists_nat_gt ((d₀ + 1 : ℝ) / δ)
      obtain ⟨Gb, hGb⟩ := exists_nat_gt (1 / prof.b d₀)
      refine ⟨max Ga Gb, fun g hg _ => ⟨d₀, hd₀_Icc, ?_, ?_, ?_⟩⟩
      · have h1 : (d₀ + 1 : ℝ) / δ < (g : ℝ) := lt_of_lt_of_le hGa (by exact_mod_cast le_trans (le_max_left _ _) hg)
        have h2 : (d₀ : ℝ) + 1 < δ * (g : ℝ) := by
          rw [div_lt_iff₀ hδ_pos] at h1; linarith
        have h4 : (d₀ : ℝ) ≤ (KPrefix q prof g : ℝ) := by
          have : (d₀ : ℝ) ≤ δ * (g : ℝ) := by linarith
          exact_mod_cast (Nat.le_floor this)
        exact_mod_cast h4
      · have h1 : 1 / prof.b d₀ < (g : ℝ) := lt_of_lt_of_le hGb (by exact_mod_cast le_trans (le_max_right _ _) hg)
        have h2 : 1 < (g : ℝ) * prof.b d₀ := by rwa [div_lt_iff₀ hd₀_pos] at h1
        exact Nat.le_floor (by linarith : (1 : ℝ) ≤ (g : ℝ) * prof.b d₀)
      · intro d hd hdlt
        have hnot : d ∉ Spos := fun hmem => by
          have := Finset.min'_le Spos d hmem; omega
        have hle0 : prof.b d ≤ 0 := by
          by_contra hpos; push Not at hpos
          exact hnot (Finset.mem_filter.mpr ⟨hd, hpos⟩)
        exact le_antisymm hle0 (prof.hb_nonneg d)
    · exact ⟨0, fun _ _ h => absurd h hne⟩
  obtain ⟨G₅, hG₅⟩ := htrinom_thresh
  -- Combine all thresholds into G₀!
  refine ⟨c, hc_pos, max G_pref (max G₁ (max G₂ (max G₃ (max G₄ G₅)))), fun g hg => ?_⟩
  have hg_pref : G_pref ≤ g := le_trans (le_max_left _ _) hg
  have hg1 : G₁ ≤ g := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hg)
  have hg2 : G₂ ≤ g := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hg))
  have hg3 : G₃ ≤ g := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hg)))
  have hg4 : G₄ ≤ g := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hg))))
  have hg5 : G₅ ≤ g := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hg))))
  set K : ℕ := KPrefix q prof g
  set a : ℕ → ℝ := prof.truncProfile g
  obtain ⟨hg3_nat, hKg3, hKhalf, hGp, hGl⟩ := hG₁ g hg1
  have ha : prof.InBox a := prof.truncProfile_inBox (by omega)
  -- Apply Lemma 2 (prefix weights)
  obtain ⟨t₀, ht₀_bound, ht₀_prop, _⟩ := hG_pref g hg_pref
  obtain ⟨_, hp_t₀⟩ := ht₀_prop t₀ (fun _ _ => rfl)
  choose pfn hpfn using fun m (hm : m ∈ Finset.Icc 1 K) => hp_t₀ m hm
  let prefixCoeffs : ℕ → ℤ := fun m => if hm : m ∈ Finset.Icc 1 K then pfn m hm else 0
  -- Apply Lemma 3 (congruences mod D = p l ℓ²)
  obtain ⟨Pbar, hPbar_mon, hPbar_deg, hPbar_pref, hPbar_lift⟩ :=
    lemma_congruences hGao hp hr hq hℓ_prime hℓ_ne2 hℓ_nep hℓ_dvd hl_prime hl_nep hl_neℓ
      hg3_nat (by omega) hKhalf hGp hGl prefixCoeffs
  -- Apply Step 1 (sequential rounding)
  let avoidZero : Bool := decide (∀ d ∈ Finset.Icc 1 prof.D₀, prof.b d = 0)
  have hp_int_D : ∀ m ∈ Finset.Icc 1 K, ∃ pm : ℤ,
      (prefixPoly q prof a g t₀).coeff (g - m) = (pm : ℝ) ∧
      (pm : ZMod D) = Pbar.coeff (g - m) := by
    intro m hm
    refine ⟨pfn m hm, (hpfn m hm).1, ?_⟩
    rw [hPbar_pref m hm]; simp only [prefixCoeffs, dif_pos hm]
  obtain ⟨T, hT_card, hT_spec⟩ :=
    sequential_rounding prof a hD_pos (by omega) Pbar hPbar_mon hPbar_deg t₀ hp_int_D hlam_pos avoidZero
  -- For each τ ∈ T, construct A ∈ M.Carrier with all required properties!
  have hrealize : ∀ τ ∈ T,
      ∃ A : M.Carrier,
        let t : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ ⟨j - 1, by omega⟩ else 0
        M.dim A = g ∧ InClassPq M A ∧
        (∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = g ∧
          P.map (Int.castRingHom ℝ) = prefixPoly q prof a g t ∧
          M.frobPoly A = palindromicF q g P) ∧
        ∀ d ∈ Finset.Icc 1 (Nat.floor (c * (g : ℝ))),
          virtualPlaceCountC q (M.frobPoly A) d =
            p1PlaceCountC q d + (Nat.floor ((g : ℝ) * prof.b d) : ℂ) := by
    intro τ hτ
    obtain ⟨hagree, hbound, havoid, P, hP_mon, hP_deg, hP_mapD, hP_mapR⟩ := hT_spec τ hτ
    set t : ℕ → ℝ := fun j => if hj : 1 ≤ j ∧ j ≤ g then τ ⟨j - 1, by omega⟩ else 0
    have ⟨hmatch_L, _⟩ := ht₀_prop t hagree
    -- Congruence consequences from Lemma 3
    obtain ⟨hP_irred_p, hP_gcd, ⟨Ql, hQl_mon, hQl_deg, hQl_irred, hP_mod_l⟩, hval_ell⟩ :=
      hPbar_lift P hP_mon hP_deg hP_mapD
    -- Step 2: (HZ2) via IVT root interlacing at y_k = 2s cos(T_a(k π / g))
    have hHZ2 : ∀ α ∈ P.aroots ℂ, α.im = 0 ∧ |α.re| < 2 * Real.sqrt q := by
      let y : ℕ → ℝ := fun k => 2 * Real.sqrt q * Real.cos (TMapReal q prof a ((k : ℝ) * Real.pi / (g : ℝ)))
      have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
      have hprop := proposition_T_strip hq2 prof ha
      have hT0 : TMapReal q prof a 0 = 0 := by
        unfold TMapReal; rw [Complex.ofReal_zero, hprop.2.2.2.2.2.2.2.2.1]; simp
      have hTpi : TMapReal q prof a Real.pi = Real.pi := by unfold TMapReal; rw [hprop.2.2.2.2.2.2.2.2.2.1]; simp
      have hTmono : StrictMono (TMapReal q prof a) := TMapReal_strictMono hq2 prof ha
      have hy_dec : ∀ k < g, y (k + 1) < y k := by
        intro k hk
        simp only [y]
        have hlt1 : (k : ℝ) * Real.pi / (g : ℝ) < ((k + 1 : ℕ) : ℝ) * Real.pi / (g : ℝ) := by
          have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
          rw [div_lt_div_iff_of_pos_right hgpos]; push_cast; linarith [Real.pi_pos]
        have hTlt := hTmono hlt1
        have hT_ge0 : 0 ≤ TMapReal q prof a ((k : ℝ) * Real.pi / (g : ℝ)) := by
          rw [← hT0]; exact hTmono.monotone (by positivity)
        have hT_lepi : TMapReal q prof a (((k + 1 : ℕ) : ℝ) * Real.pi / (g : ℝ)) ≤ Real.pi := by
          rw [← hTpi]; refine hTmono.monotone ?_
          have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
          rw [div_le_iff₀ hgpos]
          have : ((k + 1 : ℕ) : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ g)
          nlinarith [Real.pi_pos]
        have hcos := Real.strictAntiOn_cos ⟨hT_ge0, hTlt.le.trans hT_lepi⟩ ⟨hT_ge0.trans hTlt.le, hT_lepi⟩ hTlt
        nlinarith
      have hy0 : y 0 ≤ 2 * Real.sqrt q := by
        simp only [y, Nat.cast_zero, zero_mul, zero_div, hT0, Real.cos_zero, mul_one]; exact le_rfl
      have hyg : -(2 * Real.sqrt q) ≤ y g := by
        have hgne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [y, mul_div_cancel_left₀ _ hgne, hTpi, Real.cos_pi]; linarith
      -- Show strict alternating sign at y k for 0 ≤ k ≤ g
      have hsign : ∀ k ≤ g, 0 < (-1 : ℝ) ^ k * (P.map (Int.castRingHom ℝ)).eval (y k) := by
        intro k hk
        rw [hP_mapR]
        set vk : ℝ := (k : ℝ) * Real.pi / (g : ℝ)
        set θk : ℝ := TMapReal q prof a vk
        have hcos_kv : |Real.cos ((g : ℝ) * vk)| = 1 := by
          have hgne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have harg : (g : ℝ) * vk = (k : ℝ) * Real.pi := by simp only [vk]; field_simp [hgne]
          rw [harg, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]
        -- Sign of PRef g at y k is (-1)^k
        have hPRef_sign : 0 < (-1 : ℝ) ^ k * (PRef q prof a g).eval (y k) := by
          unfold PRef
          rw [Polynomial.eval_prod]
          have hfac : ∀ j ∈ Finset.range g,
              (j < k → y k - 2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode g j)) < 0) ∧
              (k ≤ j → 0 < y k - 2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode g j))) := by
            intro j hj
            have hjg : j < g := Finset.mem_range.mp hj
            have hgpos : (0 : ℝ) < (g : ℝ) := by positivity
            have hu_ge0 : 0 ≤ uNode g j := by unfold uNode; positivity
            have hu_lepi : uNode g j ≤ Real.pi := by
              unfold uNode; rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (g : ℝ))]
              have : (2 * (j : ℝ) + 1) ≤ 2 * (g : ℝ) := by
                have : (j : ℝ) + 1 ≤ (g : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ g)
                linarith
              nlinarith [Real.pi_pos]
            have hv_ge0 : 0 ≤ vk := by simp only [vk]; positivity
            have hv_lepi : vk ≤ Real.pi := by
              simp only [vk]; rw [div_le_iff₀ hgpos]
              have : (k : ℝ) ≤ (g : ℝ) := by exact_mod_cast hk
              nlinarith [Real.pi_pos]
            constructor
            · intro hjk
              have hult : uNode g j < vk := by
                unfold uNode; simp only [vk]
                rw [div_lt_div_iff₀ (by positivity) hgpos]
                have : (2 * (j : ℝ) + 1) < 2 * (k : ℝ) := by
                  have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
                  linarith
                have hpg : 0 < Real.pi * (g : ℝ) := mul_pos Real.pi_pos hgpos
                nlinarith
              have hTlt := hTmono hult
              have hcos := Real.strictAntiOn_cos
                ⟨hT0 ▸ hTmono.monotone hu_ge0, hTpi ▸ hTmono.monotone hu_lepi⟩
                ⟨hT0 ▸ hTmono.monotone hv_ge0, hTpi ▸ hTmono.monotone hv_lepi⟩ hTlt
              simp only [y]; nlinarith
            · intro hkj
              have hvlt : vk < uNode g j := by
                unfold uNode; simp only [vk]
                rw [div_lt_div_iff₀ hgpos (by positivity)]
                have : 2 * (k : ℝ) < 2 * (j : ℝ) + 1 := by
                  have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
                  linarith
                have hpg : 0 < Real.pi * (g : ℝ) := mul_pos Real.pi_pos hgpos
                nlinarith
              have hTlt := hTmono hvlt
              have hcos := Real.strictAntiOn_cos
                ⟨hT0 ▸ hTmono.monotone hv_ge0, hTpi ▸ hTmono.monotone hv_lepi⟩
                ⟨hT0 ▸ hTmono.monotone hu_ge0, hTpi ▸ hTmono.monotone hu_lepi⟩ hTlt
              simp only [y]; nlinarith
          -- Split product into range k (all negative) and Ico k g (all positive)
          have hsplit : Finset.range g = Finset.range k ∪ Finset.Ico k g := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
          have hdisj : Disjoint (Finset.range k) (Finset.Ico k g) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          rw [hsplit, Finset.prod_union hdisj, ← mul_assoc]
          have hneg_prod : 0 < (-1 : ℝ) ^ k * ∏ j ∈ Finset.range k,
              (Polynomial.X - Polynomial.C (2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode g j)))).eval (y k) := by
            have h1 : (-1 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (-1 : ℝ) := by simp
            rw [h1, ← Finset.prod_mul_distrib]
            refine Finset.prod_pos fun j hj => ?_
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            have hlt := (hfac j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))).1
              (Finset.mem_range.mp hj)
            linarith
          have hpos_prod : 0 < ∏ j ∈ Finset.Ico k g,
              (Polynomial.X - Polynomial.C (2 * Real.sqrt q * Real.cos (TMapReal q prof a (uNode g j)))).eval (y k) := by
            refine Finset.prod_pos fun j hj => ?_
            simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
            exact (hfac j (Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)).2 (Finset.mem_Ico.mp hj).1
          exact mul_pos hneg_prod hpos_prod
        -- Bound |(prefixPoly t).eval (y k) - (PRef g).eval (y k)| < |(PRef g).eval (y k)|
        have hpert_lt : |(prefixPoly q prof a g t).eval (y k) - (PRef q prof a g).eval (y k)| <
            |(PRef q prof a g).eval (y k)| := by
          have hP_lo := (proposition_estimates_interval hq2 prof ha (by omega : 1 ≤ g) vk).1
          rw [hcos_kv, mul_one] at hP_lo
          have hW_ge := (proposition_estimates_growth hq2 prof ha θk).2.2
          have hW_pos : 0 < WFunc q prof.D₀ a θk := lt_of_lt_of_le (Real.exp_pos _) hW_ge
          have hPg_pos : 0 < |(PRef q prof a g).eval (y k)| :=
            lt_of_lt_of_le (by have := c2Const_pos q prof; positivity) hP_lo
          have hdiff_eq : (prefixPoly q prof a g t).eval (y k) - (PRef q prof a g).eval (y k) =
              ∑ j ∈ Finset.Icc 1 g, t j * (PRef q prof a (g - j)).eval (y k) := by
            unfold prefixPoly
            have hsum_ev : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j) * PRef q prof a (g - j)).eval (y k) =
                ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j) * PRef q prof a (g - j)).eval (y k) :=
              map_sum (Polynomial.evalRingHom (y k)) _ _
            rw [Polynomial.eval_add, add_sub_cancel_left, hsum_ev]
            refine Finset.sum_congr rfl fun j _ => by simp
          rw [hdiff_eq]
          have hterm_le : ∀ j ∈ Finset.Icc 1 g,
              |t j * (PRef q prof a (g - j)).eval (y k)| ≤
              2 * C2Const q prof * WFunc q prof.D₀ a θk ^ g * (|t j| * Real.exp (-(lam * (j : ℝ)))) := by
            intro j hj
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjg : j ≤ g := (Finset.mem_Icc.mp hj).2
            rw [abs_mul]
            have hPj_le : |(PRef q prof a (g - j)).eval (y k)| ≤
                2 * C2Const q prof * WFunc q prof.D₀ a θk ^ (g - j) := by
              by_cases hgj : g - j = 0
              · rw [hgj, PRef_zero, Polynomial.eval_one, abs_one, pow_zero, mul_one]
                linarith [C2Const_ge_one hq2 prof]
              · have hhi := (proposition_estimates_interval hq2 prof ha (by omega : 1 ≤ g - j) vk).2
                have hcos1 : |Real.cos (((g - j : ℕ) : ℝ) * vk)| ≤ 1 := Real.abs_cos_le_one _
                calc |(PRef q prof a (g - j)).eval (y k)|
                    ≤ C2Const q prof * (2 * |Real.cos (((g - j : ℕ) : ℝ) * vk)|) * WFunc q prof.D₀ a θk ^ (g - j) := hhi
                  _ ≤ C2Const q prof * (2 * 1) * WFunc q prof.D₀ a θk ^ (g - j) := by
                      have := C2Const_pos q prof; gcongr
                  _ = 2 * C2Const q prof * WFunc q prof.D₀ a θk ^ (g - j) := by ring
            have hW_split : WFunc q prof.D₀ a θk ^ (g - j) =
                WFunc q prof.D₀ a θk ^ g * (WFunc q prof.D₀ a θk ^ j)⁻¹ := by
              have h1 : WFunc q prof.D₀ a θk ^ g = WFunc q prof.D₀ a θk ^ (g - j) * WFunc q prof.D₀ a θk ^ j := by
                rw [← pow_add, Nat.sub_add_cancel hjg]
              rw [h1, mul_inv_cancel_right₀ (pow_ne_zero j hW_pos.ne')]
            have hW_inv : (WFunc q prof.D₀ a θk ^ j)⁻¹ ≤ Real.exp (-(lam * (j : ℝ))) := by
              rw [Real.exp_neg, Real.exp_mul, Real.rpow_natCast]
              exact inv_anti₀ (pow_pos (Real.exp_pos _) j) (pow_le_pow_left₀ (Real.exp_pos _).le hW_ge j)
            calc |t j| * |(PRef q prof a (g - j)).eval (y k)|
                ≤ |t j| * (2 * C2Const q prof * WFunc q prof.D₀ a θk ^ (g - j)) :=
                  mul_le_mul_of_nonneg_left hPj_le (abs_nonneg _)
              _ = (2 * C2Const q prof * WFunc q prof.D₀ a θk ^ g) * (|t j| * (WFunc q prof.D₀ a θk ^ j)⁻¹) := by
                  rw [hW_split]; ring
              _ ≤ (2 * C2Const q prof * WFunc q prof.D₀ a θk ^ g) * (|t j| * Real.exp (-(lam * (j : ℝ)))) := by
                  have := C2Const_pos q prof; gcongr
          -- Split sum into 1..K and (K+1)..g
          have hsum_le : |∑ j ∈ Finset.Icc 1 g, t j * (PRef q prof a (g - j)).eval (y k)| ≤
              (2 * C2Const q prof * WFunc q prof.D₀ a θk ^ g) *
                ((2 * C1Const q prof / (Real.exp lam - 1)) * Real.exp (-(η * (g : ℝ) / 2)) +
                 ((D : ℝ) / (1 - Real.exp (-(lam / 2)))) * Real.exp (-(lam * δ * (g : ℝ) / 2))) := by
            calc |∑ j ∈ Finset.Icc 1 g, t j * (PRef q prof a (g - j)).eval (y k)|
                ≤ ∑ j ∈ Finset.Icc 1 g, |t j * (PRef q prof a (g - j)).eval (y k)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ Finset.Icc 1 g, (2 * C2Const q prof * WFunc q prof.D₀ a θk ^ g * (|t j| * Real.exp (-(lam * (j : ℝ))))) :=
                  Finset.sum_le_sum hterm_le
              _ = (2 * C2Const q prof * WFunc q prof.D₀ a θk ^ g) *
                    ∑ j ∈ Finset.Icc 1 g, |t j| * Real.exp (-(lam * (j : ℝ))) := (Finset.mul_sum _ _ _).symm
              _ ≤ _ := by
                  refine mul_le_mul_of_nonneg_left ?_ (by have := C2Const_pos q prof; positivity)
                  have hsplit : Finset.Icc 1 g = Finset.Icc 1 K ∪ Finset.Icc (K + 1) g := by
                    ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
                  have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) g) := by
                    rw [Finset.disjoint_left]; intro j h1 h2
                    simp only [Finset.mem_Icc] at h1 h2; omega
                  rw [hsplit, Finset.sum_union hdisj]
                  refine add_le_add ?_ ?_
                  · -- 1..K sum ≤ (2 C₁ / (e^λ - 1)) e^{-η g / 2}
                    have hgeom_sum : ∑ j ∈ Finset.Icc 1 K, Real.exp (-(lam * (j : ℝ))) ≤
                        1 / (Real.exp lam - 1) := by
                      have hr1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
                      have hts := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left (Real.exp (-lam))
                      have hsum_eq : Real.exp (-lam) * (1 - Real.exp (-lam))⁻¹ = 1 / (Real.exp lam - 1) := by
                        rw [Real.exp_neg]
                        have he : Real.exp lam ≠ 0 := (Real.exp_pos _).ne'
                        have he1 : Real.exp lam - 1 ≠ 0 := by linarith [Real.one_lt_exp_iff.mpr hlam_pos]
                        field_simp [he, he1]
                      rw [← hsum_eq]
                      have hbij : ∑ j ∈ Finset.Icc 1 K, Real.exp (-(lam * (j : ℝ))) =
                          ∑ j ∈ Finset.range K, Real.exp (-lam) * Real.exp (-lam) ^ j := by
                        refine Finset.sum_bij (fun j _ => j - 1)
                          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
                          (fun j1 hj1 j2 hj2 h => by have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega)
                          (fun i hi => ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
                          (fun j hj => ?_)
                        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
                        rw [← pow_succ', Nat.sub_add_cancel hj1, ← Real.exp_nat_mul]; congr 1; ring
                      rw [hbij]
                      exact hts.summable.sum_le_tsum (Finset.range K) (fun _ _ => by positivity) |>.trans_eq hts.tsum_eq
                    calc ∑ j ∈ Finset.Icc 1 K, |t j| * Real.exp (-(lam * (j : ℝ)))
                        ≤ ∑ j ∈ Finset.Icc 1 K, (2 * C1Const q prof * Real.exp (-(η * (g : ℝ) / 2))) * Real.exp (-(lam * (j : ℝ))) :=
                          Finset.sum_le_sum fun j hj => by
                            rw [hagree j hj]; exact mul_le_mul_of_nonneg_right (ht₀_bound j hj) (Real.exp_pos _).le
                      _ = (2 * C1Const q prof * Real.exp (-(η * (g : ℝ) / 2))) * ∑ j ∈ Finset.Icc 1 K, Real.exp (-(lam * (j : ℝ))) :=
                          (Finset.mul_sum _ _ _).symm
                      _ ≤ (2 * C1Const q prof * Real.exp (-(η * (g : ℝ) / 2))) * (1 / (Real.exp lam - 1)) := by
                          have := C1Const_pos hq2 prof; gcongr
                      _ = 2 * C1Const q prof / (Real.exp lam - 1) * Real.exp (-(η * (g : ℝ) / 2)) := by ring
                  · -- (K+1)..g sum ≤ (D / (1 - e^{-λ/2})) e^{-λ δ g / 2}
                    have hgeom_tail : ∑ j ∈ Finset.Icc (K + 1) g, Real.exp (-(lam * (j : ℝ) / 2)) ≤
                        Real.exp (-(lam * δ * (g : ℝ) / 2)) / (1 - Real.exp (-(lam / 2))) := by
                      have hr1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
                      have hts := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1).mul_left
                        (Real.exp (-(lam * ((K + 1 : ℕ) : ℝ) / 2)))
                      have hbij : ∑ j ∈ Finset.Icc (K + 1) g, Real.exp (-(lam * (j : ℝ) / 2)) =
                          ∑ i ∈ Finset.range (g - K), Real.exp (-(lam * ((K + 1 : ℕ) : ℝ) / 2)) * Real.exp (-(lam / 2)) ^ i := by
                        refine Finset.sum_bij (fun j _ => j - (K + 1))
                          (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
                          (fun j1 hj1 j2 hj2 h => by have := Finset.mem_Icc.mp hj1; have := Finset.mem_Icc.mp hj2; omega)
                          (fun i hi => ⟨K + 1 + i, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩, by omega⟩)
                          (fun j hj => ?_)
                        have hj1 : K + 1 ≤ j := (Finset.mem_Icc.mp hj).1
                        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
                        rw [Nat.cast_sub hj1]; push_cast; ring
                      rw [hbij]
                      have hle1 := hts.summable.sum_le_tsum (Finset.range (g - K)) (fun _ _ => by positivity) |>.trans_eq hts.tsum_eq
                      rw [← div_eq_mul_inv] at hle1
                      refine hle1.trans ?_
                      have hK1 : δ * (g : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
                        have := Nat.lt_floor_add_one (δ * (g : ℝ)); unfold K KPrefix at *; push_cast; linarith
                      have hexp_le : Real.exp (-(lam * ((K + 1 : ℕ) : ℝ) / 2)) ≤ Real.exp (-(lam * δ * (g : ℝ) / 2)) :=
                        Real.exp_le_exp.mpr (by nlinarith)
                      exact div_le_div_of_nonneg_right hexp_le (by linarith)
                    calc ∑ j ∈ Finset.Icc (K + 1) g, |t j| * Real.exp (-(lam * (j : ℝ)))
                        ≤ ∑ j ∈ Finset.Icc (K + 1) g, ((D : ℝ) * Real.exp (lam * (j : ℝ) / 2)) * Real.exp (-(lam * (j : ℝ))) :=
                          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hbound j hj) (Real.exp_pos _).le
                      _ = (D : ℝ) * ∑ j ∈ Finset.Icc (K + 1) g, Real.exp (-(lam * (j : ℝ) / 2)) := by
                          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
                          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
                      _ ≤ (D : ℝ) * (Real.exp (-(lam * δ * (g : ℝ) / 2)) / (1 - Real.exp (-(lam / 2)))) :=
                          mul_le_mul_of_nonneg_left hgeom_tail (Nat.cast_nonneg D)
                      _ = (D : ℝ) / (1 - Real.exp (-(lam / 2))) * Real.exp (-(lam * δ * (g : ℝ) / 2)) := by ring
          have hlt1 := hG₂ g hg2
          have hc2 := c2Const_pos q prof
          calc |∑ j ∈ Finset.Icc 1 g, t j * (PRef q prof a (g - j)).eval (y k)|
              ≤ (2 * C2Const q prof * WFunc q prof.D₀ a θk ^ g) *
                  ((2 * C1Const q prof / (Real.exp lam - 1)) * Real.exp (-(η * (g : ℝ) / 2)) +
                   ((D : ℝ) / (1 - Real.exp (-(lam / 2)))) * Real.exp (-(lam * δ * (g : ℝ) / 2))) := hsum_le
            _ = (c2Const q prof * 2 * WFunc q prof.D₀ a θk ^ g) *
                  ((C2Const q prof / c2Const q prof) *
                    ((2 * C1Const q prof / (Real.exp lam - 1)) * Real.exp (-(η * (g : ℝ) / 2)) +
                     ((D : ℝ) / (1 - Real.exp (-(lam / 2)))) * Real.exp (-(lam * δ * (g : ℝ) / 2)))) := by
                field_simp [hc2.ne']
            _ < (c2Const q prof * 2 * WFunc q prof.D₀ a θk ^ g) * 1 :=
                mul_lt_mul_of_pos_left hlt1 (by positivity)
            _ = c2Const q prof * 2 * WFunc q prof.D₀ a θk ^ g := mul_one _
            _ ≤ |(PRef q prof a g).eval (y k)| := hP_lo
        -- Combine strict sign of PRef g with |P - PRef g| < |PRef g|
        have hsign_eq : (-1 : ℝ) ^ k * (prefixPoly q prof a g t).eval (y k) =
            (-1 : ℝ) ^ k * (PRef q prof a g).eval (y k) +
            (-1 : ℝ) ^ k * ((prefixPoly q prof a g t).eval (y k) - (PRef q prof a g).eval (y k)) := by ring
        rw [hsign_eq]
        have habs_P : |(-1 : ℝ) ^ k * (PRef q prof a g).eval (y k)| = |(PRef q prof a g).eval (y k)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        have habs_diff : |(-1 : ℝ) ^ k * ((prefixPoly q prof a g t).eval (y k) - (PRef q prof a g).eval (y k))| =
            |(prefixPoly q prof a g t).eval (y k) - (PRef q prof a g).eval (y k)| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [← abs_of_pos hPRef_sign, habs_P]
        linarith [neg_abs_le ((-1 : ℝ) ^ k * ((prefixPoly q prof a g t).eval (y k) - (PRef q prof a g).eval (y k))), habs_diff]
      exact complex_roots_real_in_open_interval_of_sign_changes (by omega) (by positivity) hP_mon hP_deg y hy_dec hyg hy0 hsign
    -- Step 3: (HZ1) Trinomial avoidance
    have hL_eq_recip : (reciprocalL q g P).map (Int.castRingHom ℂ) = prefixRecip q prof a g t := by
      apply Polynomial.funext
      intro z
      by_cases hz : z = 0
      · subst hz
        have h1 : ((reciprocalL q g P).map (Int.castRingHom ℂ)).eval 0 = 1 := by
          rw [reciprocalL_map]
          have hP_c_mon : (P.map (Int.castRingHom ℂ)).Monic := hP_mon.map _
          have hP_c_deg : (P.map (Int.castRingHom ℂ)).natDegree = g := by
            rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]
          have hlc : (P.map (Int.castRingHom ℂ)).coeff g = 1 := by
            simpa [hP_c_deg] using hP_c_mon.coeff_natDegree
          exact reciprocalL_eval_zero q g _ hlc
        have h2 : (prefixRecip q prof a g t).eval 0 = 1 := by
          unfold prefixRecip
          have hsum_ev : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 =
              ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 :=
            map_sum (Polynomial.evalRingHom (0 : ℂ)) _ _
          rw [Polynomial.eval_add, LRef_eval_zero, hsum_ev]
          have h0 : ∑ j ∈ Finset.Icc 1 g,
              (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]
          rw [h0, add_zero]
        rw [h1, h2]
      · rw [reciprocalL_map, reciprocalL_eval q g _ (by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]) hz,
          prefixRecip_eval_eq_z_pow_mul_prefixPoly hq2 prof ha g t hz]
        have hcomp : P.map (Int.castRingHom ℂ) = (prefixPoly q prof a g t).map (algebraMap ℝ ℂ) := by
          rw [← hP_mapR, Polynomial.map_map]; rfl
        rw [hcomp]
    have hHZ1 : ∀ A : ℤ, palindromicF q g P ≠
        Polynomial.X ^ (2 * g) + Polynomial.C A * Polynomial.X ^ g + Polynomial.C ((q : ℤ) ^ g) := by
      intro A htrinom
      -- Deduce reciprocalL q g P = 1 + A X^g + q^g X^{2g}
      have hL_trinom : (reciprocalL q g P).map (Int.castRingHom ℂ) =
          1 + Polynomial.C (A : ℂ) * Polynomial.X ^ g + Polynomial.C ((q : ℂ) ^ g) * Polynomial.X ^ (2 * g) := by
        apply Polynomial.funext
        intro z
        by_cases hz : z = 0
        · subst hz
          rw [hL_eq_recip]
          have h2 : (prefixRecip q prof a g t).eval 0 = 1 := by
            unfold prefixRecip
            have hsum_ev : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 =
                ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 :=
              map_sum (Polynomial.evalRingHom (0 : ℂ)) _ _
            rw [Polynomial.eval_add, LRef_eval_zero, hsum_ev]
            have h0 : ∑ j ∈ Finset.Icc 1 g,
                (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]
            rw [h0, add_zero]
          rw [h2]; simp [zero_pow (by omega : g ≠ 0), zero_pow (by omega : 2 * g ≠ 0)]
        · rw [reciprocalL_map, reciprocalL_eq_palindromicF_inv q g _ (by
            rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]) hz,
            ← palindromicF_map, htrinom]
          simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
            Polynomial.map_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one, map_pow, map_natCast,
            Polynomial.map_natCast, Polynomial.eval_natCast]
          have hA : (Int.castRingHom ℂ) A = (A : ℂ) := rfl
          rw [hA, inv_pow, inv_pow]
          have h2g : z ^ (2 * g) = z ^ g * z ^ g := by rw [two_mul, pow_add]
          rw [h2g]
          field_simp [hz]
      rw [hL_eq_recip] at hL_trinom
      by_cases hb_pos : ∃ d ∈ Finset.Icc 1 prof.D₀, 0 < prof.b d
      · -- Case 1: b ≢ 0. Then coeff d₀ of L is ⌊g b_{d₀}⌋ ≥ 1, contradicting coeff d₀ = 0!
        obtain ⟨d₀, hd₀_Icc, hd₀_leK, hd₀_fl, hd₀_min⟩ := hG₅ g hg5 hb_pos
        have hd₀_ge1 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd₀_Icc).1
        have hcoeff_0 : (prefixRecip q prof a g t).coeff d₀ = 0 := by
          rw [hL_trinom]
          simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
            Polynomial.coeff_X_pow]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring
        have hcoeff_match := hmatch_L d₀ hd₀_leK
        rw [hcoeff_0] at hcoeff_match
        -- Compute PowerSeries.coeff d₀ (targetEulerPS q prof g) = ⌊g * prof.b d₀⌋ ≥ 1!
        have hps_d0 : PowerSeries.coeff d₀ (targetEulerPS q prof g) = (Nat.floor ((g : ℝ) * prof.b d₀) : ℤ) := by
          let eInv : ℕ → PowerSeries ℤ := fun d => (((oneSubXPowUnit (R := ℤ) d)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
          have heInv_mul : ∀ d : ℕ, 1 ≤ d → (1 - PowerSeries.X ^ d) * eInv d = 1 := fun d hd => by
            simpa [eInv, val_oneSubXPowUnit hd] using Units.mul_inv (oneSubXPowUnit (R := ℤ) d)
          have heInv_c0 : ∀ d : ℕ, 1 ≤ d → PowerSeries.coeff 0 (eInv d) = 1 := fun d hd => by
            have h0 := congrArg (PowerSeries.coeff 0) (heInv_mul d hd)
            rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, if_pos rfl,
              PowerSeries.coeff_X_pow_mul'] at h0
            rw [if_neg (by omega : ¬ d ≤ 0), sub_zero] at h0; exact h0
          have heInv_clt : ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ, 1 ≤ k → k < d → PowerSeries.coeff k (eInv d) = 0 := fun d hd k hk1 hkd => by
            have hk := congrArg (PowerSeries.coeff k) (heInv_mul d hd)
            rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, if_neg (by omega),
              PowerSeries.coeff_X_pow_mul', if_neg (by omega : ¬ d ≤ k), sub_zero] at hk
            exact hk
          have heInv_cd : ∀ d : ℕ, 1 ≤ d → PowerSeries.coeff d (eInv d) = 1 := fun d hd => by
            have hd_eq := congrArg (PowerSeries.coeff d) (heInv_mul d hd)
            rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, if_neg (by omega),
              PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, heInv_c0 d hd] at hd_eq
            linarith
          unfold targetEulerPS
          change PowerSeries.coeff d₀ (∏ d ∈ Finset.Icc 1 prof.D₀, (eInv d) ^ Nat.floor ((g : ℝ) * prof.b d)) = _
          have hprod_eq : ∏ d ∈ Finset.Icc 1 prof.D₀, (eInv d) ^ Nat.floor ((g : ℝ) * prof.b d) =
              (eInv d₀) ^ Nat.floor ((g : ℝ) * prof.b d₀) *
              ∏ d ∈ (Finset.Icc 1 prof.D₀).filter (fun d => d₀ < d), (eInv d) ^ Nat.floor ((g : ℝ) * prof.b d) := by
            have hsplit : Finset.Icc 1 prof.D₀ =
                (Finset.Icc 1 prof.D₀).filter (fun d => d < d₀) ∪
                ({d₀} ∪ (Finset.Icc 1 prof.D₀).filter (fun d => d₀ < d)) := by
              ext d; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
              constructor
              · intro hd; rcases lt_trichotomy d d₀ with h | rfl | h
                · exact Or.inl ⟨hd, h⟩
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr ⟨hd, h⟩)
              · rintro (⟨hd, _⟩ | rfl | ⟨hd, _⟩); exact hd; exact Finset.mem_Icc.mp hd₀_Icc; exact hd
            have hdisj1 : Disjoint ((Finset.Icc 1 prof.D₀).filter (fun d => d < d₀))
                ({d₀} ∪ (Finset.Icc 1 prof.D₀).filter (fun d => d₀ < d)) := by
              rw [Finset.disjoint_left]; intro d h1 h2
              simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton] at h1 h2; omega
            have hdisj2 : Disjoint ({d₀} : Finset ℕ) ((Finset.Icc 1 prof.D₀).filter (fun d => d₀ < d)) := by
              rw [Finset.disjoint_left]; intro d h1 h2
              simp only [Finset.mem_singleton, Finset.mem_filter] at h1 h2; omega
            conv_lhs => rw [hsplit]
            rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton]
            have hlo1 : ∏ d ∈ (Finset.Icc 1 prof.D₀).filter (fun d => d < d₀),
                (eInv d) ^ Nat.floor ((g : ℝ) * prof.b d) = 1 :=
              Finset.prod_eq_one fun d hd => by
                rw [hd₀_min d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2, mul_zero, Nat.floor_zero, pow_zero]
            rw [hlo1, one_mul]
          rw [hprod_eq]
          set Tail := ∏ d ∈ (Finset.Icc 1 prof.D₀).filter (fun d => d₀ < d),
            (eInv d) ^ Nat.floor ((g : ℝ) * prof.b d)
          have hTail_coeff : ∀ k ≤ d₀, PowerSeries.coeff k Tail = if k = 0 then 1 else 0 := by
            have hfac_coeff : ∀ d, d₀ < d → ∀ m : ℕ, ∀ k ≤ d₀,
                PowerSeries.coeff k ((eInv d) ^ m) = if k = 0 then 1 else 0 := by
              intro d hd m
              induction m with
              | zero => intro k _; rw [pow_zero, PowerSeries.coeff_one]
              | succ n ih =>
                intro k hk
                rw [pow_succ, PowerSeries.coeff_mul,
                  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i ((eInv d) ^ n) * PowerSeries.coeff j (eInv d))]
                by_cases hk0 : k = 0
                · subst hk0
                  rw [Finset.sum_range_one, Nat.sub_zero, ih 0 (Nat.zero_le d₀), if_pos rfl,
                    heInv_c0 d (by omega), one_mul]
                · rw [if_neg hk0]
                  refine Finset.sum_eq_zero fun i hi => ?_
                  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                  by_cases hi0 : i = 0
                  · subst hi0; simp [heInv_clt d (by omega) k (by omega) (by omega)]
                  · rw [ih i (by omega), if_neg hi0, zero_mul]
            suffices hs : ∀ s : Finset ℕ, (∀ d ∈ s, d₀ < d) → ∀ k ≤ d₀,
                PowerSeries.coeff k (∏ d ∈ s, (eInv d) ^ Nat.floor ((g : ℝ) * prof.b d)) =
                if k = 0 then 1 else 0 by
              exact hs _ fun d hd => (Finset.mem_filter.mp hd).2
            intro s; induction s using Finset.induction_on with
            | empty => intro _ k _; rw [Finset.prod_empty, PowerSeries.coeff_one]
            | insert d u hdu ih =>
              intro hu k hk
              rw [Finset.prod_insert hdu, PowerSeries.coeff_mul,
                Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
                  PowerSeries.coeff i ((eInv d) ^ Nat.floor ((g : ℝ) * prof.b d)) *
                  PowerSeries.coeff j (∏ x ∈ u, (eInv x) ^ Nat.floor ((g : ℝ) * prof.b x)))]
              by_cases hk0 : k = 0
              · subst hk0
                rw [Finset.sum_range_one, Nat.sub_zero,
                  hfac_coeff d (hu d (Finset.mem_insert_self d u)) _ 0 (Nat.zero_le d₀),
                  ih (fun x hx => hu x (Finset.mem_insert_of_mem hx)) 0 (Nat.zero_le d₀),
                  if_pos rfl, one_mul]
              · rw [if_neg hk0]
                refine Finset.sum_eq_zero fun i hi => ?_
                have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                by_cases hi0 : i = 0
                · subst hi0
                  rw [Nat.sub_zero, ih (fun x hx => hu x (Finset.mem_insert_of_mem hx)) k hk, if_neg hk0, mul_zero]
                · rw [hfac_coeff d (hu d (Finset.mem_insert_self d u)) _ i (by omega), if_neg hi0, zero_mul]
          rw [PowerSeries.coeff_mul,
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
              PowerSeries.coeff i ((eInv d₀) ^ Nat.floor ((g : ℝ) * prof.b d₀)) * PowerSeries.coeff j Tail),
            Finset.sum_eq_single d₀]
          · rw [Nat.sub_self, hTail_coeff 0 (Nat.zero_le _), if_pos rfl, mul_one]
            have hpow_d0 : ∀ m : ℕ, PowerSeries.coeff d₀ ((eInv d₀) ^ m) = (m : ℤ) := by
              intro m; induction m with
              | zero => rw [pow_zero, PowerSeries.coeff_one, if_neg (by omega)]; rfl
              | succ n ih =>
                rw [pow_succ, PowerSeries.coeff_mul,
                  Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
                    PowerSeries.coeff i ((eInv d₀) ^ n) * PowerSeries.coeff j (eInv d₀))]
                have hsplit' : Finset.range (d₀ + 1) = {0} ∪ ({d₀} ∪ Finset.Ioo 0 d₀) := by
                  ext i; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioo]; omega
                have hd1 : Disjoint ({0} : Finset ℕ) ({d₀} ∪ Finset.Ioo 0 d₀) := by
                  rw [Finset.disjoint_left]; intro i h1 h2
                  simp only [Finset.mem_singleton, Finset.mem_union, Finset.mem_Ioo] at h1 h2; omega
                have hd2 : Disjoint ({d₀} : Finset ℕ) (Finset.Ioo 0 d₀) := by
                  rw [Finset.disjoint_left]; intro i h1 h2
                  simp only [Finset.mem_singleton, Finset.mem_Ioo] at h1 h2; omega
                rw [hsplit', Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton, Finset.sum_singleton]
                have hmid0 : ∑ i ∈ Finset.Ioo 0 d₀,
                    PowerSeries.coeff i ((eInv d₀) ^ n) * PowerSeries.coeff (d₀ - i) (eInv d₀) = 0 :=
                  Finset.sum_eq_zero fun i hi => by
                    have := Finset.mem_Ioo.mp hi
                    rw [heInv_clt d₀ hd₀_ge1 (d₀ - i) (by omega) (by omega), mul_zero]
                have h0_pow : PowerSeries.coeff 0 ((eInv d₀) ^ n) = 1 := by
                  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
                    heInv_c0 d₀ hd₀_ge1, one_pow]
                rw [Nat.sub_zero, Nat.sub_self, h0_pow, ih, heInv_cd d₀ hd₀_ge1,
                  heInv_c0 d₀ hd₀_ge1, hmid0]; push_cast; ring
            exact hpow_d0 _
          · intro i hi hne
            have hid : i < d₀ := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
            rw [hTail_coeff (d₀ - i) (by omega), if_neg (by omega), mul_zero]
          · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d₀)) hnot
        rw [hps_d0] at hcoeff_match
        have hfl0 : Nat.floor ((g : ℝ) * prof.b d₀) = 0 := by exact_mod_cast hcoeff_match.symm
        omega
      · -- Case 2: b ≡ 0. Then LRef g = 1 + q^g X^{2g}, so ∑_{j=1}^g t_j X^j LRef (g-j) = A X^g,
        -- forcing t_1 = ⋯ = t_{g-1} = 0, contradicting t (K + 1) ≠ 0!
        push Not at hb_pos
        have hb0 : ∀ d ∈ Finset.Icc 1 prof.D₀, prof.b d = 0 := fun d hd =>
          le_antisymm (hb_pos d hd) (prof.hb_nonneg d)
        have ha0 : ∀ d ∈ Finset.Icc 1 prof.D₀, a d = 0 := fun d hd => by
          simp only [a, StrictInteriorProfile.truncProfile, hb0 d hd, mul_zero, Int.floor_zero, Int.cast_zero, zero_div, ite_self]
        have havoid_true : avoidZero = true := by
          simp only [avoidZero, decide_eq_true_eq]; exact hb0
        have htK1_ne : t (K + 1) ≠ 0 := havoid havoid_true
        have hLRef0 := LRef_zero_profile hq2 prof ha ha0 (by omega : 1 ≤ g)
        -- Subtract LRef g from hL_trinom: ∑_{j=1}^g t_j X^j LRef (g-j) = A X^g
        have hsum_A : ∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j) =
            Polynomial.C (A : ℂ) * Polynomial.X ^ g := by
          unfold prefixRecip at hL_trinom
          rw [hLRef0] at hL_trinom
          linear_combination hL_trinom
        -- By strong induction on j ∈ 1..(g - 1), extract coeff j of hsum_A to get t j = 0!
        have ht_zero : ∀ j : ℕ, 1 ≤ j → j ≤ g - 1 → t j = 0 := by
          intro j
          induction j using Nat.strong_induction_on with
          | _ j ih =>
            intro hj1 hjg
            have hcj := congrArg (fun Q => Q.coeff j) hsum_A
            have hsum_c : (∑ i ∈ Finset.Icc 1 g, Polynomial.C (t i : ℂ) * Polynomial.X ^ i * LRef q prof a (g - i)).coeff j =
                ∑ i ∈ Finset.Icc 1 g, (Polynomial.C (t i : ℂ) * Polynomial.X ^ i * LRef q prof a (g - i)).coeff j :=
              map_sum (Polynomial.lcoeff ℂ j) _ _
            rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero, hsum_c] at hcj
            rw [Finset.sum_eq_single j] at hcj
            · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
                Polynomial.coeff_zero_eq_eval_zero, LRef_eval_zero, mul_one] at hcj
              exact_mod_cast hcj
            · intro i hi hne
              have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
              by_cases hij : i < j
              · rw [ih i hij hi1 (by omega)]; simp
              · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_neg (by omega), mul_zero]
            · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hj1, by omega⟩) hnot
        exact htK1_ne (ht_zero (K + 1) (by omega) (by omega))
    -- Step 4: Assemble (HZ1)–(HZ5) and call M.realize_ppav!
    haveI : Fact l.Prime := ⟨hl_prime⟩
    have hHZ : HoweZhuConditions q g P :=
      { hg := by omega
        hmonic := hP_mon
        hdeg := hP_deg
        hz1 := hHZ1
        hz2 := hHZ2
        hz3 := hP_gcd
        hz4 := ⟨p, hp, hP_irred_p⟩
        hz5 := ⟨l, hl_prime, Ql, Polynomial.X, Polynomial.monic_X, Polynomial.natDegree_X,
          hQl_mon, hQl_deg, hQl_irred, hP_mod_l⟩ }
    obtain ⟨A, hA_dim, hA_frob⟩ := M.realize_ppav g P hHZ ⟨ℓ, hℓ_prime, hval_ell⟩
    -- Step 5: All-degree positivity B_d(A) ∈ ℤ_{≥ 0} and exact prefix 1 ≤ d ≤ c g
    have hL_prod_roots : (reciprocalL q g P).map (Int.castRingHom ℂ) =
        (((M.frobPoly A).aroots ℂ).map (fun α => 1 - Polynomial.C α * Polynomial.X)).prod := by
      have hf_mon : (M.frobPoly A).Monic := M.frobPoly_monic A
      have hf_deg : (M.frobPoly A).natDegree = 2 * g := by rw [M.frobPoly_natDegree A, hA_dim]
      have hf_splits : ((M.frobPoly A).map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
      have hf_eq_prod := hf_splits.eq_prod_roots_of_monic (hf_mon.map (algebraMap ℤ ℂ))
      have hcard_roots : ((M.frobPoly A).aroots ℂ).card = 2 * g := by
        rw [Polynomial.aroots_def, ← Polynomial.Splits.natDegree_eq_card_roots hf_splits,
          Polynomial.natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective), hf_deg]
      apply Polynomial.funext
      intro z
      by_cases hz : z = 0
      · subst hz
        rw [hL_eq_recip]
        have h1 : (prefixRecip q prof a g t).eval 0 = 1 := by
          unfold prefixRecip
          have hsum_ev : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 =
              ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 :=
            map_sum (Polynomial.evalRingHom (0 : ℂ)) _ _
          rw [Polynomial.eval_add, LRef_eval_zero, hsum_ev]
          have h0 : ∑ j ∈ Finset.Icc 1 g,
              (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 = 0 :=
            Finset.sum_eq_zero fun j hj => by simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]
          rw [h0, add_zero]
        rw [h1, Polynomial.eval_multiset_prod]
        have hprod1 : ((((M.frobPoly A).aroots ℂ).map (fun α => 1 - Polynomial.C α * Polynomial.X)).map
            (Polynomial.eval 0)).prod = 1 := by
          rw [Multiset.map_map]; refine Multiset.prod_eq_one fun x hx => ?_
          obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hx; simp
        rw [hprod1]
      · rw [reciprocalL_map, reciprocalL_eq_palindromicF_inv q g _ (by
          rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP_deg]) hz,
          ← palindromicF_map, ← hA_frob]
        change z ^ (2 * g) * ((M.frobPoly A).map (algebraMap ℤ ℂ)).eval z⁻¹ = _
        conv_lhs => rw [hf_eq_prod]
        rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
        have hprod_mul : z ^ (2 * g) * (((M.frobPoly A).aroots ℂ).map (fun α => z⁻¹ - α)).prod =
            (((M.frobPoly A).aroots ℂ).map (fun α => 1 - α * z)).prod := by
          have hgen : ∀ S : Multiset ℂ, z ^ S.card * (S.map (fun α => z⁻¹ - α)).prod =
              (S.map (fun α => 1 - α * z)).prod := by
            intro S; induction S using Multiset.induction_on with
            | empty => simp
            | cons α S ih =>
              simp only [Multiset.card_cons, pow_succ, Multiset.map_cons, Multiset.prod_cons]
              calc z ^ S.card * z * ((z⁻¹ - α) * (S.map (fun β => z⁻¹ - β)).prod)
                  = (z * (z⁻¹ - α)) * (z ^ S.card * (S.map (fun β => z⁻¹ - β)).prod) := by ring
                _ = (1 - α * z) * (S.map (fun β => 1 - β * z)).prod := by
                    rw [ih, mul_sub, mul_inv_cancel₀ hz, mul_comm z α]
          rw [← hcard_roots]; exact hgen _
        simpa [Function.comp_def, Polynomial.aroots_def] using hprod_mul
    -- Apply Lemma 1 (integrality and prefix matching)
    have hL0 : (reciprocalL q g P).coeff 0 = 1 := by
      have h1 : (((reciprocalL q g P).coeff 0 : ℤ) : ℂ) = 1 := by
        have hcm := Polynomial.coeff_map (f := Int.castRingHom ℂ) (p := reciprocalL q g P) 0
        simp only [eq_intCast] at hcm
        rw [← hcm, hL_eq_recip, Polynomial.coeff_zero_eq_eval_zero]
        unfold prefixRecip
        have hsum_ev : (∑ j ∈ Finset.Icc 1 g, Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 =
            ∑ j ∈ Finset.Icc 1 g, (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 :=
          map_sum (Polynomial.evalRingHom (0 : ℂ)) _ _
        rw [Polynomial.eval_add, LRef_eval_zero, hsum_ev]
        have h0 : ∑ j ∈ Finset.Icc 1 g,
            (Polynomial.C (t j : ℂ) * Polynomial.X ^ j * LRef q prof a (g - j)).eval 0 = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega : j ≠ 0)]
        rw [h0, add_zero]
      exact_mod_cast h1
    have ⟨hB_int, _⟩ := lemma_euler_integrality q (reciprocalL q g P) hL0 ((M.frobPoly A).aroots ℂ) hL_prod_roots
    let mfn : ℕ → ℕ := fun d => if d ∈ Finset.Icc 1 prof.D₀ then Nat.floor ((g : ℝ) * prof.b d) else 0
    have hL_cong_Z : ∀ k ≤ K, PowerSeries.coeff k ((reciprocalL q g P) : PowerSeries ℤ) =
        PowerSeries.coeff k (finiteEulerProd (R := ℤ) prof.D₀ (fun d => (mfn d : ℤ))) := by
      intro k hk
      have h1 : ((PowerSeries.coeff k ((reciprocalL q g P) : PowerSeries ℤ) : ℤ) : ℂ) =
          ((PowerSeries.coeff k (targetEulerPS q prof g) : ℤ) : ℂ) := by
        have hcm := Polynomial.coeff_map (f := Int.castRingHom ℂ) (p := reciprocalL q g P) k
        simp only [eq_intCast] at hcm
        rw [Polynomial.coeff_coe, ← hcm, hL_eq_recip]
        exact hmatch_L k hk
      have h2 : targetEulerPS q prof g = finiteEulerProd (R := ℤ) prof.D₀ (fun d => (mfn d : ℤ)) := by
        unfold targetEulerPS finiteEulerProd
        refine Finset.prod_congr rfl fun d hd => ?_
        simp only [mfn, hd, ↓reduceIte, zpow_neg, zpow_natCast]
        rw [← inv_pow, Units.val_pow_eq_pow_val]
      rw [← h2]; exact_mod_cast h1
    have hB_pref := lemma_euler_prefix_matching q (reciprocalL q g P) ((M.frobPoly A).aroots ℂ)
      hL_prod_roots prof.D₀ K mfn (fun d hd => by simp [mfn, show ¬ d ≤ prof.D₀ by omega]) hL_cong_Z
    have hB_exact : ∀ d ∈ Finset.Icc 1 K,
        virtualPlaceCountC q (M.frobPoly A) d =
          p1PlaceCountC q d + (Nat.floor ((g : ℝ) * prof.b d) : ℂ) := by
      intro d hd
      have h1 := hB_pref d hd
      unfold virtualPlaceCountC virtualPointCountC rootPowerSum
      rw [h1]
      by_cases hdD : d ≤ prof.D₀
      · have hdIcc : d ∈ Finset.Icc 1 prof.D₀ := Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, hdD⟩
        simp only [mfn, hdIcc, ↓reduceIte]
      · have hbd0 : prof.b d = 0 := prof.hb_supp d (Or.inr (by omega))
        simp only [mfn, Finset.mem_Icc, hdD, and_false, ↓reduceIte, hbd0, mul_zero, Nat.floor_zero]
    have hInPq : InClassPq M A := by
      intro d hd
      by_cases hdK : d ≤ K
      · have hBi := hB_int d hd
        have hex := hB_exact d (Finset.mem_Icc.mpr ⟨hd, hdK⟩)
        have hnonneg_re : 0 ≤ (virtualPlaceCountC q (M.frobPoly A) d).re := by
          rw [hex, Complex.add_re, Complex.natCast_re]
          have hp1 : 0 ≤ p1PlaceCount q d := p1PlaceCount_nonneg hq2 hd
          unfold p1PlaceCount at hp1
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.floor ((g : ℝ) * prof.b d))]
        unfold virtualPlaceCountC virtualPointCountC rootPowerSum at hnonneg_re ⊢
        rw [hBi] at hnonneg_re ⊢
        simp only [Complex.intCast_re] at hnonneg_re
        have hnonneg_int : (0 : ℤ) ≤ eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d := by
          exact_mod_cast hnonneg_re
        refine ⟨(eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d).toNat, ?_⟩
        have htoNat : ((eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d).toNat : ℤ) =
            eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d := Int.toNat_of_nonneg hnonneg_int
        rw [← htoNat]; exact (Int.cast_natCast _).symm
      · -- Tail positivity for d > K via mobius_tail_positivity!
        have hd_ge : δ * (g : ℝ) ≤ (d : ℝ) := by
          have hd_gt : K + 1 ≤ d := by omega
          have hd_r : ((K + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_gt
          have hfl := Nat.lt_floor_add_one (δ * (g : ℝ))
          unfold K KPrefix at hd_r; push_cast at hd_r; linarith
        have htail := mobius_tail_positivity hq2 hd (by rw [M.frobPoly_natDegree A, hA_dim]) (M.frobPoly_weil A)
        have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
        have hs_gt1 : 1 < Real.sqrt q := by
          rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
        have hsd_ge : (Real.sqrt q) ^ (δ * (g : ℝ)) ≤ (Real.sqrt q) ^ d := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hs_gt1.le hd_ge
        have hpos_rhs : 0 < (Real.sqrt q) ^ d * ((Real.sqrt q) ^ d - 9 * (g : ℝ) - 3) :=
          mul_pos (pow_pos hs_pos d) (by linarith [hG₄ g hg4, hsd_ge])
        have hB_pos : 0 < virtualPlaceCount q (M.frobPoly A) d := by
          have : 0 < (d : ℝ) * virtualPlaceCount q (M.frobPoly A) d := lt_trans hpos_rhs htail
          exact pos_of_mul_pos_right this (Nat.cast_nonneg d)
        -- By Lemma 1, virtualPlaceCountC = (Btilde d : ℂ), so Btilde d > 0, hence Btilde d ∈ ℕ!
        have hBi := hB_int d hd
        unfold virtualPlaceCount at hB_pos
        unfold virtualPlaceCountC virtualPointCountC rootPowerSum at hB_pos ⊢
        rw [hBi] at hB_pos ⊢
        simp only [Complex.intCast_re] at hB_pos
        have hpos_int : (0 : ℤ) < eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d := by exact_mod_cast hB_pos
        refine ⟨(eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d).toNat, ?_⟩
        have htoNat : ((eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d).toNat : ℤ) =
            eulerExpInt (virtualZetaPS q (reciprocalL q g P)) d := Int.toNat_of_nonneg hpos_int.le
        rw [← htoNat]; exact (Int.cast_natCast _).symm
    exact ⟨A, hA_dim, hInPq, ⟨P, hP_mon, hP_deg, hP_mapR, hA_frob⟩,
      fun d hd => hB_exact d (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,
        le_trans (Finset.mem_Icc.mp hd).2 (hG₃ g hg3).2⟩)⟩
  -- Choose A_τ for each τ ∈ T and prove injectivity of τ ↦ M.frobPoly (A_τ)!
  choose Afn hAfn using hrealize
  let S : Finset M.Carrier := T.attach.image fun x => Afn x.1 x.2
  -- Show distinct τ₁ ≠ τ₂ in T give distinct M.frobPoly (Afn τ₁) ≠ M.frobPoly (Afn τ₂)
  have hfrob_inj : ∀ x ∈ T.attach, ∀ y ∈ T.attach, M.frobPoly (Afn x.1 x.2) = M.frobPoly (Afn y.1 y.2) → x = y := by
    intro x _ y _ heq
    obtain ⟨_, _, ⟨P1, hP1_mon, hP1_deg, hP1_R, hP1_frob⟩, _⟩ := hAfn x.1 x.2
    obtain ⟨_, _, ⟨P2, hP2_mon, hP2_deg, hP2_R, hP2_frob⟩, _⟩ := hAfn y.1 y.2
    rw [hP1_frob, hP2_frob] at heq
    -- palindromicF q g P1 = palindromicF q g P2 implies P1 = P2
    have hP_eq : P1 = P2 := by
      have hC_eq : P1.map (Int.castRingHom ℂ) = P2.map (Int.castRingHom ℂ) := by
        apply Polynomial.funext; intro w
        -- Every w ∈ ℂ is of the form z + q/z for some z ≠ 0 (solve z^2 - w z + q = 0 in ℂ)!
        have hex_z : ∃ z : ℂ, z ≠ 0 ∧ z + (q : ℂ) / z = w := by
          obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 - Polynomial.C w * Polynomial.X + Polynomial.C (q : ℂ))
            (by
              rw [Polynomial.degree_eq_natDegree (by
                have hmon : (Polynomial.X ^ 2 - Polynomial.C w * Polynomial.X + Polynomial.C (q : ℂ)).Monic := by
                  have h1 : (Polynomial.X ^ 2 : Polynomial ℂ).Monic := Polynomial.monic_X_pow 2
                  have h2 : (-Polynomial.C w * Polynomial.X + Polynomial.C (q : ℂ)).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
                    rw [Polynomial.degree_X_pow]
                    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
                    · calc (-Polynomial.C w * Polynomial.X).degree ≤ (-Polynomial.C w).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
                        _ ≤ 0 + 1 := by rw [Polynomial.degree_neg, Polynomial.degree_X]; gcongr; exact Polynomial.degree_C_le
                        _ < 2 := by norm_num
                    · exact Polynomial.degree_C_le.trans_lt (by norm_num)
                  simpa [sub_eq_add_neg, add_assoc] using h1.add_of_left h2
                exact hmon.ne_zero)]
              have hdeg : (Polynomial.X ^ 2 - Polynomial.C w * Polynomial.X + Polynomial.C (q : ℂ)).natDegree = 2 := by
                have h2 : (-Polynomial.C w * Polynomial.X + Polynomial.C (q : ℂ)).degree < (Polynomial.X ^ 2 : Polynomial ℂ).degree := by
                  rw [Polynomial.degree_X_pow]
                  refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
                  · calc (-Polynomial.C w * Polynomial.X).degree ≤ (-Polynomial.C w).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
                      _ ≤ 0 + 1 := by rw [Polynomial.degree_neg, Polynomial.degree_X]; gcongr; exact Polynomial.degree_C_le
                      _ < 2 := by norm_num
                  · exact Polynomial.degree_C_le.trans_lt (by norm_num)
                have := Polynomial.natDegree_add_eq_left_of_degree_lt h2
                simpa [sub_eq_add_neg, add_assoc, Polynomial.natDegree_X_pow] using this
              rw [hdeg]; norm_num)
          simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] at hz
          have hz0 : z ≠ 0 := fun h0 => by
            subst h0; simp at hz
            exact (by omega : q ≠ 0) hz
          refine ⟨z, hz0, ?_⟩
          field_simp [hz0]; linear_combination hz
        obtain ⟨z, hz0, rfl⟩ := hex_z
        have hev := congrArg (fun F => (F.map (Int.castRingHom ℂ)).eval z) heq
        rw [palindromicF_map, palindromicF_map,
          palindromicF_eval q g _ (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP1_deg]) hz0,
          palindromicF_eval q g _ (by rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hP2_deg]) hz0] at hev
        exact mul_left_cancel₀ (pow_ne_zero g hz0) hev
      ext k
      have hck := congrArg (fun Q => Q.coeff k) hC_eq
      rw [Polynomial.coeff_map, Polynomial.coeff_map] at hck
      have hck' : ((P1.coeff k : ℤ) : ℂ) = ((P2.coeff k : ℤ) : ℂ) := by simpa using hck
      exact_mod_cast hck'
    -- prefixPoly t1 = prefixPoly t2 implies t1 = t2 on 1..g (by degree independence of PRef (g - j))
    have hPR_eq : prefixPoly q prof a g (fun j => if hj : 1 ≤ j ∧ j ≤ g then x.1 ⟨j - 1, by omega⟩ else 0) =
        prefixPoly q prof a g (fun j => if hj : 1 ≤ j ∧ j ≤ g then y.1 ⟨j - 1, by omega⟩ else 0) := by
      rw [← hP1_R, ← hP2_R, hP_eq]
    apply Subtype.ext; ext ⟨i, hi⟩
    suffices htj : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjg : j ≤ g) →
        x.1 ⟨j - 1, by omega⟩ = y.1 ⟨j - 1, by omega⟩ by
      simpa using htj (i + 1) (by omega) (by omega)
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj1 hjg
      have hcj := congrArg (fun Q => Q.coeff (g - j)) hPR_eq
      unfold prefixPoly at hcj
      simp only [Polynomial.coeff_add] at hcj
      have hsum_x : (∑ m ∈ Finset.Icc 1 g, Polynomial.C (if hm : 1 ≤ m ∧ m ≤ g then x.1 ⟨m - 1, by omega⟩ else 0) *
            PRef q prof a (g - m)).coeff (g - j) =
          ∑ m ∈ Finset.Icc 1 g, (Polynomial.C (if hm : 1 ≤ m ∧ m ≤ g then x.1 ⟨m - 1, by omega⟩ else 0) *
            PRef q prof a (g - m)).coeff (g - j) := map_sum (Polynomial.lcoeff ℝ (g - j)) _ _
      have hsum_y : (∑ m ∈ Finset.Icc 1 g, Polynomial.C (if hm : 1 ≤ m ∧ m ≤ g then y.1 ⟨m - 1, by omega⟩ else 0) *
            PRef q prof a (g - m)).coeff (g - j) =
          ∑ m ∈ Finset.Icc 1 g, (Polynomial.C (if hm : 1 ≤ m ∧ m ≤ g then y.1 ⟨m - 1, by omega⟩ else 0) *
            PRef q prof a (g - m)).coeff (g - j) := map_sum (Polynomial.lcoeff ℝ (g - j)) _ _
      rw [hsum_x, hsum_y] at hcj
      have hsub0 : ∑ m ∈ Finset.Icc 1 g,
          ((Polynomial.C (if hm : 1 ≤ m ∧ m ≤ g then x.1 ⟨m - 1, by omega⟩ else 0) * PRef q prof a (g - m)).coeff (g - j) -
           (Polynomial.C (if hm : 1 ≤ m ∧ m ≤ g then y.1 ⟨m - 1, by omega⟩ else 0) * PRef q prof a (g - m)).coeff (g - j)) = 0 := by
        rw [Finset.sum_sub_distrib]; linarith
      rw [Finset.sum_eq_single j] at hsub0
      · simp only [Polynomial.coeff_C_mul, hj1, hjg, and_self, ↓reduceDIte] at hsub0
        have hlc : (PRef q prof a (g - j)).coeff (g - j) = 1 := by
          simpa [PRef_natDegree q prof a (g - j)] using (PRef_monic q prof a (g - j)).coeff_natDegree
        rw [hlc, mul_one, mul_one] at hsub0; linarith
      · intro m hm hne
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hmg : m ≤ g := (Finset.mem_Icc.mp hm).2
        simp only [Polynomial.coeff_C_mul, hm1, hmg, and_self, ↓reduceDIte]
        by_cases hmj : m < j
        · rw [ih m hmj hm1 hmg, sub_self]
        · have hdeg : (PRef q prof a (g - m)).natDegree < g - j := by rw [PRef_natDegree]; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero, mul_zero, sub_self]
      · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hj1, hjg⟩) hnot
  -- Card of S equals card of T ≥ ∏_{j=K+1}^g ⌊e^{λ j / 2}⌋ ≥ exp(c g²)
  have hS_card_eq : S.card = T.card := by
    rw [Finset.card_image_of_injOn (fun x hx y hy h => hfrob_inj x hx y hy (congrArg M.frobPoly h)),
      Finset.card_attach]
  have hS_card_ge : Real.exp (c * (g : ℝ) ^ 2) ≤ (S.card : ℝ) := by
    rw [hS_card_eq]
    have hT_r : (∏ j ∈ Finset.Icc (K + 1) g, (Nat.floor (Real.exp (lam * (j : ℝ) / 2)) : ℝ)) ≤ (T.card : ℝ) := by
      exact_mod_cast hT_card
    refine le_trans ?_ hT_r
    have hterm : ∀ j ∈ Finset.Icc (K + 1) g,
        Real.exp (lam * (j : ℝ) / 4) ≤ (Nat.floor (Real.exp (lam * (j : ℝ) / 2)) : ℝ) := by
      intro j hj
      have hjK : K + 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have he_ge2 : (2 : ℝ) ≤ Real.exp (lam * (j : ℝ) / 4) := by
        refine le_trans (hG₃ g hg3).1 (Real.exp_le_exp.mpr ?_)
        have : (K : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : K ≤ j)
        nlinarith
      have hsq : Real.exp (lam * (j : ℝ) / 2) = Real.exp (lam * (j : ℝ) / 4) * Real.exp (lam * (j : ℝ) / 4) := by
        rw [← Real.exp_add]; congr 1; ring
      have hfl := Nat.lt_floor_add_one (Real.exp (lam * (j : ℝ) / 2))
      nlinarith
    have hprod_ge : Real.exp (∑ j ∈ Finset.Icc (K + 1) g, lam * (j : ℝ) / 4) ≤
        ∏ j ∈ Finset.Icc (K + 1) g, (Nat.floor (Real.exp (lam * (j : ℝ) / 2)) : ℝ) := by
      rw [Real.exp_sum]
      suffices hs : ∀ s : Finset ℕ, (∀ j ∈ s, Real.exp (lam * (j : ℝ) / 4) ≤ (Nat.floor (Real.exp (lam * (j : ℝ) / 2)) : ℝ)) →
          ∏ j ∈ s, Real.exp (lam * (j : ℝ) / 4) ≤ ∏ j ∈ s, (Nat.floor (Real.exp (lam * (j : ℝ) / 2)) : ℝ) from
        hs _ hterm
      intro s; induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro h
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (h a (Finset.mem_insert_self a s))
          (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
          (Finset.prod_nonneg fun j _ => (Real.exp_pos _).le)
          (Nat.cast_nonneg _)
    refine le_trans ?_ hprod_ge
    refine Real.exp_le_exp.mpr ?_
    -- ∑_{j=K+1}^g j = (g(g+1) - K(K+1))/2 ≥ (g² - K²)/2 ≥ (63/128) g²
    have hsum_j : ((g : ℝ) ^ 2 - (K : ℝ) ^ 2) / 2 ≤ ∑ j ∈ Finset.Icc (K + 1) g, (j : ℝ) := by
      have hsum_nat : 2 * ∑ j ∈ Finset.Icc (K + 1) g, j = g * (g + 1) - K * (K + 1) := by
        have h1 : ∑ j ∈ Finset.range (g + 1), j = ∑ j ∈ Finset.range (K + 1), j + ∑ j ∈ Finset.Icc (K + 1) g, j := by
          have hs : Finset.range (g + 1) = Finset.range (K + 1) ∪ Finset.Icc (K + 1) g := by
            ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
          have hd : Disjoint (Finset.range (K + 1)) (Finset.Icc (K + 1) g) := by
            rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2; omega
          rw [hs, Finset.sum_union hd]
        have hg_s := Finset.sum_range_id_mul_two (g + 1)
        have hK_s := Finset.sum_range_id_mul_two (K + 1)
        simp only [Nat.add_sub_cancel] at hg_s hK_s
        have h2g : 2 * ∑ j ∈ Finset.range (g + 1), j = g * (g + 1) := by
          rw [mul_comm, hg_s, mul_comm]
        have h2K : 2 * ∑ j ∈ Finset.range (K + 1), j = K * (K + 1) := by
          rw [mul_comm, hK_s, mul_comm]
        have h2sum : 2 * ∑ j ∈ Finset.range (g + 1), j =
            2 * ∑ j ∈ Finset.range (K + 1), j + 2 * ∑ j ∈ Finset.Icc (K + 1) g, j := by
          rw [h1, mul_add]
        omega
      have hsum_r : 2 * ∑ j ∈ Finset.Icc (K + 1) g, (j : ℝ) =
          (g : ℝ) * ((g : ℝ) + 1) - (K : ℝ) * ((K : ℝ) + 1) := by
        have hle : K * (K + 1) ≤ g * (g + 1) := Nat.mul_le_mul (by omega) (by omega)
        have hcast : ((2 * ∑ j ∈ Finset.Icc (K + 1) g, j : ℕ) : ℝ) =
            ((g * (g + 1) - K * (K + 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
        rw [Nat.cast_sub hle] at hcast; push_cast at hcast; linarith
      have hK_le : (K : ℝ) ≤ (g : ℝ) := by exact_mod_cast (by omega : K ≤ g)
      linarith
    have hK8 := KPrefix_le_eighth hq2 prof g
    have hsq_bound : 63 / 64 * (g : ℝ) ^ 2 ≤ (g : ℝ) ^ 2 - (K : ℝ) ^ 2 := by
      have : (K : ℝ) ^ 2 ≤ ((g : ℝ) / 8) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
      nlinarith
    have hsum_eq : ∑ j ∈ Finset.Icc (K + 1) g, lam * (j : ℝ) / 4 =
        (lam / 4) * ∑ j ∈ Finset.Icc (K + 1) g, (j : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_eq]
    nlinarith [hc_le_lam, hlam_pos]
  refine ⟨S, hS_card_ge, ?_, ?_⟩
  · intro A hA
    obtain ⟨⟨τ, hτ⟩, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨hdim, hin, _, hpref⟩ := hAfn τ hτ
    exact ⟨hdim, hin, hpref⟩
  · intro A hA B hB hne hfrob
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
    exact hne (congrArg (fun z : {x // x ∈ T} => Afn z.1 z.2) (hfrob_inj x hx y hy hfrob))

/-! ### Fejér Kernel Inequality, Theorem 2 (`thm:simplex`), and Corollary 1 (`cor:dv-sharp`) -/

/-- **Fejér kernel inequality** (Eq. (28) of the paper):
For any `A : M.Carrier` with `g = M.dim A` and any integer `M_f ≥ 1`,
`∑_{m=1}^{M_f} (1 - m / (M_f + 1)) s^{-m} (N_m(A) / g) ≤ 1 + (1 / g) ∑_{m=1}^{M_f} (1 - m / (M_f + 1)) s^{-m} (q^m + 1)`. -/
lemma fejer_inequality {q : ℕ} (hq : 2 ≤ q) (M : PPAVModel q) (A : M.Carrier) (Mf : ℕ) :
    let g := M.dim A
    let s := Real.sqrt q
    ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * s ^ (-(m : ℤ)) *
        ((virtualPointCountC q (M.frobPoly A) m).re / (g : ℝ)) ≤
      1 + (1 / (g : ℝ)) * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
        s ^ (-(m : ℤ)) * ((q : ℝ) ^ m + 1) := by
  intro g s
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast M.dim_pos A
  have hM1_pos : (0 : ℝ) < ((Mf + 1 : ℕ) : ℝ) := by positivity
  -- For any unit complex number u (‖u‖ = 1):
  -- 0 ≤ ‖∑_{k=0}^{Mf} u^k‖² = (Mf + 1) + 2 ∑_{m=1}^{Mf} (Mf + 1 - m) Re(u^m)
  have hfejer_unit : ∀ u : ℂ, ‖u‖ = 1 →
      0 ≤ (1 : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (u ^ m).re := by
    intro u hu
    have hconj : starRingEnd ℂ u * u = 1 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, hu, one_pow, Complex.ofReal_one]
    have hsq_nonneg : (0 : ℝ) ≤ ‖∑ k ∈ Finset.range (Mf + 1), u ^ k‖ ^ 2 := sq_nonneg _
    have hsq_eq : (‖∑ k ∈ Finset.range (Mf + 1), u ^ k‖ ^ 2 : ℝ) =
        ((Mf + 1 : ℕ) : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 Mf, (((Mf + 1 : ℕ) : ℝ) - (m : ℝ)) * (u ^ m).re := by
      have hC : ((‖∑ k ∈ Finset.range (Mf + 1), u ^ k‖ ^ 2 : ℝ) : ℂ) =
          (∑ j ∈ Finset.range (Mf + 1), u ^ j) * starRingEnd ℂ (∑ k ∈ Finset.range (Mf + 1), u ^ k) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hre := congrArg Complex.re hC
      rw [Complex.ofReal_re] at hre
      rw [hre, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      -- Split (j, k) ∈ range (Mf+1) × range (Mf+1) into j = k, j > k, j < k
      have hdiag : ∀ j : ℕ, (u ^ j * starRingEnd ℂ (u ^ j)).re = 1 := fun j => by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_pow, hu, one_pow, one_pow, Complex.ofReal_one, Complex.one_re]
      have hgt : ∀ j k : ℕ, k < j → (u ^ j * starRingEnd ℂ (u ^ k)).re = (u ^ (j - k)).re := fun j k hkj => by
        have h1 : u ^ j * starRingEnd ℂ (u ^ k) = u ^ (j - k) * (u * starRingEnd ℂ u) ^ k := by
          rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkj.le, map_pow]
        rw [h1, mul_comm u (starRingEnd ℂ u), hconj, one_pow, mul_one]
      have hlt : ∀ j k : ℕ, j < k → (u ^ j * starRingEnd ℂ (u ^ k)).re = (u ^ (k - j)).re := fun j k hjk => by
        have h1 : (u ^ j * starRingEnd ℂ (u ^ k)).re = (starRingEnd ℂ (u ^ j * starRingEnd ℂ (u ^ k))).re :=
          (Complex.conj_re _).symm
        rw [h1, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
        exact hgt k j hjk
      -- Count pairs with |j - k| = m (there are Mf + 1 - m pairs for j - k = m, and same for k - j = m)
      -- Use induction on Mf!
      clear hC hre hM1_pos hsq_nonneg
      induction Mf with
      | zero => simp [hdiag 0]
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have hinner : ∀ j ∈ Finset.range (n + 1),
            ∑ k ∈ Finset.range (n + 2), (u ^ j * starRingEnd ℂ (u ^ k)).re =
            (∑ k ∈ Finset.range (n + 1), (u ^ j * starRingEnd ℂ (u ^ k)).re) +
              (u ^ (n + 1 - j)).re := fun j hj => by
          rw [Finset.sum_range_succ, hlt j (n + 1) (Finset.mem_range.mp hj)]
        have hlast : ∑ k ∈ Finset.range (n + 2), (u ^ (n + 1) * starRingEnd ℂ (u ^ k)).re =
            (∑ k ∈ Finset.range (n + 1), (u ^ (n + 1) * starRingEnd ℂ (u ^ k)).re) + 1 := by
          rw [Finset.sum_range_succ, hdiag (n + 1)]
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ih, hlast]
        have hrow : ∑ k ∈ Finset.range (n + 1), (u ^ (n + 1) * starRingEnd ℂ (u ^ k)).re =
            ∑ m ∈ Finset.Icc 1 (n + 1), (u ^ m).re := by
          refine Finset.sum_bij (fun k _ => n + 1 - k)
            (fun k hk => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hk; omega, by omega⟩)
            (fun k1 hk1 k2 hk2 h => by have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega)
            (fun m hm => ⟨n + 1 - m, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
              by have := Finset.mem_Icc.mp hm; omega⟩)
            (fun k hk => hgt (n + 1) k (Finset.mem_range.mp hk))
        have hcol : ∑ j ∈ Finset.range (n + 1), (u ^ (n + 1 - j)).re =
            ∑ m ∈ Finset.Icc 1 (n + 1), (u ^ m).re := by
          refine Finset.sum_bij (fun j _ => n + 1 - j)
            (fun j hj => Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
            (fun j1 hj1 j2 hj2 h => by have := Finset.mem_range.mp hj1; have := Finset.mem_range.mp hj2; omega)
            (fun m hm => ⟨n + 1 - m, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
              by have := Finset.mem_Icc.mp hm; omega⟩)
            (fun j _ => rfl)
        rw [hrow, hcol]
        have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
        simp only [Nat.cast_add, Nat.cast_one]
        have hsum_add2 : ∑ m ∈ Finset.Icc 1 n, 2 * (((n : ℝ) + 1 + 1 - (m : ℝ)) * (u ^ m).re) =
            (∑ m ∈ Finset.Icc 1 n, 2 * (((n : ℝ) + 1 - (m : ℝ)) * (u ^ m).re)) +
            2 * ∑ m ∈ Finset.Icc 1 n, (u ^ m).re := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => by ring
        rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hsum_add2]
        push_cast; ring
    have hdiv : 0 ≤ (‖∑ k ∈ Finset.range (Mf + 1), u ^ k‖ ^ 2 : ℝ) / ((Mf + 1 : ℕ) : ℝ) :=
      div_nonneg hsq_nonneg hM1_pos.le
    rw [hsq_eq, add_div, div_self hM1_pos.ne', mul_div_assoc, Finset.sum_div] at hdiv
    refine hdiv.trans_eq ?_
    congr 2; refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_div_right_comm, sub_div, div_self hM1_pos.ne']
  -- Sum hfejer_unit over all 2g roots α ∈ (M.frobPoly A).aroots ℂ with u = α / s
  have hcard_roots : ((M.frobPoly A).aroots ℂ).card = 2 * g := by
    have hspl : ((M.frobPoly A).map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
    rw [Polynomial.aroots_def, ← Polynomial.Splits.natDegree_eq_card_roots hspl,
      Polynomial.natDegree_map_eq_of_injective (show Function.Injective (algebraMap ℤ ℂ) from Int.cast_injective),
      M.frobPoly_natDegree A]
  have hsum_nonneg : 0 ≤ (((M.frobPoly A).aroots ℂ).map fun α =>
      (1 : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * ((α / (s : ℂ)) ^ m).re).sum := by
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    refine hfejer_unit (α / (s : ℂ)) ?_
    rw [norm_div, M.frobPoly_weil A α hα, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, div_self hs_pos.ne']
  -- Swap sum over roots and sum over m ∈ Icc 1 Mf
  have hswap : (((M.frobPoly A).aroots ℂ).map fun α =>
      (1 : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * ((α / (s : ℂ)) ^ m).re).sum =
      2 * (g : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
        s ^ (-(m : ℤ)) * (rootPowerSum (M.frobPoly A) m).re := by
    have hgen : ∀ S : Multiset ℂ,
        (S.map fun α => (1 : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 Mf,
          (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * ((α / (s : ℂ)) ^ m).re).sum =
        (S.card : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
          s ^ (-(m : ℤ)) * ((S.map (· ^ m)).sum).re := by
      intro S; induction S using Multiset.induction_on with
      | empty => simp
      | cons α S ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih]
        have hterm_re : ∀ m ∈ Finset.Icc 1 Mf, ((α / (s : ℂ)) ^ m).re = s ^ (-(m : ℤ)) * (α ^ m).re := fun m _ => by
          rw [div_pow, ← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
            Complex.re_ofReal_mul, zpow_neg, zpow_natCast]
        have hsum_re : ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * ((α / (s : ℂ)) ^ m).re =
            ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (s ^ (-(m : ℤ)) * (α ^ m).re) :=
          Finset.sum_congr rfl fun m hm => by rw [hterm_re m hm]
        rw [hsum_re]
        have hsum_add : ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * s ^ (-(m : ℤ)) *
              (((α ::ₘ S).map (· ^ m)).sum).re =
            (∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (s ^ (-(m : ℤ)) * (α ^ m).re)) +
            ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * s ^ (-(m : ℤ)) * ((S.map (· ^ m)).sum).re := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ => by
            simp only [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]; ring
        rw [hsum_add]
        have hcard_cast : ((S.card + 1 : ℕ) : ℝ) = (S.card : ℝ) + 1 := by push_cast; rfl
        rw [hcard_cast]; ring
    have h1 := hgen ((M.frobPoly A).aroots ℂ)
    rw [hcard_roots, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1
  rw [hswap] at hsum_nonneg
  -- Substitute rootPowerSum.re = q^m + 1 - N_m(A).re and divide by 2g!
  have hroot_sub : ∀ m : ℕ, (rootPowerSum (M.frobPoly A) m).re =
      ((q : ℝ) ^ m + 1) - (virtualPointCountC q (M.frobPoly A) m).re := fun m => by
    unfold virtualPointCountC
    rw [Complex.sub_re, Complex.add_re, Complex.one_re, ← Complex.ofReal_natCast,
      ← Complex.ofReal_pow, Complex.ofReal_re]
    ring
  simp_rw [hroot_sub] at hsum_nonneg
  have hsplit_sum : ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * s ^ (-(m : ℤ)) *
        (((q : ℝ) ^ m + 1) - (virtualPointCountC q (M.frobPoly A) m).re) =
      (∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * s ^ (-(m : ℤ)) * ((q : ℝ) ^ m + 1)) -
      ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * s ^ (-(m : ℤ)) * (virtualPointCountC q (M.frobPoly A) m).re := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsplit_sum] at hsum_nonneg
  have hdiv : (∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * s ^ (-(m : ℤ)) *
      (virtualPointCountC q (M.frobPoly A) m).re) / (g : ℝ) ≤
      1 + (1 / (g : ℝ)) * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
        s ^ (-(m : ℤ)) * ((q : ℝ) ^ m + 1) := by
    rw [div_le_iff₀ hg_pos]
    have hrhs : (1 + (1 / (g : ℝ)) * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
          s ^ (-(m : ℤ)) * ((q : ℝ) ^ m + 1)) * (g : ℝ) =
        (g : ℝ) + ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
          s ^ (-(m : ℤ)) * ((q : ℝ) ^ m + 1) := by
      field_simp [hg_pos.ne']
    linarith
  refine le_trans (le_of_eq ?_) hdiv
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => by ring

/-- Relation `N_m(A) = ∑_{d | m} d B_d(A)` (Möbius inversion back from `virtualPlaceCountC`). -/
lemma virtualPointCountC_eq_sum_divisors (q : ℕ) (f : Polynomial ℤ) {m : ℕ} (hm : 1 ≤ m) :
    virtualPointCountC q f m =
      ∑ d ∈ Nat.divisors m, (d : ℂ) * virtualPlaceCountC q f d := by
  have hsum : ∑ d ∈ Nat.divisors m, (d : ℂ) * virtualPlaceCountC q f d =
      ∑ d ∈ Nat.divisors m, ∑ j ∈ Nat.divisors d,
        ((ArithmeticFunction.moebius (d / j) : ℤ) : ℂ) * virtualPointCountC q f j := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold virtualPlaceCountC
    rw [← mul_assoc, mul_one_div_cancel hdne, one_mul]
  rw [hsum]
  -- Swap sum using Möbius inversion: ∑_{d | m} ∑_{j | d} μ(d/j) N_j = ∑_{j | m} (∑_{k | (m/j)} μ(k)) N_j = N_m
  have hswap : ∑ d ∈ Nat.divisors m, ∑ j ∈ Nat.divisors d,
        ((ArithmeticFunction.moebius (d / j) : ℤ) : ℂ) * virtualPointCountC q f j =
      ∑ j ∈ Nat.divisors m, (∑ k ∈ Nat.divisors (m / j), ((ArithmeticFunction.moebius k : ℤ) : ℂ)) *
        virtualPointCountC q f j := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩)
      (fun x hx => ?_)
      (fun x1 hx1 x2 hx2 h => ?_)
      (fun y hy => ⟨⟨y.1 * y.2, y.1⟩, ?_, ?_⟩)
      (fun _ _ => rfl)
    · simp only [Finset.mem_sigma, Nat.mem_divisors] at hx ⊢
      have hd_pos : 0 < x.1 := Nat.pos_of_dvd_of_pos hx.1.1 (by omega)
      have hj_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hx.2.1 hd_pos
      have hjm : x.2 ∣ m := dvd_trans hx.2.1 hx.1.1
      refine ⟨⟨hjm, by omega⟩, ⟨?_, (Nat.div_pos (Nat.le_of_dvd (by omega) hjm) hj_pos).ne'⟩⟩
      obtain ⟨a, ha⟩ := hx.1.1
      obtain ⟨b, hb⟩ := hx.2.1
      refine ⟨a, ?_⟩
      have h1 : x.2 * (m / x.2) = m := Nat.mul_div_cancel' hjm
      have h2 : x.1 / x.2 = b := by rw [hb, Nat.mul_div_cancel_left b hj_pos]
      rw [h2]; nlinarith
    · simp only [Finset.mem_sigma, Nat.mem_divisors] at hx1 hx2
      have h2 : x1.2 = x2.2 := congrArg Sigma.fst h
      have h1 : x1.1 / x1.2 = x2.1 / x2.2 := by
        have := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h; simpa using this
      have hx1_eq : x1.2 * (x1.1 / x1.2) = x1.1 := Nat.mul_div_cancel' hx1.2.1
      have hx2_eq : x2.2 * (x2.1 / x2.2) = x2.1 := Nat.mul_div_cancel' hx2.2.1
      cases x1; cases x2; dsimp at h1 h2 hx1_eq hx2_eq
      subst h2; congr; rw [← hx1_eq, ← hx2_eq, h1]
    · simp only [Finset.mem_sigma, Nat.mem_divisors] at hy ⊢
      have hj_pos : 0 < y.1 := Nat.pos_of_dvd_of_pos hy.1.1 (by omega)
      have hk_pos : 0 < y.2 := Nat.pos_of_dvd_of_pos hy.2.1 (Nat.div_pos (Nat.le_of_dvd (by omega) hy.1.1) hj_pos)
      refine ⟨⟨?_, by omega⟩, ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos hj_pos hk_pos).ne'⟩⟩
      obtain ⟨a, ha⟩ := hy.2.1
      refine ⟨a, ?_⟩
      have h1 : y.1 * (m / y.1) = m := Nat.mul_div_cancel' hy.1.1
      nlinarith
    · simp only [Finset.mem_sigma, Nat.mem_divisors] at hy
      have hj_pos : 0 < y.1 := Nat.pos_of_dvd_of_pos hy.1.1 (by omega)
      exact Sigma.ext rfl (by simp [Nat.mul_div_cancel_left y.2 hj_pos])
  rw [hswap, Finset.sum_eq_single m]
  · rw [Nat.div_self (by omega : 0 < m)]; simp
  · intro j hj hne
    have hjm : j ∣ m := (Nat.mem_divisors.mp hj).1
    have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hjm (by omega)
    have hj_lt : j < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hjm) hne
    have hgt1 : 1 < m / j := by
      have h1 : j * (m / j) = m := Nat.mul_div_cancel' hjm
      by_contra hle; push Not at hle
      have : m / j ≤ 1 := hle
      have : j * (m / j) ≤ j * 1 := Nat.mul_le_mul_left j this
      omega
    have hzero : ∑ k ∈ Nat.divisors (m / j), ((ArithmeticFunction.moebius k : ℤ) : ℂ) = 0 := by
      have hZ := sum_moebius_divisors_eq_zero hgt1
      have hcast : ((∑ k ∈ Nat.divisors (m / j), (ArithmeticFunction.moebius k : ℤ) : ℤ) : ℂ) = 0 := by
        rw [hZ]; simp
      simpa using hcast
    rw [hzero, zero_mul]
  · intro hnot; exact absurd (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩) hnot

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (`thm:simplex`, Characterization of the PPAV Tsfasman–Vlăduţ Simplex):**
A sequence `b : ℕ → ℝ` lies in `Δ_q` (`InTvSimplex q b`) if and only if there exists a sequence
`(A_n)` in `𝒫_q` with `dim A_n → ∞` and `B_d(A_n) / dim A_n → b_d` for every `d ≥ 1`. -/
theorem theorem_simplex {q p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : q = p ^ r)
    (hGao : GaoPrescribedPrefixIrred) (M : PPAVModel q) (b : ℕ → ℝ) :
    InTvSimplex q b ↔
      ∃ A : ℕ → M.Carrier,
        (∀ n, InClassPq M (A n)) ∧
        Filter.Tendsto (fun n => M.dim (A n)) Filter.atTop Filter.atTop ∧
        ∀ d ≥ 1, Filter.Tendsto
          (fun n => (virtualPlaceCountC q (M.frobPoly (A n)) d).re / (M.dim (A n) : ℝ))
          Filter.atTop (𝓝 (b d)) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
  have hs_gt1 : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
  constructor
  · -- Sufficiency (→): Diagonalization from Theorem 1
    rintro ⟨hb_nonneg, hb_summable, hb_tsum⟩
    -- For each n ≥ 1, build truncated interior profile b^{(n)}_d = (1 - 1/(n+1)) b_d (1 ≤ d ≤ n)
    have hprof : ∀ n : ℕ, ∃ prof : StrictInteriorProfile q,
        prof.D₀ = n + 1 ∧
        (∀ d ∈ Finset.Icc 1 (n + 1), prof.b d = (1 - 1 / ((n + 1 : ℕ) : ℝ)) * b d) ∧
        (∀ d, n + 1 < d → prof.b d = 0) := by
      intro n
      let bn : ℕ → ℝ := fun d => if d ∈ Finset.Icc 1 (n + 1) then (1 - 1 / ((n + 1 : ℕ) : ℝ)) * b d else 0
      have hfac_nonneg : 0 ≤ 1 - 1 / ((n + 1 : ℕ) : ℝ) := by
        have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
        linarith
      have hfac_lt1 : 1 - 1 / ((n + 1 : ℕ) : ℝ) < 1 := by
        linarith [show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
      have hstrict : ∑ d ∈ Finset.Icc 1 (n + 1), (d : ℝ) * bn d / ((Real.sqrt q) ^ d - 1) < 1 := by
        have hrew : ∑ d ∈ Finset.Icc 1 (n + 1), (d : ℝ) * bn d / ((Real.sqrt q) ^ d - 1) =
            (1 - 1 / ((n + 1 : ℕ) : ℝ)) * ∑ d ∈ Finset.Icc 1 (n + 1), (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => by simp only [bn, hd, ↓reduceIte]; ring
        rw [hrew]
        have hle1 : ∑ d ∈ Finset.Icc 1 (n + 1), (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) ≤ 1 := by
          have hterm_nn : ∀ d : ℕ, 0 ≤ if d = 0 then (0 : ℝ) else (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) := by
            intro d; split_ifs with hd0
            · exact le_rfl
            · have hd1 : 1 ≤ d := by omega
              have hsd : 1 < (Real.sqrt q) ^ d := one_lt_pow₀ hs_gt1 (by omega)
              exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hb_nonneg d hd1)) (by linarith)
          have hfin : ∑ d ∈ Finset.Icc 1 (n + 1), (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) =
              ∑ d ∈ Finset.Icc 1 (n + 1), (if d = 0 then (0 : ℝ) else (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1)) :=
            Finset.sum_congr rfl fun d hd => by
              have : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
              rw [if_neg this]
          rw [hfin]
          exact le_trans (hb_summable.sum_le_tsum (Finset.Icc 1 (n + 1)) fun d _ => hterm_nn d) hb_tsum
        have hnonneg : 0 ≤ ∑ d ∈ Finset.Icc 1 (n + 1), (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) :=
          Finset.sum_nonneg fun d hd => by
            have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
            have hsd : 1 < (Real.sqrt q) ^ d := one_lt_pow₀ hs_gt1 (by omega)
            exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hb_nonneg d hd1)) (by linarith)
        nlinarith
      refine ⟨{ D₀ := n + 1
                hD₀ := by omega
                b := bn
                hb_nonneg := fun d => by
                  simp only [bn]; split_ifs with hd
                  · exact mul_nonneg hfac_nonneg (hb_nonneg d (Finset.mem_Icc.mp hd).1)
                  · exact le_rfl
                hb_supp := fun d hd => by
                  simp only [bn, Finset.mem_Icc]
                  rcases hd with rfl | hgt
                  · rw [if_neg (by omega)]
                  · rw [if_neg (by omega)]
                hslack := by linarith }, rfl, fun d hd => by simp only [bn, hd, ↓reduceIte], fun d hd => by
                  simp only [bn, Finset.mem_Icc]; rw [ite_eq_right_iff]; intro h; omega⟩
    choose profFn hprof_D hprof_eq hprof_zero using hprof
    -- Apply Theorem 1 to each profFn n
    have hT1 : ∀ n : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀,
        ∃ A : M.Carrier, M.dim A = g ∧ InClassPq M A ∧
          ∀ d ∈ Finset.Icc 1 (Nat.floor (c * (g : ℝ))),
            virtualPlaceCountC q (M.frobPoly A) d =
              p1PlaceCountC q d + (Nat.floor ((g : ℝ) * (profFn n).b d) : ℂ) := by
      intro n
      obtain ⟨c, hc, G₀, hG⟩ := theorem_main_prefix hp hr hq (profFn n) hGao M
      refine ⟨c, hc, G₀, fun g hg => ?_⟩
      obtain ⟨S, hScard, hSprop, _⟩ := hG g hg
      have hSne : S.Nonempty := Finset.card_pos.mp (by
        have hpos : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hScard
        exact_mod_cast hpos)
      obtain ⟨A, hA⟩ := hSne
      exact ⟨A, hSprop A hA⟩
    choose cFn hcFn GFn hGFn using hT1
    -- Define strictly increasing dimensions g_n recursively
    let Bmax : ℕ → ℕ := fun n =>
      (Finset.Icc 1 (n + 1)).sup (fun d => Nat.ceil (p1PlaceCount q d) + 1)
    let gSeq : ℕ → ℕ := Nat.rec
      (max (GFn 0) (max 1 (max (Nat.ceil (1 / cFn 0)) (Bmax 0))))
      (fun n prev => max (GFn (n + 1)) (max (prev + 1) (max (Nat.ceil (((n + 2 : ℕ) : ℝ) / cFn (n + 1)))
        ((n + 1) * Bmax (n + 1)))))
    have hg_ge_G : ∀ n, GFn n ≤ gSeq n := fun n => by
      cases n with
      | zero => exact le_max_left _ _
      | succ k => exact le_max_left _ _
    have hg_strict : StrictMono gSeq := strictMono_nat_of_lt_succ fun n => by
      have : gSeq n + 1 ≤ gSeq (n + 1) := le_trans (le_max_left _ _) (le_max_right _ _)
      omega
    have hg_c : ∀ n, n + 1 ≤ Nat.floor (cFn n * (Nat.cast (gSeq n) : ℝ)) := fun n => by
      have hceil : Nat.ceil (((n + 1 : ℕ) : ℝ) / cFn n) ≤ gSeq n := by
        cases n with
        | zero => exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
        | succ k => exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have h1 : ((n + 1 : ℕ) : ℝ) / cFn n ≤ (Nat.cast (gSeq n) : ℝ) :=
        le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil)
      have h2 : ((n + 1 : ℕ) : ℝ) ≤ cFn n * (Nat.cast (gSeq n) : ℝ) := by
        rwa [div_le_iff₀ (hcFn n), mul_comm] at h1
      exact Nat.le_floor h2
    have hg_Bmax : ∀ n, n * Bmax n ≤ gSeq n := fun n => by
      cases n with
      | zero => simp
      | succ k => exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    choose Aseq hA_dim hA_in hA_pref using fun n => hGFn n (gSeq n) (hg_ge_G n)
    refine ⟨Aseq, hA_in, ?_, ?_⟩
    · simp_rw [hA_dim]
      exact hg_strict.tendsto_atTop
    · intro d hd
      -- For n ≥ d, |B_d(A_n) / g_n - (1 - 1/(n+1)) b_d| ≤ 1/n → 0!
      have hfac_lim : Filter.Tendsto (fun n : ℕ => (1 - 1 / ((n + 1 : ℕ) : ℝ)) * b d) Filter.atTop (𝓝 (b d)) := by
        have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n => by push_cast; rfl)
        simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).mul_const (b d)
      have hdiff_lim : Filter.Tendsto (fun n : ℕ =>
          (virtualPlaceCountC q (M.frobPoly (Aseq n)) d).re / (M.dim (Aseq n) : ℝ) -
            (1 - 1 / ((n + 1 : ℕ) : ℝ)) * b d) Filter.atTop (𝓝 0) := by
        refine squeeze_zero_norm' (a := fun n : ℕ => (1 : ℝ) / (n : ℝ)) ?_
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        refine Filter.eventually_atTop.mpr ⟨max d 1, fun n hn => ?_⟩
        have hnd : d ≤ n := le_trans (le_max_left _ _) hn
        have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
        have hd_Icc : d ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨hd, by omega⟩
        have hd_fl : d ∈ Finset.Icc 1 (Nat.floor (cFn n * (Nat.cast (gSeq n) : ℝ))) :=
          Finset.mem_Icc.mpr ⟨hd, le_trans (by omega : d ≤ n + 1) (hg_c n)⟩
        rw [hA_dim n, hA_pref n d hd_fl, Complex.add_re, Complex.natCast_re, hprof_eq n d hd_Icc]
        set x : ℝ := (1 - 1 / ((n + 1 : ℕ) : ℝ)) * b d
        have hx0 : 0 ≤ x := by
          have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
          exact mul_nonneg (by linarith) (hb_nonneg d hd)
        set gn : ℕ := gSeq n
        set gnR : ℝ := (Nat.cast gn : ℝ)
        have hgpos : (0 : ℝ) < gnR := by
          have : 0 < gn := by change 0 < gSeq n; rw [← hA_dim n]; exact M.dim_pos (Aseq n)
          exact Nat.cast_pos.mpr this
        have hfl_le : (Nat.floor (gnR * x) : ℝ) ≤ gnR * x := Nat.floor_le (by positivity)
        have hfl_gt : gnR * x - 1 < (Nat.floor (gnR * x) : ℝ) := by
          linarith [Nat.lt_floor_add_one (gnR * x)]
        have hp1_nn : 0 ≤ p1PlaceCount q d := p1PlaceCount_nonneg hq2 hd
        have hrew : (p1PlaceCount q d + (Nat.floor (gnR * x) : ℝ)) / gnR - x =
            (p1PlaceCount q d - (gnR * x - (Nat.floor (gnR * x) : ℝ))) / gnR := by
          field_simp [hgpos.ne']; ring
        change ‖(p1PlaceCount q d + (Nat.floor (gnR * x) : ℝ)) / gnR - x‖ ≤ 1 / (n : ℝ)
        rw [hrew, Real.norm_eq_abs, abs_div, abs_of_pos hgpos]
        have hnum_le : |p1PlaceCount q d - (gnR * x - (Nat.floor (gnR * x) : ℝ))| ≤
            p1PlaceCount q d + 1 := by
          rw [abs_le]; constructor <;> linarith
        have hB_le : p1PlaceCount q d + 1 ≤ (Bmax n : ℝ) := by
          have h1 : Nat.ceil (p1PlaceCount q d) + 1 ≤ Bmax n :=
            Finset.le_sup (f := fun j => Nat.ceil (p1PlaceCount q j) + 1) hd_Icc
          have h2 : (Nat.ceil (p1PlaceCount q d) : ℝ) + 1 ≤ (Bmax n : ℝ) := by exact_mod_cast h1
          linarith [Nat.le_ceil (p1PlaceCount q d)]
        have hnB : (n : ℝ) * (Bmax n : ℝ) ≤ gnR := by
          change (n : ℝ) * (Bmax n : ℝ) ≤ (Nat.cast (gSeq n) : ℝ)
          exact_mod_cast hg_Bmax n
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        rw [div_le_div_iff₀ hgpos hn_pos, one_mul]
        calc |p1PlaceCount q d - (gnR * x - (Nat.floor (gnR * x) : ℝ))| * (n : ℝ)
            ≤ (Bmax n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right (hnum_le.trans hB_le) hn_pos.le
          _ ≤ gnR := by linarith
      simpa using hdiff_lim.add hfac_lim
  · -- Necessity (←): Fejér kernel inequality + g_n → ∞
    rintro ⟨Aseq, hA_in, hdim_inf, hlim_B⟩
    have hb_nonneg : ∀ d ≥ 1, 0 ≤ b d := by
      intro d hd
      refine ge_of_tendsto (hlim_B d hd) (Filter.Eventually.of_forall fun n => ?_)
      obtain ⟨k, hk⟩ := hA_in n d hd
      rw [hk, Complex.natCast_re]; positivity
    suffices hfin_le : ∀ D : ℕ, ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) ≤ 1 by
      let fterm : ℕ → ℝ := fun d => if d = 0 then (0 : ℝ) else (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1)
      have hf_nn : ∀ d, 0 ≤ fterm d := fun d => by
        simp only [fterm]; split_ifs with hd0
        · exact le_rfl
        · have hd1 : 1 ≤ d := by omega
          have hsd : 1 < (Real.sqrt q) ^ d := one_lt_pow₀ hs_gt1 (by omega)
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) (hb_nonneg d hd1)) (by linarith)
      have hrange_le : ∀ N : ℕ, ∑ d ∈ Finset.range N, fterm d ≤ 1 := fun N => by
        cases N with
        | zero => simp
        | succ D =>
          have hsplit : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
            ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp only [fterm, ↓reduceIte, zero_add]
          have hcong : ∑ d ∈ Finset.Icc 1 D, (if d = 0 then (0 : ℝ) else (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1)) =
              ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) :=
            Finset.sum_congr rfl fun d hd => by rw [if_neg (by have := (Finset.mem_Icc.mp hd).1; omega)]
          rw [hcong]; exact hfin_le D
      have hsumm : Summable fterm := summable_of_sum_range_le hf_nn hrange_le
      exact ⟨hb_nonneg, hsumm, hsumm.tsum_le_of_sum_range_le hrange_le⟩
    intro D
    -- For every Mf ≥ 1, take n → ∞ in fejer_inequality!
    have hsum_tendsto : ∀ (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (L : ℕ → ℝ),
        (∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (L i))) →
        Filter.Tendsto (fun n => ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, L i)) := by
      intro s f L hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have h1 : (fun n => ∑ i ∈ insert a s, f i n) = fun n => f a n + ∑ i ∈ s, f i n := by
          ext n; exact Finset.sum_insert ha
        rw [h1, Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfejer_lim : ∀ Mf : ℕ, 1 ≤ Mf →
        ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)) *
          (∑ d ∈ Nat.divisors m, (d : ℝ) * b d) ≤ 1 := by
      intro Mf _
      have hLHS_lim : Filter.Tendsto (fun n : ℕ =>
          ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)) *
            ((virtualPointCountC q (M.frobPoly (Aseq n)) m).re / (M.dim (Aseq n) : ℝ)))
          Filter.atTop
          (𝓝 (∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)) *
            (∑ d ∈ Nat.divisors m, (d : ℝ) * b d))) := by
        refine hsum_tendsto _ _ _ fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        refine Filter.Tendsto.const_mul _ ?_
        have hN_rew : ∀ n : ℕ, (virtualPointCountC q (M.frobPoly (Aseq n)) m).re / (M.dim (Aseq n) : ℝ) =
            ∑ d ∈ Nat.divisors m, (d : ℝ) * ((virtualPlaceCountC q (M.frobPoly (Aseq n)) d).re / (M.dim (Aseq n) : ℝ)) := by
          intro n
          rw [virtualPointCountC_eq_sum_divisors q (M.frobPoly (Aseq n)) hm1, Complex.re_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [show (d : ℂ) = ((d : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]; ring
        simp_rw [hN_rew]
        exact hsum_tendsto _ _ _ fun d hd => (hlim_B d (Nat.pos_of_mem_divisors hd)).const_mul (d : ℝ)
      have hRHS_lim : Filter.Tendsto (fun n : ℕ =>
          1 + (1 / (M.dim (Aseq n) : ℝ)) * ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
            (Real.sqrt q) ^ (-(m : ℤ)) * ((q : ℝ) ^ m + 1))
          Filter.atTop (𝓝 1) := by
        have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (M.dim (Aseq n) : ℝ)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hdim_inf)
        simpa using tendsto_const_nhds.add (hinv.mul_const _)
      exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall fun n => fejer_inequality hq2 M (Aseq n) Mf)
    -- Rewrite the Fejér sum by grouping divisors d ∈ Icc 1 D and let Mf → ∞!
    have hD_lim : Filter.Tendsto (fun Mf : ℕ =>
        ∑ d ∈ Finset.Icc 1 D, (d : ℝ) * b d *
          ∑ k ∈ Finset.Icc 1 (Mf / d), (1 - ((d * k : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(d * k : ℤ)))
        Filter.atTop
        (𝓝 (∑ d ∈ Finset.Icc 1 D, (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1))) := by
      refine hsum_tendsto _ _ _ fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hsd_gt1 : 1 < (Real.sqrt q) ^ d := one_lt_pow₀ hs_gt1 (by omega)
      have hgeom_val : (1 / ((Real.sqrt q) ^ d - 1) : ℝ) = ∑' k : ℕ, ((Real.sqrt q) ^ d)⁻¹ ^ (k + 1) := by
        have hr1 : ((Real.sqrt q) ^ d)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsd_gt1
        have hs := (hasSum_geometric_of_lt_one (by positivity) hr1).mul_left ((Real.sqrt q) ^ d)⁻¹
        have h1 : ((Real.sqrt q) ^ d)⁻¹ * (1 - ((Real.sqrt q) ^ d)⁻¹)⁻¹ = 1 / ((Real.sqrt q) ^ d - 1) := by
          have hne : (Real.sqrt q) ^ d ≠ 0 := (by positivity : 0 < (Real.sqrt q) ^ d).ne'
          have hne1 : (Real.sqrt q) ^ d - 1 ≠ 0 := by linarith
          field_simp [hne, hne1]
        rw [← h1, ← hs.tsum_eq]
        exact tsum_congr fun k => by rw [pow_succ']
      rw [show (d : ℝ) * b d / ((Real.sqrt q) ^ d - 1) = (d : ℝ) * b d * (1 / ((Real.sqrt q) ^ d - 1)) by ring]
      refine Filter.Tendsto.const_mul _ ?_
      -- Show ∑_{k=1}^{Mf/d} (1 - dk/(Mf+1)) s^{-dk} → ∑'_{k≥0} (s^{-d})^{k+1} by dominated convergence on ℕ
      rw [hgeom_val]
      have hdom : Summable (fun k : ℕ => ((Real.sqrt q) ^ d)⁻¹ ^ (k + 1)) :=
        (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hsd_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ']
      have htsum_lim := tendsto_tsum_of_dominated_convergence hdom
        (f := fun Mf k => if k < Mf / d then
          (1 - ((d * (k + 1) : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * ((Real.sqrt q) ^ d)⁻¹ ^ (k + 1) else 0)
        (g := fun k => ((Real.sqrt q) ^ d)⁻¹ ^ (k + 1))
        (fun k => by
          have hev : ∀ᶠ Mf in Filter.atTop, k < Mf / d :=
            Filter.eventually_atTop.mpr ⟨d * (k + 1), fun Mf hMf => by
              have : k + 1 ≤ Mf / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
              omega⟩
          have h1 : Filter.Tendsto (fun Mf : ℕ =>
              (1 - ((d * (k + 1) : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * ((Real.sqrt q) ^ d)⁻¹ ^ (k + 1))
              Filter.atTop (𝓝 (((Real.sqrt q) ^ d)⁻¹ ^ (k + 1))) := by
            have h0 : Filter.Tendsto (fun Mf : ℕ => ((d * (k + 1) : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ))
                Filter.atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n => by push_cast; rfl)
            simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).mul_const (((Real.sqrt q) ^ d)⁻¹ ^ (k + 1))
          exact h1.congr' (hev.mono fun Mf hMf => by dsimp only; rw [if_pos hMf]))
        (Filter.Eventually.of_forall fun Mf k => by
          have hpow_nn : 0 ≤ ((Real.sqrt q) ^ d)⁻¹ ^ (k + 1) :=
            pow_nonneg (inv_nonneg.mpr (pow_nonneg hs_pos.le d)) (k + 1)
          split_ifs with hk
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpow_nn]
            have hle1 : d * (k + 1) ≤ Mf := by
              have : k + 1 ≤ Mf / d := by omega
              exact le_trans (Nat.mul_le_mul_left d this) (Nat.mul_div_le Mf d)
            have hfrac_ge0 : 0 ≤ 1 - ((d * (k + 1) : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ) := by
              have h1 : ((d * (k + 1) : ℕ) : ℝ) ≤ ((Mf + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d * (k + 1) ≤ Mf + 1)
              have h2 : ((d * (k + 1) : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
              linarith
            have hfrac_le1 : 1 - ((d * (k + 1) : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ) ≤ 1 := by
              linarith [show (0 : ℝ) ≤ ((d * (k + 1) : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ) by positivity]
            rw [abs_of_nonneg hfrac_ge0]
            exact mul_le_of_le_one_left hpow_nn hfrac_le1
          · rw [norm_zero]; exact hpow_nn)
      refine htsum_lim.congr fun Mf => ?_
      rw [tsum_eq_sum (s := Finset.range (Mf / d)) (fun k hk => if_neg (by simpa [Finset.mem_range] using hk))]
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun k1 _ k2 _ h => by omega)
        (fun j hj => ⟨j - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by have := Finset.mem_Icc.mp hj; omega⟩)
        (fun k hk => ?_)
      rw [if_pos (Finset.mem_range.mp hk)]
      congr 1
      rw [show -((d : ℤ) * ((k + 1 : ℕ) : ℤ)) = -((d * (k + 1) : ℕ) : ℤ) by push_cast; rfl,
        zpow_neg, zpow_natCast, inv_pow, pow_mul]
    refine le_of_tendsto hD_lim (Filter.eventually_atTop.mpr ⟨max D 1, fun Mf hMf => ?_⟩)
    have hMf1 : 1 ≤ Mf := le_trans (le_max_right _ _) hMf
    have hMfD : D ≤ Mf := le_trans (le_max_left _ _) hMf
    refine le_trans ?_ (hfejer_lim Mf hMf1)
    -- Double-sum inequality: restricting d to 1..D is ≤ the full divisor sum over 1..Mf
    have hrew_full : ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)) *
          (∑ d ∈ Nat.divisors m, (d : ℝ) * b d) =
        ∑ d ∈ Finset.Icc 1 Mf, (d : ℝ) * b d *
          ∑ k ∈ Finset.Icc 1 (Mf / d), (1 - ((d * k : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(d * k : ℤ)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun x _ => ⟨x.2, x.1 / x.2⟩)
        (fun x hx => ?_)
        (fun x1 hx1 x2 hx2 h => ?_)
        (fun y hy => ⟨⟨y.1 * y.2, y.1⟩, ?_, ?_⟩)
        (fun x hx => ?_)
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx ⊢
        have hd_pos : 0 < x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
        have hdm : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hx.2.1
        refine ⟨⟨hd_pos, by omega⟩, ⟨Nat.div_pos hdm hd_pos, Nat.div_le_div_right hx.1.2⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx1 hx2
        have h2 : x1.2 = x2.2 := congrArg Sigma.fst h
        have h1 : x1.1 / x1.2 = x2.1 / x2.2 := by
          have := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) h; simpa using this
        have hx1_eq : x1.2 * (x1.1 / x1.2) = x1.1 := Nat.mul_div_cancel' hx1.2.1
        have hx2_eq : x2.2 * (x2.1 / x2.2) = x2.1 := Nat.mul_div_cancel' hx2.2.1
        cases x1; cases x2; dsimp at h1 h2 hx1_eq hx2_eq
        subst h2; congr; rw [← hx1_eq, ← hx2_eq, h1]
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy ⊢
        have hmul_le : y.1 * y.2 ≤ Mf := le_trans (Nat.mul_le_mul_left y.1 hy.2.2) (Nat.mul_div_le Mf y.1)
        exact ⟨⟨Nat.mul_pos hy.1.1 hy.2.1, hmul_le⟩, ⟨dvd_mul_right y.1 y.2, (Nat.mul_pos hy.1.1 hy.2.1).ne'⟩⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc] at hy
        exact Sigma.ext rfl (by simp [Nat.mul_div_cancel_left y.2 hy.1.1])
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
        have hmul : x.2 * (x.1 / x.2) = x.1 := Nat.mul_div_cancel' hx.2.1
        have hmulZ : -((x.2 : ℤ) * ((x.1 / x.2 : ℕ) : ℤ)) = -(x.1 : ℤ) := by
          exact_mod_cast congrArg (fun n : ℕ => -(n : ℤ)) hmul
        rw [hmul, hmulZ]; ring
    rw [hrew_full]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMfD) fun d hd _ => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    refine mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (hb_nonneg d hd1)) (Finset.sum_nonneg fun k hk => ?_)
    have hdk : d * k ≤ Mf := le_trans (Nat.mul_le_mul_left d (Finset.mem_Icc.mp hk).2) (Nat.mul_div_le Mf d)
    have hfrac : 0 ≤ 1 - ((d * k : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ) := by
      have h1 : ((d * k : ℕ) : ℝ) ≤ ((Mf + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d * k ≤ Mf + 1)
      linarith [div_le_one_of_le₀ h1 (by positivity : (0 : ℝ) ≤ ((Mf + 1 : ℕ) : ℝ))]
    exact mul_nonneg hfrac (zpow_nonneg hs_pos.le _)

/-- **Corollary 1 (`cor:dv-sharp`, Sharpness of the Drinfeld–Vlăduţ Bound on `𝒫_q`):**
1. For every sequence `(A_n)` in `𝒫_q` with `dim A_n → ∞` and every `ε > 0`, eventually
   `B_1(A_n) / dim A_n ≤ √q - 1 + ε` (so `limsup B_1(A_n) / dim A_n ≤ √q - 1`).
2. There exists a sequence `(A_n)` in `𝒫_q` with `dim A_n → ∞` and
   `lim_{n → ∞} B_1(A_n) / dim A_n = √q - 1`. -/
theorem corollary_dv_sharp {q p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hq : q = p ^ r)
    (hGao : GaoPrescribedPrefixIrred) (M : PPAVModel q) :
    (∀ (A : ℕ → M.Carrier), (∀ n, InClassPq M (A n)) →
      Filter.Tendsto (fun n => M.dim (A n)) Filter.atTop Filter.atTop →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        (virtualPlaceCountC q (M.frobPoly (A n)) 1).re / (M.dim (A n) : ℝ) ≤ Real.sqrt q - 1 + ε) ∧
    (∃ A : ℕ → M.Carrier,
      (∀ n, InClassPq M (A n)) ∧
      Filter.Tendsto (fun n => M.dim (A n)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto
        (fun n => (virtualPlaceCountC q (M.frobPoly (A n)) 1).re / (M.dim (A n) : ℝ))
        Filter.atTop (𝓝 (Real.sqrt q - 1))) := by
  have hq2 : 2 ≤ q := by rw [hq]; exact le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hs_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by positivity)
  have hs_gt1 : 1 < Real.sqrt q := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; exact_mod_cast (by omega : 1 < q)
  constructor
  · -- Part 1: Upper bound from fejer_inequality + N_m(A_n) ≥ B_1(A_n)
    intro Aseq hA_in hdim_inf ε hε
    -- Choose Mf large enough that (∑_{m=1}^{Mf} (1 - m/(Mf+1)) s^{-m})⁻¹ < √q - 1 + ε/2
    have hsum_lim : Filter.Tendsto (fun Mf : ℕ =>
        ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)))
        Filter.atTop (𝓝 (1 / (Real.sqrt q - 1))) := by
      have hgeom_val : (1 / (Real.sqrt q - 1) : ℝ) = ∑' k : ℕ, (Real.sqrt q)⁻¹ ^ (k + 1) := by
        have hs := (hasSum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left (Real.sqrt q)⁻¹
        have h1 : (Real.sqrt q)⁻¹ * (1 - (Real.sqrt q)⁻¹)⁻¹ = 1 / (Real.sqrt q - 1) := by
          have hne1 : Real.sqrt q - 1 ≠ 0 := by linarith
          field_simp [hs_pos.ne', hne1]
        rw [← h1, ← hs.tsum_eq]; exact tsum_congr fun k => by rw [pow_succ']
      rw [hgeom_val]
      have hdom : Summable (fun k : ℕ => (Real.sqrt q)⁻¹ ^ (k + 1)) :=
        (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs_gt1)).mul_left _ |>.congr fun k => by rw [← pow_succ']
      have htsum := tendsto_tsum_of_dominated_convergence hdom
        (f := fun Mf k => if k < Mf then (1 - ((k + 1 : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q)⁻¹ ^ (k + 1) else 0)
        (g := fun k => (Real.sqrt q)⁻¹ ^ (k + 1))
        (fun k => by
          have hev : ∀ᶠ Mf in Filter.atTop, k < Mf := Filter.eventually_atTop.mpr ⟨k + 1, fun _ h => by omega⟩
          have h1 : Filter.Tendsto (fun Mf : ℕ => (1 - ((k + 1 : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q)⁻¹ ^ (k + 1))
              Filter.atTop (𝓝 ((Real.sqrt q)⁻¹ ^ (k + 1))) := by
            have h0 : Filter.Tendsto (fun Mf : ℕ => ((k + 1 : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ)) Filter.atTop (𝓝 0) :=
              tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).congr fun n => by push_cast; rfl)
            simpa using (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h0).mul_const ((Real.sqrt q)⁻¹ ^ (k + 1))
          exact h1.congr' (hev.mono fun Mf hMf => by dsimp only; rw [if_pos hMf]))
        (Filter.Eventually.of_forall fun Mf k => by
          split_ifs with hk
          · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hs_pos.le) _)]
            have h1 : ((k + 1 : ℕ) : ℝ) ≤ ((Mf + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ Mf + 1)
            have hge0 : 0 ≤ 1 - ((k + 1 : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ) := by
              linarith [div_le_one_of_le₀ h1 (by positivity : (0 : ℝ) ≤ ((Mf + 1 : ℕ) : ℝ))]
            rw [abs_of_nonneg hge0]
            exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hs_pos.le) _) (by linarith [show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / ((Mf + 1 : ℕ) : ℝ) by positivity])
          · rw [norm_zero]; exact pow_nonneg (inv_nonneg.mpr hs_pos.le) _)
      refine htsum.congr fun Mf => ?_
      rw [tsum_eq_sum (s := Finset.range Mf) (fun k hk => if_neg (by simpa [Finset.mem_range] using hk))]
      refine Finset.sum_bij (fun k _ => k + 1)
        (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩)
        (fun k1 _ k2 _ h => by omega)
        (fun m hm => ⟨m - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega),
          by have := Finset.mem_Icc.mp hm; omega⟩)
        (fun k hk => by rw [if_pos (Finset.mem_range.mp hk), zpow_neg, zpow_natCast, inv_pow])
    have hinv_lim : Filter.Tendsto (fun Mf : ℕ =>
        (∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)))⁻¹)
        Filter.atTop (𝓝 (Real.sqrt q - 1)) := by
      have h := hsum_lim.inv₀ (by positivity : (1 / (Real.sqrt q - 1) : ℝ) ≠ 0)
      simpa [one_div] using h
    obtain ⟨Mf, hMf_ge1, hMf_lt⟩ : ∃ Mf : ℕ, 1 ≤ Mf ∧
        (∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)))⁻¹ <
          Real.sqrt q - 1 + ε / 2 := by
      have hev := (Metric.tendsto_atTop.mp hinv_lim) (ε / 2) (by linarith)
      obtain ⟨M0, hM0⟩ := hev
      refine ⟨max M0 1, le_max_right _ _, ?_⟩
      have h := hM0 (max M0 1) (le_max_left _ _)
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    set S_M : ℝ := ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ))
    have hSM_pos : 0 < S_M := by
      refine Finset.sum_pos (fun m hm => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hMf_ge1⟩⟩
      have hm_le : m ≤ Mf := (Finset.mem_Icc.mp hm).2
      have h1 : (m : ℝ) < ((Mf + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m < Mf + 1)
      have h2 : (m : ℝ) / ((Mf + 1 : ℕ) : ℝ) < 1 := (div_lt_one (by positivity)).mpr h1
      exact mul_pos (by linarith) (zpow_pos hs_pos _)
    set R_M : ℝ := ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) *
      (Real.sqrt q) ^ (-(m : ℤ)) * ((q : ℝ) ^ m + 1)
    have htail_lim : Filter.Tendsto (fun n : ℕ => (1 / (M.dim (Aseq n) : ℝ)) * R_M / S_M) Filter.atTop (𝓝 0) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (M.dim (Aseq n) : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hdim_inf)
      simpa using (hinv.mul_const R_M).div_const S_M
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by linarith)
    refine Filter.eventually_atTop.mpr ⟨N0, fun n hn => ?_⟩
    have hfej := fejer_inequality hq2 M (Aseq n) Mf
    -- Since B_d(A_n) ≥ 0 for all d ≥ 1, N_m(A_n) ≥ B_1(A_n) for all m ≥ 1
    have hN_ge_B1 : ∀ m ∈ Finset.Icc 1 Mf,
        (virtualPlaceCountC q (M.frobPoly (Aseq n)) 1).re ≤ (virtualPointCountC q (M.frobPoly (Aseq n)) m).re := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [virtualPointCountC_eq_sum_divisors q (M.frobPoly (Aseq n)) hm1, Complex.re_sum]
      have h1_mem : 1 ∈ Nat.divisors m := Nat.one_mem_divisors.mpr (by omega)
      have hnonneg : ∀ d ∈ Nat.divisors m, 0 ≤ ((d : ℂ) * virtualPlaceCountC q (M.frobPoly (Aseq n)) d).re := by
        intro d hd
        obtain ⟨k, hk⟩ := hA_in n d (Nat.pos_of_mem_divisors hd)
        rw [hk, ← Nat.cast_mul, Complex.natCast_re]; positivity
      have hle := Finset.single_le_sum hnonneg h1_mem
      simpa using hle
    have hg_pos : (0 : ℝ) < (M.dim (Aseq n) : ℝ) := by exact_mod_cast M.dim_pos (Aseq n)
    have hB1_mul : ((virtualPlaceCountC q (M.frobPoly (Aseq n)) 1).re / (M.dim (Aseq n) : ℝ)) * S_M ≤
        1 + (1 / (M.dim (Aseq n) : ℝ)) * R_M := by
      calc ((virtualPlaceCountC q (M.frobPoly (Aseq n)) 1).re / (M.dim (Aseq n) : ℝ)) * S_M
          = ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)) *
              ((virtualPlaceCountC q (M.frobPoly (Aseq n)) 1).re / (M.dim (Aseq n) : ℝ)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ ∑ m ∈ Finset.Icc 1 Mf, (1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ)) * (Real.sqrt q) ^ (-(m : ℤ)) *
              ((virtualPointCountC q (M.frobPoly (Aseq n)) m).re / (M.dim (Aseq n) : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_le : m ≤ Mf := (Finset.mem_Icc.mp hm).2
            have h1 : (m : ℝ) ≤ ((Mf + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : m ≤ Mf + 1)
            have hfrac : 0 ≤ 1 - (m : ℝ) / ((Mf + 1 : ℕ) : ℝ) := by
              linarith [div_le_one_of_le₀ h1 (by positivity : (0 : ℝ) ≤ ((Mf + 1 : ℕ) : ℝ))]
            exact mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (hN_ge_B1 m hm) hg_pos.le)
              (mul_nonneg hfrac (zpow_nonneg hs_pos.le _))
        _ ≤ 1 + (1 / (M.dim (Aseq n) : ℝ)) * R_M := hfej
    have hdiv := (le_div_iff₀ hSM_pos).mpr hB1_mul
    rw [add_div, one_div] at hdiv
    have htail_lt := hN0 n hn
    rw [Real.dist_eq, sub_zero] at htail_lt
    linarith [(abs_lt.mp htail_lt).2]
  · -- Part 2: Attainment from Theorem 2 at b_1 = √q - 1, b_d = 0 (d ≥ 2)
    let bSharp : ℕ → ℝ := fun d => if d = 1 then Real.sqrt q - 1 else 0
    have hin : InTvSimplex q bSharp := by
      refine ⟨fun d _ => by simp only [bSharp]; split_ifs <;> linarith, ?_, ?_⟩
      · refine summable_of_ne_finset_zero (s := {1}) fun d hd => ?_
        have hd1 : d ≠ 1 := by simpa using hd
        simp [bSharp, hd1]
      · rw [tsum_eq_single 1 (fun d hd => by simp [bSharp, hd])]
        simp only [bSharp, ↓reduceIte, one_ne_zero, Nat.cast_one, one_mul, pow_one]
        rw [div_self (by linarith : Real.sqrt q - 1 ≠ 0)]
    obtain ⟨Aseq, hA_in, hdim_inf, hlim_B⟩ := (theorem_simplex hp hr hq hGao M bSharp).mp hin
    refine ⟨Aseq, hA_in, hdim_inf, ?_⟩
    simpa [bSharp] using hlim_B 1 le_rfl

end InfoTheory.PaperProofs.IharaConstantPpavSimplex
