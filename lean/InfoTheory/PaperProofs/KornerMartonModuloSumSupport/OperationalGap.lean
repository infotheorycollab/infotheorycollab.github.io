import InfoTheory.PaperProofs.KornerMartonModuloSumSupport.CodeConverse
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# How much can any code save on `2 H(Z)`?
-/

open scoped BigOperators
open InfoTheory.Bridge InfoTheory.Known Real
open InfoTheory.Problems.KornerMartonModuloSum
open InfoTheory.Known.Certificates.KornerMartonModuloSum

namespace InfoTheory.PaperProofs.KornerMartonModuloSum

attribute [local instance] boolAddGroup

variable (P : ProbDist (Bool × Bool))

/-- `H(X)`, `H(Y)` and `H(X, Y)` in bits. -/
noncomputable def entX : ℝ := shannonEntropy P.fst
/-- `H(Y)` in bits. -/
noncomputable def entY : ℝ := shannonEntropy P.snd
/-- `H(X, Y)` in bits. -/
noncomputable def entXY : ℝ := shannonEntropy P

lemma ent_word_fst (n : ℕ) : ent (wordLaw P n) (fun t => t.1) = n * entX P := by
  have h : (wordLaw P n).map (fun t => t.1) = iidDist P.fst n := probDist_ext fun x => by
    have := wordLaw_fst P n x
    rw [fst_eq_map] at this; exact this
  unfold ent; rw [h, shannonEntropy_iidDist]; rfl

lemma wordLaw_snd (n : ℕ) (y : Fin n → Bool) :
    (wordLaw P n).snd.pmf y = ∏ i, P.snd.pmf (y i) := by
  simp only [ProbDist.snd, wordLaw_pmf]
  rw [Fintype.prod_sum]

lemma ent_word_snd (n : ℕ) : ent (wordLaw P n) (fun t => t.2) = n * entY P := by
  have h : (wordLaw P n).map (fun t => t.2) = iidDist P.snd n := probDist_ext fun x => by
    have := wordLaw_snd P n x
    rw [snd_eq_map] at this; exact this
  unfold ent; rw [h, shannonEntropy_iidDist]; rfl

lemma ent_word (n : ℕ) : ent (wordLaw P n) (fun t => t) = n * entXY P := by
  have h1 : ent (wordLaw P n) (fun t => t) = ent (iidDist P n) (fun s => s) := by
    unfold wordLaw
    rw [ent_map]
    exact ent_eq_of_fun _ _ _ (fun t i => (t.1 i, t.2 i)) (fun s => (fun i => (s i).1, fun i => (s i).2))
      (fun s => rfl) (fun s => rfl)
  rw [h1, ent_id, shannonEntropy_iidDist]; rfl

lemma infoXZ_eq : infoXZ P = entX P + entZ P - entXY P := by
  unfold infoXZ
  rw [mutualInfo_map]
  have h1 : ent P (fun s => (s.1, xor s.1 s.2)) = ent P (fun s => s) :=
    ent_eq_of_fun _ _ _ (fun a => (a.1, xor a.1 a.2)) (fun s => (s.1, xor s.1 s.2))
      (fun s => by simp) (fun s => rfl)
  rw [h1, ent_id]
  unfold entX entZ entXY ent
  rw [fst_eq_map]

variable {P}

/-- **Finite-block converse for all codes.** With `e = 1 + n P_e`, the excess rates over the
conditional entropies obey a linear trade-off with slope `ζ_X`. -/
theorem code_tradeoff (h : SimRegion P) {n M₁ M₂ : ℕ} (enc₁ : (Fin n → Bool) → Fin M₁)
    (enc₂ : (Fin n → Bool) → Fin M₂) (dec : Fin M₁ × Fin M₂ → Fin n → Bool) :
    0 ≤ log2 M₁ - n * (entXY P - entY P) + (1 + n * moduloSumError P n M₁ M₂ enc₁ enc₂ dec) ∧
      n * infoXZ P ≤ (log2 M₂ - n * (entXY P - entX P) +
          (1 + n * moduloSumError P n M₁ M₂ enc₁ enc₂ dec)) +
        zetaX P * (log2 M₁ - n * (entXY P - entY P) +
          (1 + n * moduloSumError P n M₁ M₂ enc₁ enc₂ dec)) := by
  set p := wordLaw P n with hp
  set e := 1 + n * moduloSumError P n M₁ M₂ enc₁ enc₂ dec with he
  have hF := fano_code P enc₁ enc₂ dec
  rw [← he] at hF
  have hU := ent_le_log_card p (fun t => enc₁ t.1)
  have hV := ent_le_log_card p (fun t => enc₂ t.2)
  have hsub := ent_subadd p (fun t => enc₁ t.1) (fun t => enc₂ t.2)
  -- `H(Z | U, Y) ≤ H(Z | U, V)`
  have h1 : ent p (fun t => (xorWord t.1 t.2, (enc₁ t.1, t.2))) - ent p (fun t => (enc₁ t.1, t.2)) ≤
      ent p (fun t => (xorWord t.1 t.2, (enc₁ t.1, enc₂ t.2))) -
        ent p (fun t => (enc₁ t.1, enc₂ t.2)) := by
    have hs := ent_submod p (fun t => xorWord t.1 t.2) (fun t => t.2)
      (fun t => (enc₁ t.1, enc₂ t.2))
    have e1 : ent p (fun t => (xorWord t.1 t.2, t.2, (enc₁ t.1, enc₂ t.2))) =
        ent p (fun t => (xorWord t.1 t.2, (enc₁ t.1, t.2))) :=
      ent_eq_of_fun _ _ _ (fun a => (a.1, (a.2.2.1, a.2.1))) (fun a => (a.1, a.2.2, (a.2.1, enc₂ a.2.2)))
        (fun t => rfl) (fun t => rfl)
    have e2 : ent p (fun t => (t.2, (enc₁ t.1, enc₂ t.2))) = ent p (fun t => (enc₁ t.1, t.2)) :=
      ent_eq_of_fun _ _ _ (fun a => (a.2.1, a.1)) (fun a => (a.2, (a.1, enc₂ a.2)))
        (fun t => rfl) (fun t => rfl)
    rw [e1, e2] at hs; linarith
  have hxx : ∀ x y : Fin n → Bool, xorWord (xorWord x y) y = x := fun x y => by
    funext i; simp [xorWord]
  have h2 : ent p (fun t => t) ≤ ent p (fun t => (xorWord t.1 t.2, (enc₁ t.1, t.2))) :=
    ent_le_of_fun _ _ _ (fun a => (xorWord a.1 a.2.2, a.2.2)) fun t => by simp [hxx]
  have hXY := ent_word P n
  have hX := ent_word_fst P n
  have hY := ent_word_snd P n
  have hZ : ent p (fun t => t.1 + t.2) = n * entZ P := entropy_zLaw_word P n
  have hIY : mutualInfo (p.map (fun t => (enc₁ t.1, t.2))) = ent p (fun t => enc₁ t.1) +
      ent p (fun t => t.2) - ent p (fun t => (enc₁ t.1, t.2)) := mutualInfo_map _ _ _
  have hIZ : mutualInfo (p.map (fun t => (enc₁ t.1, t.1 + t.2))) = ent p (fun t => enc₁ t.1) +
      ent p (fun t => t.1 + t.2) - ent p (fun t => (enc₁ t.1, t.1 + t.2)) := mutualInfo_map _ _ _
  have h0 : 0 ≤ mutualInfo (p.map (fun t => (enc₁ t.1, t.2))) := mutualInfo_nonneg _
  have hc := info_contract h enc₁ (n := n)
  have hζ0 : 0 ≤ zetaX P := by
    have h3 : 0 < 1 - rhoZ P ^ 2 := by
      have := rho_lt_one h.pos
      rw [← sq_abs]; nlinarith [abs_nonneg (rhoZ P)]
    exact le_min zero_le_one (by positivity)
  rw [← hp] at hXY hX hY hc
  have hA : mutualInfo (p.map (fun t => (enc₁ t.1, t.2))) ≤ log2 M₁ - n * (entXY P - entY P) + e := by
    rw [hIY, hY]; linarith
  have h4 : ent p (fun t => (enc₁ t.1, t.1 + t.2)) ≤
      ent p (fun t => (xorWord t.1 t.2, (enc₁ t.1, enc₂ t.2))) :=
    ent_le_of_fun _ _ _ (fun a => (a.2.1, a.1)) fun t => rfl
  refine ⟨h0.trans hA, ?_⟩
  have h5 := mul_le_mul_of_nonneg_left hA hζ0
  rw [infoXZ_eq]
  rw [hIZ, hZ] at hc
  linarith

lemma log2_rate_le {n : ℕ} {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ) ≤ n * (R + ε) := by
  have hx : 0 ≤ (n : ℝ) * (R + ε) := by positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (R + ε)) := Real.one_le_rpow one_le_two hx
  have hM : ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (R + ε)) := by
    have : (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) ≤
        Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε))) := max_le (Nat.le_floor (by simpa using h1)) le_rfl
    exact (Nat.cast_le.2 this).trans (Nat.floor_le (by positivity))
  have hpos : (0 : ℝ) < ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (R + ε)))) : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have h2 := log_le_log hpos hM
  rw [log_rpow two_pos] at h2
  unfold log2
  rw [div_le_iff₀ log_two_pos]; exact h2

lemma zetaX_mem (h : SimRegion P) : 0 ≤ zetaX P ∧ zetaX P ≤ 1 := by
  have h3 : 0 < 1 - rhoZ P ^ 2 := by
    have := rho_lt_one h.pos
    rw [← sq_abs]; nlinarith [abs_nonneg (rhoZ P)]
  exact ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

/-- **Outer bound for achievable rates**, one side. -/
theorem achievable_tradeoff (h : SimRegion P) {R₁ R₂ : ℝ} (hR : IsModuloSumAchievable P R₁ R₂) :
    0 ≤ R₁ - (entXY P - entY P) ∧
      infoXZ P ≤ (R₂ - (entXY P - entX P)) + zetaX P * (R₁ - (entXY P - entY P)) := by
  obtain ⟨hz0, hz1⟩ := zetaX_mem h
  obtain ⟨h1, h2, h3⟩ := hR
  have key : ∀ ε > 0, 0 ≤ R₁ - (entXY P - entY P) + 3 * ε ∧
      infoXZ P ≤ (R₂ - (entXY P - entX P) + 3 * ε) + zetaX P * (R₁ - (entXY P - entY P) + 3 * ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := h3 ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    set n := max N (K + 1) with hn
    obtain ⟨enc₁, enc₂, dec, herr⟩ := hN n (le_max_left _ _)
    have hn0 : (0 : ℝ) < n := by
      exact_mod_cast lt_of_lt_of_le (Nat.succ_pos K) (le_max_right N (K + 1))
    have hnK : (K : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_succ K).trans (le_max_right N (K + 1))
    have hnε : 1 ≤ n * ε := by
      rw [div_lt_iff₀ hε] at hK; nlinarith
    obtain ⟨t1, t2⟩ := code_tradeoff h enc₁ enc₂ dec
    have l1 := log2_rate_le (n := n) h1 hε
    have l2 := log2_rate_le (n := n) h2 hε
    have he := mul_le_mul_of_nonneg_left herr hn0.le
    set A := log2 _ - n * (entXY P - entY P) + (1 + n * moduloSumError P n _ _ enc₁ enc₂ dec) with hA
    have hA1 : A ≤ n * (R₁ - (entXY P - entY P) + 3 * ε) := by rw [hA]; nlinarith
    constructor
    · exact nonneg_of_mul_nonneg_right (t1.trans hA1) hn0
    · have h5 := mul_le_mul_of_nonneg_left hA1 hz0
      refine le_of_mul_le_mul_left ?_ hn0
      nlinarith
  constructor
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := (key (δ / 3) (by linarith)).1; linarith
  · refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := (key (δ / 6) (by linarith)).2
    nlinarith

/-! ### Exchange of the two terminals -/

lemma wordLaw_pswap_expect (n : ℕ) (φ : (Fin n → Bool) × (Fin n → Bool) → ℝ) :
    ∑ t, (wordLaw (pswap P) n).pmf t * φ t = ∑ t, (wordLaw P n).pmf t * φ (t.2, t.1) := by
  rw [← wordLaw_pswap]
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun t => rfl

lemma achievable_pswap {R₁ R₂ : ℝ} (hR : IsModuloSumAchievable P R₁ R₂) :
    IsModuloSumAchievable (pswap P) R₂ R₁ := by
  obtain ⟨h1, h2, h3⟩ := hR
  refine ⟨h2, h1, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := h3 ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨enc₁, enc₂, dec, herr⟩ := hN n hn
  refine ⟨enc₂, enc₁, fun s => dec (s.2, s.1), le_trans (le_of_eq ?_) herr⟩
  rw [moduloSumError_eq_expect, moduloSumError_eq_expect, wordLaw_pswap_expect]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [add_comm t.2 t.1]

lemma entX_pswap : entX (pswap P) = entY P := rfl

lemma entY_pswap : entY (pswap P) = entX P := rfl

lemma entXY_pswap : entXY (pswap P) = entXY P := by
  unfold entXY
  rw [shannonEntropy_eq_sum_negMulLog, shannonEntropy_eq_sum_negMulLog]
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun t => rfl

lemma entZ_pswap : entZ (pswap P) = entZ P :=
  congrArg shannonEntropy (zLaw_pswap P)

/-- Full support and `|μ_X|, |μ_Y| < |ρ|`: the open square on which Slepian–Wolf coding of `(X,Y)`
is not optimal. -/
structure SquareRegion (P : ProbDist (Bool × Bool)) : Prop where
  pos : ∀ s, 0 < P.pmf s
  ltX : |muX P| < |rhoZ P|
  ltY : |muY P| < |rhoZ P|

lemma SquareRegion.sim (h : SquareRegion P) : SimRegion P := ⟨h.pos, h.ltY⟩

lemma SquareRegion.simSwap (h : SquareRegion P) : SimRegion (pswap P) :=
  ⟨fun s => h.pos _, by rw [muY_pswap, rhoZ_pswap]; exact h.ltX⟩

/-- The linear program behind the gap bound. -/
lemma lp_bound {a b i j z w : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hi : i ≤ b + z * a) (hj : j ≤ a + w * b) (hi0 : 0 ≤ i)
    (hj0 : 0 ≤ j) : i + j - (a + b) ≤ w * i + z * j := by
  rcases le_or_gt a j with h1 | h1
  · rcases le_or_gt b i with h2 | h2
    · nlinarith [mul_le_mul_of_nonneg_left h1 hz0, mul_le_mul_of_nonneg_left h2 hw0]
    · nlinarith [mul_nonneg hz0 hj0, mul_nonneg (sub_nonneg.2 hw1) (sub_nonneg.2 h2.le)]
  · nlinarith [mul_nonneg hw0 hi0, mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 h1.le)]

variable (P) in
/-- `ζ_X` for the exchanged source. -/
noncomputable def zetaY : ℝ := zetaX (pswap P)

variable (P) in
/-- `I(Y; Z)` in bits. -/
noncomputable def infoYZ : ℝ := infoXZ (pswap P)

/-- Every achievable pair has sum rate at least `2 H(Z) - ζ_Y I(X;Z) - ζ_X I(Y;Z)`. -/
theorem achievable_sum_ge (h : SquareRegion P) {R₁ R₂ : ℝ} (hR : IsModuloSumAchievable P R₁ R₂) :
    2 * entZ P - (zetaY P * infoXZ P + zetaX P * infoYZ P) ≤ R₁ + R₂ := by
  have a2 := (achievable_tradeoff h.sim hR).2
  have b2 := (achievable_tradeoff h.simSwap (achievable_pswap hR)).2
  rw [entX_pswap, entY_pswap, entXY_pswap] at b2
  obtain ⟨z0, z1⟩ := zetaX_mem h.sim
  obtain ⟨w0, w1⟩ := zetaX_mem h.simSwap
  have hi0 : 0 ≤ infoXZ P := mutualInfo_nonneg _
  have hj0 : 0 ≤ infoXZ (pswap P) := mutualInfo_nonneg _
  have hlp := lp_bound z0 z1 w0 w1 a2 b2 hi0 hj0
  have e1 := infoXZ_eq P
  have e2 := infoXZ_eq (pswap P)
  rw [entX_pswap, entZ_pswap, entXY_pswap] at e2
  unfold zetaY infoYZ
  linarith

/-- **Gap theorem.** The optimal sum rate lies within `ζ_Y I(X;Z) + ζ_X I(Y;Z)` of `2 H(Z)`. -/
theorem minSumRate_gap (h : SquareRegion P) :
    2 * entZ P - (zetaY P * infoXZ P + zetaX P * infoYZ P) ≤ moduloSumMinSumRate P ∧
      moduloSumMinSumRate P ≤ 2 * entZ P := by
  constructor
  · refine le_csInf (moduloSumSet_nonempty P) ?_
    rintro S ⟨R₁, R₂, rfl, hR⟩
    exact achievable_sum_ge h hR
  · exact csInf_le (moduloSumSet_bddBelow P) ⟨_, _, by ring, achievable_entZ P⟩

/-! ### Explicit form -/

variable (P) in
/-- `μ_Y - ρ μ_X`; it vanishes iff `X` and `Z` are independent. -/
noncomputable def devX : ℝ := muY P - rhoZ P * muX P

variable (P) in
/-- `μ_X - ρ μ_Y`; it vanishes iff `Y` and `Z` are independent. -/
noncomputable def devY : ℝ := muX P - rhoZ P * muY P

lemma infoXZ_le (hp : ∀ s, 0 < P.pmf s) :
    infoXZ P ≤ devX P ^ 2 / ((1 - muX P ^ 2) * (1 - rhoZ P ^ 2)) / log 2 := by
  have hchi := chiXZ_bool P (muX_lt_one hp) (rho_lt_one hp)
  rw [le_div_iff₀ log_two_pos, mul_comm, devX, ← hchi]
  unfold infoXZ
  set J := P.map (fun s => (s.1, xor s.1 s.2)) with hJ
  rw [mutualInfo_eq_klDivergence]
  refine (klDivergence_le_chi _ _ (absCont_prod_marginals J)).trans (le_of_eq ?_)
  have h1 : J.fst = P.fst := by rw [fst_eq_map, hJ, map_comp_eq, fst_eq_map]; rfl
  have h2 : J.snd = zLaw P := by rw [snd_eq_map, hJ, map_comp_eq]; rfl
  have h3 : ∀ x z, J.pmf (x, z) = P.pmf (x, x + z) := fun x z => by
    refine map_pmf_of_expect (q := fun a : Bool × Bool => P.pmf (a.1, a.1 + a.2))
      (fun φ => ?_) (x, z)
    rw [sum_bool_prod, sum_bool_prod]
    have t : ∀ a b : Bool, a + b = xor a b := fun _ _ => rfl
    simp only [t, Bool.xor_false, Bool.xor_true, Bool.not_true, Bool.not_false]
    ring
  rw [Fintype.sum_prod_type]
  unfold chiXZ
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [h1, h2, h3]; rfl

lemma zetaX_le (P : ProbDist (Bool × Bool)) :
    zetaX P ≤ 2 * devX P ^ 2 / ((rhoZ P - muX P * muY P) ^ 2 * (1 - rhoZ P ^ 2)) := by
  refine (min_le_right _ _).trans (le_of_eq ?_)
  unfold slopeX devX
  rw [div_pow, mul_div_assoc', div_div]

lemma one_sub_sq_pos {x : ℝ} (h : |x| < 1) : 0 < 1 - x ^ 2 := by
  rw [← sq_abs]; nlinarith [abs_nonneg x]

/-- **Explicit gap.** -/
theorem minSumRate_gap_explicit (h : SquareRegion P) :
    2 * entZ P - moduloSumMinSumRate P ≤
      2 * devX P ^ 2 * devY P ^ 2 /
        (log 2 * (1 - rhoZ P ^ 2) ^ 2 * (rhoZ P - muX P * muY P) ^ 2) *
        (1 / (1 - muX P ^ 2) + 1 / (1 - muY P ^ 2)) := by
  have hg := (minSumRate_gap h).1
  have hz := one_sub_sq_pos (rho_lt_one h.pos)
  have hx := one_sub_sq_pos (muX_lt_one h.pos)
  have hy := one_sub_sq_pos (muY_lt_one h.pos)
  have hd := h.sim.den_ne
  have hd2 : 0 < (rhoZ P - muX P * muY P) ^ 2 := by positivity
  have hl := log_two_pos
  have i1 := infoXZ_le h.pos
  have i2 := infoXZ_le (P := pswap P) fun s => h.pos _
  have z1 := zetaX_le P
  have z2 := zetaX_le (pswap P)
  have e1 : devX (pswap P) = devY P := by
    unfold devX devY; rw [muX_pswap, muY_pswap, rhoZ_pswap]
  rw [e1, muX_pswap, rhoZ_pswap] at i2
  rw [e1, muX_pswap, muY_pswap, rhoZ_pswap] at z2
  have n1 : 0 ≤ infoXZ P := mutualInfo_nonneg _
  have n2 : 0 ≤ infoXZ (pswap P) := mutualInfo_nonneg _
  have w0 := (zetaX_mem h.simSwap).1
  have v0 := (zetaX_mem h.sim).1
  have m1 := mul_le_mul z2 i1 n1 (by rw [mul_comm (muY P)]; positivity)
  have m2 := mul_le_mul z1 i2 n2 (by positivity)
  have hfin : 2 * devY P ^ 2 / ((rhoZ P - muY P * muX P) ^ 2 * (1 - rhoZ P ^ 2)) *
      (devX P ^ 2 / ((1 - muX P ^ 2) * (1 - rhoZ P ^ 2)) / log 2) +
      2 * devX P ^ 2 / ((rhoZ P - muX P * muY P) ^ 2 * (1 - rhoZ P ^ 2)) *
      (devY P ^ 2 / ((1 - muY P ^ 2) * (1 - rhoZ P ^ 2)) / log 2) =
      2 * devX P ^ 2 * devY P ^ 2 /
        (log 2 * (1 - rhoZ P ^ 2) ^ 2 * (rhoZ P - muX P * muY P) ^ 2) *
        (1 / (1 - muX P ^ 2) + 1 / (1 - muY P ^ 2)) := by
    rw [mul_comm (muY P) (muX P)]
    have a1 := hz.ne'
    have a2 := hx.ne'
    have a3 := hy.ne'
    have a4 := hl.ne'
    generalize 1 - rhoZ P ^ 2 = u at *
    generalize 1 - muX P ^ 2 = v at *
    generalize 1 - muY P ^ 2 = w at *
    generalize rhoZ P - muX P * muY P = d at *
    field_simp
  rw [← hfin]
  unfold zetaY infoYZ at hg
  linarith

/-- If `Z` is independent of `X` or of `Y`, the optimal sum rate is `2 H(Z)` (Nair–Wang). -/
theorem minSumRate_eq_of_indep (h : SquareRegion P) (hd : devX P = 0 ∨ devY P = 0) :
    moduloSumMinSumRate P = 2 * entZ P := by
  have h1 := minSumRate_gap_explicit h
  have h2 := (minSumRate_gap h).2
  have h3 : devX P ^ 2 * devY P ^ 2 = 0 := by rcases hd with hd | hd <;> rw [hd] <;> ring
  rw [mul_assoc 2, h3] at h1
  simp at h1
  linarith

/-- **Fourth-order gap.** If `|μ_X|, |μ_Y| ≤ |ρ|/2`, no code saves more than
`55 (μ_X² + μ_Y²)² / (ρ² (1-ρ²)²)` bits on `2 H(Z)`. -/
theorem minSumRate_gap_fourth (hp : ∀ s, 0 < P.pmf s) (hρ : rhoZ P ≠ 0)
    (hX : |muX P| ≤ |rhoZ P| / 2) (hY : |muY P| ≤ |rhoZ P| / 2) :
    2 * entZ P - moduloSumMinSumRate P ≤
      55 * (muX P ^ 2 + muY P ^ 2) ^ 2 / (rhoZ P ^ 2 * (1 - rhoZ P ^ 2) ^ 2) := by
  have hr0 : 0 < |rhoZ P| := abs_pos.2 hρ
  have hS : SquareRegion P := ⟨hp, by linarith, by linarith⟩
  have hr1 := rho_lt_one hp
  have hz := one_sub_sq_pos hr1
  refine (minSumRate_gap_explicit hS).trans ?_
  set s := muX P ^ 2 + muY P ^ 2 with hs
  have hr2 : 0 < rhoZ P ^ 2 := by positivity
  have hx2 : muX P ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (muX P)]
  have hy2 : muY P ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (muY P)]
  have hAB : devX P ^ 2 * devY P ^ 2 ≤ 4 * s ^ 2 := by
    have h1 : devX P ^ 2 + devY P ^ 2 ≤ 4 * s := by
      obtain ⟨r1, r2⟩ := abs_lt.1 hr1
      unfold devX devY
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + rhoZ P) (sq_nonneg (muX P + muY P)),
        mul_nonneg (by linarith : 0 ≤ 1 - rhoZ P) (sq_nonneg (muX P - muY P)),
        mul_nonneg (mul_nonneg (by linarith : 0 ≤ 1 + rhoZ P) (by linarith : 0 ≤ 1 - rhoZ P))
          (add_nonneg (sq_nonneg (muX P)) (sq_nonneg (muY P)))]
    nlinarith [sq_nonneg (devX P ^ 2 - devY P ^ 2), sq_nonneg (devX P), sq_nonneg (devY P)]
  have hd : 9 / 16 * rhoZ P ^ 2 ≤ (rhoZ P - muX P * muY P) ^ 2 := by
    have h1 : |muX P * muY P| ≤ |rhoZ P| / 4 := by
      rw [abs_mul]
      calc _ ≤ |rhoZ P| / 2 * (|rhoZ P| / 2) :=
            mul_le_mul hX hY (abs_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith
    have h2 := abs_sub_abs_le_abs_sub (rhoZ P) (muX P * muY P)
    have h3 : 3 / 4 * |rhoZ P| ≤ |rhoZ P - muX P * muY P| := by linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    rw [sq_abs, mul_pow, sq_abs] at h4; linarith
  have hf : 1 / (1 - muX P ^ 2) + 1 / (1 - muY P ^ 2) ≤ 8 / 3 := by
    have h1 : 1 / (1 - muX P ^ 2) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h2 : 1 / (1 - muY P ^ 2) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hlog : 0.6931 < log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hf0 : 0 ≤ 1 / (1 - muX P ^ 2) + 1 / (1 - muY P ^ 2) :=
    add_nonneg (div_nonneg zero_le_one (by linarith)) (div_nonneg zero_le_one (by linarith))
  have hden : 0.6931 * (1 - rhoZ P ^ 2) ^ 2 * (9 / 16 * rhoZ P ^ 2) ≤
      log 2 * (1 - rhoZ P ^ 2) ^ 2 * (rhoZ P - muX P * muY P) ^ 2 := by gcongr
  have hnum : 2 * devX P ^ 2 * devY P ^ 2 ≤ 8 * s ^ 2 := by linarith
  have hq0 : 0 < 0.6931 * (1 - rhoZ P ^ 2) ^ 2 * (9 / 16 * rhoZ P ^ 2) := by positivity
  calc _ ≤ 8 * s ^ 2 / (0.6931 * (1 - rhoZ P ^ 2) ^ 2 * (9 / 16 * rhoZ P ^ 2)) * (8 / 3) := by
        refine mul_le_mul (div_le_div₀ (by positivity) hnum hq0 hden) hf hf0 (by positivity)
    _ ≤ _ := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hq0 (by positivity)]
        have : 0 ≤ s ^ 2 * (rhoZ P ^ 2 * (1 - rhoZ P ^ 2) ^ 2) := by positivity
        nlinarith

end InfoTheory.PaperProofs.KornerMartonModuloSum
