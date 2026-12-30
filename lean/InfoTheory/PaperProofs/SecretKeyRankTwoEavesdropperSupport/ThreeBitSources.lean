import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.MainTheorem
import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.ThreeBit

/-!
# Corollary 3: all sources of three binary variables

Write `δ = det P_XY` and `d_z = det [P(x,y,z)]_{x,y}`. For binary `X, Y, Z` with `P_Z > 0` and `δ ≠ 0`:

* `S = 0` if and only if `δ (d₀ P(x,y,1) + d₁ P(x,y,0)) ≤ 0` for all `x, y`
  (`threeBits_zero_iff`; the direction "if" is `threeBits_zero_of_test` and assumes nothing);
* the intrinsic information vanishes if and only if `δ d₀ ≤ 0` and `δ d₁ ≤ 0`
  (`threeBits_intrinsic_zero_iff`).

If `δ = 0`, both quantities vanish (`threeBits_product`). Every law close to the source (15) has zero
capacity and positive intrinsic information (`threeBits_open`).
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap
open InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion (binaryEveSource)

/-- `d_z = det [P(x,y,z)]_{x,y}`. -/
def sliceDet (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (z : Fin 2) : ℝ :=
  P.pmf (0, 0, z) * P.pmf (1, 1, z) - P.pmf (0, 1, z) * P.pmf (1, 0, z)

/-- `δ = det P_XY`. -/
def pairDet (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) : ℝ :=
  pxy P (0, 0) * pxy P (1, 1) - pxy P (0, 1) * pxy P (1, 0)

/-- `D = P_Z(0) P(·,·,1) − P_Z(1) P(·,·,0)`. -/
def tbsD (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (x y : Fin 2) : ℝ :=
  pz P 0 * P.pmf (x, y, 1) - pz P 1 * P.pmf (x, y, 0)

/-- `t₀ = −1/P_Z(0)`, `t₁ = 1/P_Z(1)`. -/
noncomputable def tbsT (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (z : Fin 2) : ℝ :=
  if z = 0 then -1 / pz P 0 else 1 / pz P 1

variable {P : ProbDist (Fin 2 × Fin 2 × Fin 2)}

lemma tbs_pxy (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (x y : Fin 2) :
    pxy P (x, y) = P.pmf (x, y, 0) + P.pmf (x, y, 1) := Fin.sum_univ_two _

lemma tbs_pz (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (z : Fin 2) :
    pz P z = P.pmf (0, 0, z) + P.pmf (0, 1, z) + (P.pmf (1, 0, z) + P.pmf (1, 1, z)) := by
  rw [pz_eq_sum2]; simp only [Fin.sum_univ_two]

lemma tbs_mass (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) : pz P 0 + pz P 1 = 1 := by
  have := pz_sum P; rwa [Fin.sum_univ_two] at this

lemma tbs_posteriorLine (hz : ∀ z, 0 < pz P z) : PosteriorLine P (tbsD P) (tbsT P) := by
  have h0 := (hz 0).ne'
  have h1 := (hz 1).ne'
  have hs := tbs_mass P
  refine ⟨fun x y z => ?_, fun x y h => ?_, ?_, ?_⟩
  · rw [tbs_pxy]; unfold tbsD tbsT
    fin_cases z
    · show P.pmf (x, y, 0) = pz P 0 * (P.pmf (x, y, 0) + P.pmf (x, y, 1) +
        (if (0 : Fin 2) = 0 then -1 / pz P 0 else 1 / pz P 1) *
          (pz P 0 * P.pmf (x, y, 1) - pz P 1 * P.pmf (x, y, 0)))
      rw [if_pos rfl, mul_add, ← mul_assoc, mul_div_cancel₀ _ h0]
      linear_combination -P.pmf (x, y, 0) * hs
    · show P.pmf (x, y, 1) = pz P 1 * (P.pmf (x, y, 0) + P.pmf (x, y, 1) +
        (if (1 : Fin 2) = 0 then -1 / pz P 0 else 1 / pz P 1) *
          (pz P 0 * P.pmf (x, y, 1) - pz P 1 * P.pmf (x, y, 0)))
      rw [if_neg (by decide), mul_add, ← mul_assoc, mul_div_cancel₀ _ h1]
      linear_combination -P.pmf (x, y, 1) * hs
  · unfold tbsD; rw [pmf_zero_of_pxy P h, pmf_zero_of_pxy P h]; ring
  · unfold tbsD
    simp only [Fin.sum_univ_two, tbs_pz]; ring
  · rw [Fin.sum_univ_two]
    show pz P 0 * (-1 / pz P 0) + pz P 1 * (1 / pz P 1) = 0
    rw [mul_div_cancel₀ _ h0, mul_div_cancel₀ _ h1]; norm_num

/-! ## The algebra of two by two slices -/

/-- `L` with `D = a qᵀ + p bᵀ + L [[1,−1],[−1,1]]`. -/
def tbsL (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) : ℝ :=
  tbsD P 0 0 - aD (tbsD P) 0 * pY P 0 - pX P 0 * bD (tbsD P) 0

lemma tbs_aD_one (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) :
    aD (tbsD P) 1 = -aD (tbsD P) 0 := by
  unfold aD tbsD; simp only [Fin.sum_univ_two, tbs_pz]; ring

lemma tbs_bD_one (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) :
    bD (tbsD P) 1 = -bD (tbsD P) 0 := by
  unfold bD tbsD; simp only [Fin.sum_univ_two, tbs_pz]; ring

/-- The sign pattern `[[1,−1],[−1,1]]`. -/
def chk (x y : Fin 2) : ℝ := if x = y then 1 else -1

lemma tbs_aDbD (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (x y : Fin 2) :
    aD (tbsD P) x * bD (tbsD P) y = aD (tbsD P) 0 * bD (tbsD P) 0 * chk x y := by
  fin_cases x <;> fin_cases y <;> simp [chk, tbs_aD_one, tbs_bD_one]

lemma tbs_sum_eq (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) :
    P.pmf (1, 1, 1) = 1 - (P.pmf (0, 0, 0) + P.pmf (0, 1, 0) + P.pmf (1, 0, 0) + P.pmf (1, 1, 0) +
      P.pmf (0, 0, 1) + P.pmf (0, 1, 1) + P.pmf (1, 0, 1)) := by
  have := tbs_mass P; rw [tbs_pz, tbs_pz] at this; linarith

/-- `P_XY − p qᵀ = δ [[1,−1],[−1,1]]`. -/
lemma tbs_cov (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (x y : Fin 2) :
    pxy P (x, y) = pX P x * pY P y + pairDet P * chk x y := by
  have hs := tbs_sum_eq P
  unfold pX pY pairDet
  simp only [Fin.sum_univ_two, tbs_pxy]
  fin_cases x <;> fin_cases y <;> simp [chk] <;> rw [hs] <;> ring

/-- `D − a qᵀ − p bᵀ = L [[1,−1],[−1,1]]`. -/
lemma tbs_str (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (x y : Fin 2) :
    tbsD P x y = aD (tbsD P) x * pY P y + pX P x * bD (tbsD P) y + tbsL P * chk x y := by
  have hs := tbs_sum_eq P
  unfold tbsL aD bD pX pY tbsD
  simp only [Fin.sum_univ_two, tbs_pxy, tbs_pz]
  fin_cases x <;> fin_cases y <;> simp [chk] <;> rw [hs] <;> ring

lemma tbs_I1 (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) :
    sliceDet P 0 * pz P 1 + sliceDet P 1 * pz P 0 =
      pz P 0 * pz P 1 * pairDet P - aD (tbsD P) 0 * bD (tbsD P) 0 := by
  have hs := tbs_sum_eq P
  unfold sliceDet pairDet aD bD tbsD
  simp only [Fin.sum_univ_two, tbs_pxy, tbs_pz]
  rw [hs]; ring

lemma tbs_I2 (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) :
    sliceDet P 0 - sliceDet P 1 = pairDet P * (pz P 0 - pz P 1) - tbsL P := by
  have hs := tbs_sum_eq P
  unfold sliceDet pairDet tbsL aD bD pX pY tbsD
  simp only [Fin.sum_univ_two, tbs_pxy, tbs_pz]
  rw [hs]; ring

/-- **Key identity.** At a score `u = D_xy / P_xy`, the affine function `A` of Corollary 1 is, up to a
    factor of known sign, `−(d₀ P(x,y,1) + d₁ P(x,y,0))`. -/
lemma tbs_affine (hz : ∀ z, 0 < pz P z) {κ lam : ℝ}
    (hκ : κ * (aD (tbsD P) 0 * bD (tbsD P) 0) = pairDet P)
    (hlam : lam * (aD (tbsD P) 0 * bD (tbsD P) 0) = tbsL P) (s : Fin 2 × Fin 2)
    (hs : 0 < pxy P s) :
    affineTest κ lam (-1 / pz P 0) (1 / pz P 1) (uOf P (tbsD P) s) *
        (pz P 0 * pz P 1 * (aD (tbsD P) 0 * bD (tbsD P) 0) * pxy P s) =
      -(sliceDet P 0 * P.pmf (s.1, s.2, 1) + sliceDet P 1 * P.pmf (s.1, s.2, 0)) := by
  have h0 := (hz 0).ne'
  have h1 := (hz 1).ne'
  have hm := tbs_mass P
  have I1 := tbs_I1 P
  have I2 := tbs_I2 P
  have hp : pxy P s = P.pmf (s.1, s.2, 0) + P.pmf (s.1, s.2, 1) := tbs_pxy P s.1 s.2
  have hD : tbsD P s.1 s.2 = pz P 0 * P.pmf (s.1, s.2, 1) - pz P 1 * P.pmf (s.1, s.2, 0) := rfl
  set AB := aD (tbsD P) 0 * bD (tbsD P) 0
  have e : affineTest κ lam (-1 / pz P 0) (1 / pz P 1) (uOf P (tbsD P) s) *
      (pz P 0 * pz P 1 * AB * pxy P s) =
      (1 - κ * (pz P 0 * pz P 1)) * AB * pxy P s +
        (lam - κ * (pz P 0 - pz P 1)) * AB * tbsD P s.1 s.2 := by
    unfold affineTest uOf
    have := hs.ne'
    field_simp
    ring
  rw [e, hp, hD]
  linear_combination
    (-(pz P 0 * pz P 1) * (P.pmf (s.1, s.2, 0) + P.pmf (s.1, s.2, 1)) - (pz P 0 - pz P 1) *
      (pz P 0 * P.pmf (s.1, s.2, 1) - pz P 1 * P.pmf (s.1, s.2, 0))) * hκ +
    (pz P 0 * P.pmf (s.1, s.2, 1) - pz P 1 * P.pmf (s.1, s.2, 0)) * hlam +
    (P.pmf (s.1, s.2, 0) + P.pmf (s.1, s.2, 1)) * I1 +
    (pz P 0 * P.pmf (s.1, s.2, 1) - pz P 1 * P.pmf (s.1, s.2, 0)) * I2 -
    (sliceDet P 0 * P.pmf (s.1, s.2, 1) + sliceDet P 1 * P.pmf (s.1, s.2, 0)) * hm

lemma tbs_dep (hd : pairDet P ≠ 0) : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y := by
  intro h
  have := tbs_cov P 0 0
  rw [h 0 0] at this
  simp [chk] at this
  exact hd this

/-- The test in closed form is equivalent to condition (iii) of Theorem 1. -/
theorem threeBits_test_iff (hz : ∀ z, 0 < pz P z) (hd : pairDet P ≠ 0) :
    (∃ κ lam : ℝ, RankTwoTest P (tbsD P) (tbsT P) κ lam) ↔
      ∀ x y, pairDet P * (sliceDet P 0 * P.pmf (x, y, 1) + sliceDet P 1 * P.pmf (x, y, 0)) ≤ 0 := by
  classical
  have h0 := hz 0
  have h1 := hz 1
  have hL := tbs_posteriorLine hz
  have hdep := tbs_dep hd
  -- extreme scores
  let U : Finset ℝ := (Finset.univ.filter fun s => 0 < pxy P s).image (uOf P (tbsD P))
  have hU : (U : Set ℝ) = uOf P (tbsD P) '' {s | 0 < pxy P s} := by
    ext v; simp [U]
  have hne : U.Nonempty := by
    obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset (Fin 2 × Fin 2)), 0 < pxy P s :=
      Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (by simp [pxy_sum])
    exact ⟨_, Finset.mem_image.2 ⟨s, by simp [hs], rfl⟩⟩
  have hmin : IsLeast (uOf P (tbsD P) '' {s | 0 < pxy P s}) (U.min' hne) := by
    rw [← hU]; exact U.isLeast_min' hne
  have hmax : IsGreatest (uOf P (tbsD P) '' {s | 0 < pxy P s}) (U.max' hne) := by
    rw [← hU]; exact U.isGreatest_max' hne
  have ht : ∀ z, 0 < pz P z → tbsT P z = -1 / pz P 0 ∨ tbsT P z = 1 / pz P 1 := by
    intro z _
    fin_cases z
    · left; rfl
    · right; rfl
  rw [two_values_test_iff hL hdep (div_neg_of_neg_of_pos (by norm_num) h0) (one_div_pos.2 h1) ht
    hmin hmax]
  set AB := aD (tbsD P) 0 * bD (tbsD P) 0 with hAB
  have hmm := mul_pos h0 h1
  constructor
  · rintro ⟨κ, lam, hκ, hP, hD, hA0, hA1⟩ x y
    have e1 : κ * AB = pairDet P := by
      have a := hP 0 0
      have b := tbs_cov P 0 0
      simp [chk] at b
      rw [hAB]; linarith
    have e2 : lam * AB = tbsL P := by
      have a := hD 0 0
      rw [hAB]; unfold tbsL; linarith
    rcases (pxy_nonneg P (x, y)).eq_or_lt with h | h
    · rw [pmf_zero_of_pxy P h.symm, pmf_zero_of_pxy P h.symm]; simp
    · have key := tbs_affine hz e1 e2 (x, y) h
      have hA : 0 ≤ affineTest κ lam (-1 / pz P 0) (1 / pz P 1) (uOf P (tbsD P) (x, y)) := by
        have b1 := hmin.2 ⟨(x, y), h, rfl⟩
        have b2 := hmax.2 ⟨(x, y), h, rfl⟩
        unfold affineTest at hA0 hA1 ⊢
        rcases le_total 0 (-(-1 / pz P 0 * (1 / pz P 1)) * lam -
          κ * (-1 / pz P 0 + 1 / pz P 1)) with g | g
        · linarith [mul_le_mul_of_nonneg_left b1 g]
        · linarith [mul_le_mul_of_nonpos_left b2 g]
      have hAB0 : AB ≠ 0 := fun h => hd (by rw [← e1, h, mul_zero])
      have : pairDet P * (sliceDet P 0 * P.pmf (x, y, 1) + sliceDet P 1 * P.pmf (x, y, 0)) =
          -(affineTest κ lam (-1 / pz P 0) (1 / pz P 1) (uOf P (tbsD P) (x, y)) *
            (κ * (pz P 0 * pz P 1) * AB ^ 2 * pxy P (x, y))) := by
        rw [← e1]; linear_combination (κ * AB) * key
      rw [this, neg_nonpos]
      positivity
  · intro hT
    -- summing the four inequalities gives `δ AB > 0`
    have hsum : pairDet P * (sliceDet P 0 * pz P 1 + sliceDet P 1 * pz P 0) ≤ 0 := by
      rw [tbs_pz P 0, tbs_pz P 1]
      linarith [hT 0 0, hT 0 1, hT 1 0, hT 1 1]
    rw [tbs_I1] at hsum
    have hpos : 0 < pairDet P * AB := by
      have h2 : 0 < pairDet P * pairDet P := mul_self_pos.2 hd
      have h3 := mul_pos hmm h2
      linarith
    have hAB0 : AB ≠ 0 := right_ne_zero_of_mul hpos.ne'
    have e1 : pairDet P / AB * AB = pairDet P := div_mul_cancel₀ _ hAB0
    have e2 : tbsL P / AB * AB = tbsL P := div_mul_cancel₀ _ hAB0
    have hA : ∀ s, 0 < pxy P s →
        0 ≤ affineTest (pairDet P / AB) (tbsL P / AB) (-1 / pz P 0) (1 / pz P 1)
          (uOf P (tbsD P) s) := by
      intro s hs
      have key := tbs_affine hz e1 e2 s hs
      have hT' := hT s.1 s.2
      have hq : 0 < pz P 0 * pz P 1 * (pairDet P * AB) * pxy P s :=
        mul_pos (mul_pos hmm hpos) hs
      refine (mul_nonneg_iff_of_pos_right hq).1 ?_
      have : affineTest (pairDet P / AB) (tbsL P / AB) (-1 / pz P 0) (1 / pz P 1)
          (uOf P (tbsD P) s) * (pz P 0 * pz P 1 * (pairDet P * AB) * pxy P s) =
          -(pairDet P * (sliceDet P 0 * P.pmf (s.1, s.2, 1) +
            sliceDet P 1 * P.pmf (s.1, s.2, 0))) := by
        linear_combination pairDet P * key
      rw [this]; linarith
    refine ⟨pairDet P / AB, tbsL P / AB, ?_, fun x y => ?_, fun x y => ?_, ?_, ?_⟩
    · have : pairDet P / AB = pairDet P * AB / AB ^ 2 := by field_simp
      rw [this]; positivity
    · rw [mul_assoc, tbs_aDbD, ← hAB, ← mul_assoc, e1]; exact tbs_cov P x y
    · rw [mul_assoc (tbsL P / AB), tbs_aDbD, ← hAB, ← mul_assoc, e2]; exact tbs_str P x y
    · obtain ⟨⟨s, hs, e⟩, -⟩ := hmin
      rw [← e]; exact hA s hs
    · obtain ⟨⟨s, hs, e⟩, -⟩ := hmax
      rw [← e]; exact hA s hs

/-- **Corollary 3 (a), sufficiency.** No assumed input. -/
theorem threeBits_zero_of_test (hz : ∀ z, 0 < pz P z) (hd : pairDet P ≠ 0)
    (hT : ∀ x y, pairDet P *
      (sliceDet P 0 * P.pmf (x, y, 1) + sliceDet P 1 * P.pmf (x, y, 0)) ≤ 0) :
    secretKeyCapacity P = 0 := by
  obtain ⟨κ, lam, h⟩ := (threeBits_test_iff hz hd).2 hT
  exact secretKeyCapacity_eq_zero_of_test h

/-- **Corollary 3 (a).** -/
theorem threeBits_zero_iff (L : NecessityInputs) (hz : ∀ z, 0 < pz P z) (hd : pairDet P ≠ 0) :
    secretKeyCapacity P = 0 ↔ ∀ x y, pairDet P *
      (sliceDet P 0 * P.pmf (x, y, 1) + sliceDet P 1 * P.pmf (x, y, 0)) ≤ 0 :=
  (zero_iff_test L (tbs_posteriorLine hz) (tbs_dep hd)).trans (threeBits_test_iff hz hd)

/-! ## Intrinsic information -/

/-- The law of `(X, Y, Z̄)` when `Z̄` is produced from `Z` by `W`. -/
def degLaw (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) {k : ℕ} (W : DMC (Fin 2) (Fin k)) :
    ProbDist (Fin 2 × Fin 2 × Fin k) where
  pmf w := ∑ z, P.pmf (w.1, w.2.1, z) * W.trans z w.2.2
  nonneg w := Finset.sum_nonneg fun z _ => mul_nonneg (P.nonneg _) (W.nonneg _ _)
  sum_one := by
    have h := P.sum_one
    simp only [Fintype.sum_prod_type] at h ⊢
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [← Finset.mul_sum, W.sum_one, mul_one]

lemma intrinsic_nonneg (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) : 0 ≤ intrinsicInfo P := by
  unfold intrinsicInfo
  refine Real.sInf_nonneg ?_
  rintro r ⟨k, W, hr⟩
  dsimp only at hr
  rw [hr]; exact condMutualInfo_nonneg _

lemma intrinsic_le (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) {k : ℕ} (W : DMC (Fin 2) (Fin k)) :
    intrinsicInfo P ≤ condMutualInfo (degLaw P W) := by
  unfold intrinsicInfo
  refine csInf_le ⟨0, ?_⟩ (by exact ⟨k, W, rfl⟩)
  rintro r ⟨k', W', hr⟩
  dsimp only at hr
  rw [hr]; exact condMutualInfo_nonneg _

lemma le_intrinsic (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) {c : ℝ}
    (h : ∀ (k : ℕ) (W : DMC (Fin 2) (Fin k)), c ≤ condMutualInfo (degLaw P W)) :
    c ≤ intrinsicInfo P := by
  unfold intrinsicInfo
  refine le_csInf ?_ ?_
  · let constant : DMC (Fin 2) (Fin 1) :=
      ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
    exact ⟨_, 1, constant, rfl⟩
  · rintro r ⟨k, W, hr⟩
    dsimp only at hr
    rw [hr]; exact h k W

/-- `g(r) = det(P_XY + r D)`. -/
def gdet (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) (r : ℝ) : ℝ :=
  (pxy P (0, 0) + r * tbsD P 0 0) * (pxy P (1, 1) + r * tbsD P 1 1) -
    (pxy P (0, 1) + r * tbsD P 0 1) * (pxy P (1, 0) + r * tbsD P 1 0)

lemma gdet_zero (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) : gdet P 0 = pairDet P := by
  unfold gdet pairDet; ring

lemma gdet_continuous (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) : Continuous (gdet P) := by
  unfold gdet; fun_prop

/-- `g(t_z) = det P_{XY|Z=z}`. -/
lemma gdet_tbsT (hz : ∀ z, 0 < pz P z) (z : Fin 2) :
    gdet P (tbsT P z) = sliceDet P z / pz P z ^ 2 := by
  have hl := (tbs_posteriorLine hz).line
  have h0 := (hz z).ne'
  rw [eq_div_iff (pow_ne_zero 2 h0)]
  unfold gdet sliceDet
  rw [hl 0 0 z, hl 0 1 z, hl 1 0 z, hl 1 1 z]; ring

/-- If `g(r) = 0`, then `P_XY + r D` is the product of its marginals. -/
lemma gdet_product (P : ProbDist (Fin 2 × Fin 2 × Fin 2)) {r : ℝ} (h : gdet P r = 0) :
    let N : Fin 2 → Fin 2 → ℝ := fun x y => pxy P (x, y) + r * tbsD P x y
    (∑ x, ∑ y, N x y = 1) ∧ ∀ x y, (∑ y', N x y') * (∑ x', N x' y) = N x y := by
  intro N
  have hm : N 0 0 + N 0 1 + (N 1 0 + N 1 1) = 1 := by
    have h1 := pxy_sum2 P
    have h2 : ∑ x, ∑ y, tbsD P x y = 0 := by
      unfold tbsD; simp only [Fin.sum_univ_two, tbs_pz]; ring
    simp only [Fin.sum_univ_two] at h1 h2
    show pxy P (0, 0) + r * tbsD P 0 0 + (pxy P (0, 1) + r * tbsD P 0 1) +
      (pxy P (1, 0) + r * tbsD P 1 0 + (pxy P (1, 1) + r * tbsD P 1 1)) = 1
    linear_combination h1 + r * h2
  have hg : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 0 := h
  refine ⟨by simp only [Fin.sum_univ_two]; exact hm, fun x y => ?_⟩
  simp only [Fin.sum_univ_two]
  fin_cases x <;> fin_cases y
  · show (N 0 0 + N 0 1) * (N 0 0 + N 1 0) = N 0 0
    linear_combination N 0 0 * hm - hg
  · show (N 0 0 + N 0 1) * (N 0 1 + N 1 1) = N 0 1
    linear_combination N 0 1 * hm + hg
  · show (N 1 0 + N 1 1) * (N 0 0 + N 1 0) = N 1 0
    linear_combination N 1 0 * hm + hg
  · show (N 1 0 + N 1 1) * (N 0 1 + N 1 1) = N 1 1
    linear_combination N 1 1 * hm - hg

lemma root_between {f : ℝ → ℝ} (hf : Continuous f) {u v : ℝ} (h0 : f 0 ≠ 0)
    (hu : f 0 * f u ≤ 0) (hv : f 0 * f v ≤ 0) (hu0 : u < 0) (hv0 : 0 < v) :
    (∃ r, u ≤ r ∧ r < 0 ∧ f r = 0) ∧ ∃ r, 0 < r ∧ r ≤ v ∧ f r = 0 := by
  let F : ℝ → ℝ := fun r => f 0 * f r
  have hF : Continuous F := continuous_const.mul hf
  have hF0 : 0 < F 0 := mul_self_pos.2 h0
  have hz : ∀ r, F r = 0 → f r = 0 := fun r h => (mul_eq_zero.1 h).resolve_left h0
  constructor
  · obtain ⟨r, hr, e⟩ := intermediate_value_Icc hu0.le hF.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (F u) (F 0) from ⟨hu, hF0.le⟩)
    exact ⟨r, hr.1, lt_of_le_of_ne hr.2 fun h => by rw [h] at e; exact hF0.ne' e, hz r e⟩
  · obtain ⟨r, hr, e⟩ := intermediate_value_Icc' hv0.le hF.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (F v) (F 0) from ⟨hv, hF0.le⟩)
    exact ⟨r, lt_of_le_of_ne hr.1 fun h => by rw [← h] at e; exact hF0.ne' e, hr.2, hz r e⟩

/-- **Corollary 3 (b), sufficiency.** Sign changes in both slices give a decoupling degradation. -/
theorem threeBits_intrinsic_eq_zero (hz : ∀ z, 0 < pz P z) (hd : pairDet P ≠ 0)
    (h : ∀ z, pairDet P * sliceDet P z ≤ 0) : intrinsicInfo P = 0 := by
  have h0 := hz 0
  have h1 := hz 1
  have hm := tbs_mass P
  have hg : ∀ z, gdet P 0 * gdet P (tbsT P z) ≤ 0 := by
    intro z
    rw [gdet_zero, gdet_tbsT hz, ← mul_div_assoc]
    exact div_nonpos_of_nonpos_of_nonneg (h z) (sq_nonneg _)
  obtain ⟨⟨r, hr1, hr2, hr⟩, ⟨r', hr1', hr2', hr'⟩⟩ := root_between (gdet_continuous P)
    (by rw [gdet_zero]; exact hd) (hg 0) (hg 1)
    (show -1 / pz P 0 < 0 from div_neg_of_neg_of_pos (by norm_num) h0)
    (show 0 < 1 / pz P 1 from one_div_pos.2 h1)
  have b1 : 0 ≤ 1 + pz P 0 * r := by
    have := mul_le_mul_of_nonneg_left (show -1 / pz P 0 ≤ r from hr1) h0.le
    rw [mul_div_cancel₀ _ h0.ne'] at this; linarith
  have b2 : 0 ≤ 1 - pz P 1 * r' := by
    have := mul_le_mul_of_nonneg_left (show r' ≤ 1 / pz P 1 from hr2') h1.le
    rw [mul_div_cancel₀ _ h1.ne'] at this; linarith
  have b3 : 0 ≤ 1 - pz P 1 * r := by nlinarith
  have b4 : 0 ≤ 1 + pz P 0 * r' := by nlinarith
  have hrr : 0 < r' - r := by linarith
  -- output law and output values
  let ρ : Fin 2 → ℝ := ![r, r']
  let π : Fin 2 → ℝ := ![r' / (r' - r), -r / (r' - r)]
  have hπ : ∀ j, 0 < π j := by
    intro j; fin_cases j
    · exact div_pos hr1' hrr
    · exact div_pos (by linarith) hrr
  have hπ1 : π 0 + π 1 = 1 := by
    show r' / (r' - r) + -r / (r' - r) = 1
    rw [← add_div]; exact div_self (by linarith : r' + -r ≠ 0) |> fun h => by
      rw [show r' + -r = r' - r by ring] at h ⊢; exact h
  have hπ2 : π 0 * r + π 1 * r' = 0 := by
    show r' / (r' - r) * r + -r / (r' - r) * r' = 0
    ring
  have hρ : ∀ j, gdet P (ρ j) = 0 := by
    intro j; fin_cases j
    · exact hr
    · exact hr'
  let c : Fin 2 → ℝ := ![-pz P 1, pz P 0]
  let W : DMC (Fin 2) (Fin 2) :=
    { trans := fun z j => π j * (1 + c z * ρ j)
      nonneg := fun z j => by
        refine mul_nonneg (hπ j).le ?_
        fin_cases z <;> fin_cases j
        · show 0 ≤ 1 + -pz P 1 * r; linarith
        · show 0 ≤ 1 + -pz P 1 * r'; linarith
        · show 0 ≤ 1 + pz P 0 * r; linarith
        · show 0 ≤ 1 + pz P 0 * r'; linarith
      sum_one := fun z => by
        rw [Fin.sum_univ_two]
        show π 0 * (1 + c z * r) + π 1 * (1 + c z * r') = 1
        linear_combination hπ1 + c z * hπ2 }
  have hslice : ∀ x y j, (degLaw P W).pmf (x, y, j) =
      π j * (pxy P (x, y) + ρ j * tbsD P x y) := by
    intro x y j
    show ∑ z, P.pmf (x, y, z) * (π j * (1 + c z * ρ j)) = _
    rw [Fin.sum_univ_two, tbs_pxy]
    show P.pmf (x, y, 0) * (π j * (1 + -pz P 1 * ρ j)) +
      P.pmf (x, y, 1) * (π j * (1 + pz P 0 * ρ j)) = _
    unfold tbsD; ring
  have hcmi : condMutualInfo (degLaw P W) = 0 := by
    rw [condMutualInfo_eq_zero_iff]
    refine Known.Operational.probDist_eq_of_pmf fun ⟨x, y, j⟩ => ?_
    rw [ivsk_condIndep_pmf]
    simp only [hslice, ← Finset.mul_sum]
    obtain ⟨k1, k2⟩ := gdet_product P (hρ j)
    rw [k1, mul_one]
    unfold ivskCI
    rw [if_neg (hπ j).ne', eq_div_iff (hπ j).ne']
    have k := k2 x y
    dsimp only at k
    linear_combination -(π j) ^ 2 * k
  exact le_antisymm (hcmi ▸ intrinsic_le P W) (intrinsic_nonneg P)

/-! ### Positive intrinsic information -/

lemma minorant_neg {h0 h1 c lo hi : ℝ} (h00 : 0 < h0) (hc : c < 0) (hlo : lo < 0)
    (hl : 0 < h0 + h1 * lo + c * lo ^ 2) :
    ∃ α β : ℝ, 0 < α ∧ ∀ r, lo ≤ r → α + β * r ≤ |h0 + h1 * r + c * r ^ 2| := by
  obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ : ℝ, 0 < ρ ∧ 0 < h0 + h1 * ρ + c * ρ ^ 2 := by
    have hcont : Continuous fun ρ : ℝ => h0 + h1 * ρ + c * ρ ^ 2 := by fun_prop
    have e1 : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < h0 + h1 * ρ + c * ρ ^ 2 :=
      ((hcont.tendsto' 0 h0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_const_lt h00
    obtain ⟨ρ, h1, h2⟩ := (e1.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h2, h1⟩
  set H := h0 + h1 * lo + c * lo ^ 2
  have hd : 0 < ρ - lo := by linarith
  refine ⟨H / (ρ - lo) * ρ, -(H / (ρ - lo)), by positivity, fun r hr => ?_⟩
  rcases le_total r ρ with h | h
  · refine le_trans ?_ (le_abs_self _)
    have hq : 0 ≤ (r - lo) * (ρ - r) := mul_nonneg (by linarith) (by linarith)
    have key : (h0 + h1 * r + c * r ^ 2) * (ρ - lo) = H * (ρ - r) +
        (h0 + h1 * ρ + c * ρ ^ 2) * (r - lo) - c * ((r - lo) * (ρ - r)) * (ρ - lo) := by
      simp only [H]; ring
    have e : H / (ρ - lo) * ρ + -(H / (ρ - lo)) * r = H * (ρ - r) / (ρ - lo) := by ring
    rw [e, div_le_iff₀ hd, key]
    have q1 : 0 ≤ (h0 + h1 * ρ + c * ρ ^ 2) * (r - lo) := mul_nonneg hρ1.le (by linarith)
    have q2 : 0 ≤ -c * ((r - lo) * (ρ - r)) * (ρ - lo) :=
      mul_nonneg (mul_nonneg (by linarith) hq) hd.le
    linarith
  · refine le_trans ?_ (abs_nonneg _)
    have : 0 ≤ H / (ρ - lo) * (r - ρ) := mul_nonneg (div_pos hl hd).le (by linarith)
    linarith

/-- An affine minorant of `|h|` on `[lo, hi]` that is positive at `0`. -/
lemma minorant {h0 h1 c lo hi : ℝ} (h00 : 0 < h0) (hlo : lo < 0) (hhi : 0 < hi)
    (hl : 0 < h0 + h1 * lo + c * lo ^ 2 ∨ 0 < h0 + h1 * hi + c * hi ^ 2) :
    ∃ α β : ℝ, 0 < α ∧ ∀ r, lo ≤ r → r ≤ hi → α + β * r ≤ |h0 + h1 * r + c * r ^ 2| := by
  rcases le_or_gt 0 c with hc | hc
  · refine ⟨h0, h1, h00, fun r _ _ => le_trans ?_ (le_abs_self _)⟩
    have := mul_nonneg hc (sq_nonneg r); linarith
  · rcases hl with hl | hl
    · obtain ⟨α, β, h1, h2⟩ := minorant_neg (hi := hi) h00 hc hlo hl
      exact ⟨α, β, h1, fun r hr _ => h2 r hr⟩
    · obtain ⟨α, β, k1, k2⟩ := minorant_neg (h1 := -h1) (hi := -lo) h00 hc
        (show -hi < 0 by linarith) (by rw [neg_mul_neg, neg_sq]; exact hl)
      refine ⟨α, -β, k1, fun r _ hr => ?_⟩
      have := k2 (-r) (by linarith)
      rw [neg_mul_neg, neg_sq] at this
      linarith

/-- `ℓ₁` distance of a `2 × 2` slice of mass `m` from its conditional product: `4 |det| / m`. -/
lemma slice_l1 (a b c d m : ℝ) (hm : 0 < m) (hmass : a + b + (c + d) = m) :
    |a - ivskCI m (a + b) (a + c)| + |b - ivskCI m (a + b) (b + d)| +
        (|c - ivskCI m (c + d) (a + c)| + |d - ivskCI m (c + d) (b + d)|) =
      4 * |a * d - b * c| / m := by
  simp only [ivskCI, hm.ne', ite_false]
  have ha : a - (a + b) * (a + c) / m = (a * d - b * c) / m := by
    field_simp; linear_combination -a * hmass
  have hb : b - (a + b) * (b + d) / m = -((a * d - b * c) / m) := by
    field_simp; linear_combination -b * hmass
  have hc : c - (c + d) * (a + c) / m = -((a * d - b * c) / m) := by
    field_simp; linear_combination -c * hmass
  have hd : d - (c + d) * (b + d) / m = (a * d - b * c) / m := by
    field_simp; linear_combination -d * hmass
  simp only [ha, hb, hc, hd, abs_neg, abs_div, abs_of_pos hm]
  ring

/-- **Corollary 3 (b), necessity.** If the correlation keeps its sign in one slice, the intrinsic
    information is positive. -/
theorem threeBits_intrinsic_pos (hz : ∀ z, 0 < pz P z) (hd : pairDet P ≠ 0) {z₀ : Fin 2}
    (h : 0 < pairDet P * sliceDet P z₀) : 0 < intrinsicInfo P := by
  have h0 := hz 0
  have h1 := hz 1
  have hm := tbs_mass P
  -- the quadratic `σ g`
  set M := pxy P (0, 0) * tbsD P 1 1 + tbsD P 0 0 * pxy P (1, 1) -
    (pxy P (0, 1) * tbsD P 1 0 + tbsD P 0 1 * pxy P (1, 0)) with hM
  set C := tbsD P 0 0 * tbsD P 1 1 - tbsD P 0 1 * tbsD P 1 0 with hC
  have hquad : ∀ r, gdet P r = pairDet P + M * r + C * r ^ 2 := by
    intro r; unfold gdet pairDet; rw [hM, hC]; ring
  have hgz : 0 < pairDet P * gdet P (tbsT P z₀) := by
    rw [gdet_tbsT hz, ← mul_div_assoc]; exact div_pos h (pow_pos (hz _) 2)
  have hTlo : -1 / pz P 0 < 0 := div_neg_of_neg_of_pos (by norm_num) h0
  have hThi : 0 < 1 / pz P 1 := one_div_pos.2 h1
  have hT01 : tbsT P z₀ = -1 / pz P 0 ∨ tbsT P z₀ = 1 / pz P 1 := by
    fin_cases z₀
    · left; rfl
    · right; rfl
  obtain ⟨α, β, hα, hmin⟩ : ∃ α β : ℝ, 0 < α ∧
      ∀ r, -1 / pz P 0 ≤ r → r ≤ 1 / pz P 1 → α + β * r ≤ |gdet P r| := by
    rcases lt_or_gt_of_ne hd with hs | hs
    · have hg : gdet P (tbsT P z₀) < 0 := by
        by_contra hc; push Not at hc
        exact absurd hgz (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hs.le hc))
      obtain ⟨α, β, k1, k2⟩ := minorant (h0 := -pairDet P) (h1 := -M) (c := -C)
        (by linarith) hTlo hThi (by
          rcases hT01 with e | e <;> rw [e, hquad] at hg
          · left; linarith
          · right; linarith)
      refine ⟨α, β, k1, fun r a b => (k2 r a b).trans (le_of_eq ?_)⟩
      rw [hquad, ← abs_neg]; congr 1; ring
    · have hg : 0 < gdet P (tbsT P z₀) := (mul_pos_iff_of_pos_left hs).1 hgz
      obtain ⟨α, β, k1, k2⟩ := minorant (h0 := pairDet P) (h1 := M) (c := C)
        hs hTlo hThi (by
          rcases hT01 with e | e <;> rw [e, hquad] at hg
          · left; exact hg
          · right; exact hg)
      exact ⟨α, β, k1, fun r a b => by rw [hquad]; exact k2 r a b⟩
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine lt_of_lt_of_le (show 0 < 2 * (2 * α) ^ 2 / Real.log 2 by positivity) ?_
  refine le_intrinsic P fun k W => ?_
  -- total variation bound
  set Q := degLaw P W with hQ
  let m : Fin k → ℝ := fun j => pz P 0 * W.trans 0 j + pz P 1 * W.trans 1 j
  let R : Fin k → ℝ := fun j => W.trans 1 j - W.trans 0 j
  have hmsum : ∑ j, m j = 1 := by
    simp only [m, Finset.sum_add_distrib, ← Finset.mul_sum, W.sum_one, mul_one, hm]
  have hRsum : ∑ j, R j = 0 := by
    simp only [R, Finset.sum_sub_distrib, W.sum_one, sub_self]
  have hslice : ∀ x y j, Q.pmf (x, y, j) = m j * pxy P (x, y) + R j * tbsD P x y := by
    intro x y j
    show ∑ z, P.pmf (x, y, z) * W.trans z j = _
    rw [Fin.sum_univ_two, tbs_pxy]
    simp only [m, R, tbsD]
    linear_combination -(P.pmf (x, y, 0) * W.trans 0 j + P.pmf (x, y, 1) * W.trans 1 j) * hm
  have hbound : ∀ j, 4 * (α * m j + β * R j) ≤
      ∑ x : Fin 2, ∑ y : Fin 2, |Q.pmf (x, y, j) - (condIndepDist Q).pmf (x, y, j)| := by
    intro j
    have w0 := W.nonneg 0 j
    have w1 := W.nonneg 1 j
    have hm0 : 0 ≤ m j := add_nonneg (mul_nonneg h0.le w0) (mul_nonneg h1.le w1)
    rcases hm0.eq_or_lt with hmz | hmpos
    · have a0 : pz P 0 * W.trans 0 j = 0 := by
        have := mul_nonneg h0.le w0; have := mul_nonneg h1.le w1
        have : pz P 0 * W.trans 0 j + pz P 1 * W.trans 1 j = 0 := hmz.symm
        linarith
      have a1 : pz P 1 * W.trans 1 j = 0 := by
        have : pz P 0 * W.trans 0 j + pz P 1 * W.trans 1 j = 0 := hmz.symm
        linarith
      have z0 := (mul_eq_zero.1 a0).resolve_left h0.ne'
      have z1 := (mul_eq_zero.1 a1).resolve_left h1.ne'
      have hR0 : R j = 0 := by simp only [R, z0, z1, sub_self]
      rw [← hmz, hR0]
      simp only [mul_zero, add_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    · have hsumN : Q.pmf (0, 0, j) + Q.pmf (0, 1, j) + (Q.pmf (1, 0, j) + Q.pmf (1, 1, j)) =
          m j := by
        have k1 := pxy_sum2 P
        have k2 := (tbs_posteriorLine hz).sumD
        simp only [Fin.sum_univ_two] at k1 k2
        simp only [hslice]
        linear_combination m j * k1 + R j * k2
      have hdet : Q.pmf (0, 0, j) * Q.pmf (1, 1, j) - Q.pmf (0, 1, j) * Q.pmf (1, 0, j) =
          m j ^ 2 * gdet P (R j / m j) := by
        simp only [hslice]; unfold gdet; field_simp
      simp only [ivsk_condIndep_pmf, Fin.sum_univ_two]
      rw [hsumN, slice_l1 _ _ _ _ _ hmpos hsumN, hdet, abs_mul, abs_of_nonneg (sq_nonneg _)]
      have r1 : -1 / pz P 0 ≤ R j / m j := by
        rw [div_le_div_iff₀ h0 hmpos]
        simp only [m, R]
        nlinarith [mul_nonneg h1.le w1, mul_nonneg h0.le w1]
      have r2 : R j / m j ≤ 1 / pz P 1 := by
        rw [div_le_div_iff₀ hmpos h1]
        simp only [m, R]
        nlinarith [mul_nonneg h1.le w0, mul_nonneg h0.le w0]
      have hb := mul_le_mul_of_nonneg_left (hmin _ r1 r2) hmpos.le
      have e1 : m j * (α + β * (R j / m j)) = α * m j + β * R j := by field_simp
      have e2 : 4 * (m j ^ 2 * |gdet P (R j / m j)|) / m j = 4 * (m j * |gdet P (R j / m j)|) := by
        field_simp
      rw [e1] at hb
      rw [e2]; linarith
  have htv : 2 * α ≤ tvDistance Q (condIndepDist Q) := by
    have htotal := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hbound j)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hmsum, hRsum,
      mul_one, mul_zero, add_zero] at htotal
    unfold tvDistance
    simp only [Fintype.sum_prod_type]
    have reorder (f : Fin 2 → Fin 2 → Fin k → ℝ) :
        (∑ x, ∑ y, ∑ j, f x y j) = ∑ j, ∑ x, ∑ y, f x y j := by
      calc _ = ∑ x, ∑ j, ∑ y, f x y j := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [reorder]; linarith
  rw [condMutualInfo_eq_klDivergence, div_le_iff₀ hl]
  have hp := pinsker_inequality Q _ (absCont_condIndepDist Q)
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * α) htv 2
  linarith

/-- **Corollary 3 (b).** -/
theorem threeBits_intrinsic_zero_iff (hz : ∀ z, 0 < pz P z) (hd : pairDet P ≠ 0) :
    intrinsicInfo P = 0 ↔ ∀ z, pairDet P * sliceDet P z ≤ 0 := by
  refine ⟨fun h z => ?_, threeBits_intrinsic_eq_zero hz hd⟩
  by_contra hc; push Not at hc
  exact (threeBits_intrinsic_pos hz hd hc).ne' h

/-- If `P_XY` is a product, both the capacity and the intrinsic information vanish. -/
theorem threeBits_product (hd : pairDet P = 0) :
    secretKeyCapacity P = 0 ∧ intrinsicInfo P = 0 := by
  have hind : ∀ x y, pxy P (x, y) = pX P x * pY P y := fun x y => by
    rw [tbs_cov P x y, hd]; ring
  constructor
  · obtain ⟨V, hV⟩ := certificate_of_product hind
    exact secretKeyCapacity_eq_zero_of_certificate P V hV
  · let W : DMC (Fin 2) (Fin 1) := ⟨fun _ _ => 1, fun _ _ => zero_le_one, fun _ => by simp⟩
    refine le_antisymm (le_trans (intrinsic_le P W) (le_of_eq ?_)) (intrinsic_nonneg P)
    rw [condMutualInfo_eq_zero_iff]
    refine Known.Operational.probDist_eq_of_pmf fun ⟨x, y, j⟩ => ?_
    have hs : ∀ x y, (degLaw P W).pmf (x, y, j) = pxy P (x, y) := by
      intro x y
      show ∑ z, P.pmf (x, y, z) * 1 = _
      simp only [mul_one]; rfl
    rw [ivsk_condIndep_pmf]
    simp only [hs]
    rw [pxy_sum2]
    unfold ivskCI
    rw [if_neg one_ne_zero, div_one]
    exact hind x y

/-- **Corollary 3 (c), equivalence.** Bound information in closed form. -/
theorem threeBits_bound_iff (L : NecessityInputs) (hz : ∀ z, 0 < pz P z) (hd : pairDet P ≠ 0) :
    (secretKeyCapacity P = 0 ∧ 0 < intrinsicInfo P) ↔
      (∀ x y, pairDet P * (sliceDet P 0 * P.pmf (x, y, 1) + sliceDet P 1 * P.pmf (x, y, 0)) ≤ 0) ∧
        ∃ z, 0 < pairDet P * sliceDet P z := by
  rw [threeBits_zero_iff L hz hd, (intrinsic_nonneg P).lt_iff_ne', Ne,
    threeBits_intrinsic_zero_iff hz hd]
  push Not
  rfl

/-- **Corollary 3 (c), neighborhood.** All laws in a neighbourhood of the source (15) have zero capacity and positive
    intrinsic information. No assumed input. -/
theorem threeBits_open : ∃ ε > 0, ∀ Q : ProbDist (Fin 2 × Fin 2 × Fin 2),
    (∀ w, |Q.pmf w - binaryEveSource.pmf w| < ε) →
      secretKeyCapacity Q = 0 ∧ 0 < intrinsicInfo Q := by
  let mz : (Fin 2 × Fin 2 × Fin 2 → ℝ) → Fin 2 → ℝ := fun f z =>
    f (0, 0, z) + f (0, 1, z) + (f (1, 0, z) + f (1, 1, z))
  let dz : (Fin 2 × Fin 2 × Fin 2 → ℝ) → Fin 2 → ℝ := fun f z =>
    f (0, 0, z) * f (1, 1, z) - f (0, 1, z) * f (1, 0, z)
  let dl : (Fin 2 × Fin 2 × Fin 2 → ℝ) → ℝ := fun f =>
    (f (0, 0, 0) + f (0, 0, 1)) * (f (1, 1, 0) + f (1, 1, 1)) -
      (f (0, 1, 0) + f (0, 1, 1)) * (f (1, 0, 0) + f (1, 0, 1))
  have hmc : ∀ z, Continuous fun f => mz f z := fun z => by fun_prop
  have hdc : ∀ z, Continuous fun f => dz f z := fun z => by fun_prop
  have hlc : Continuous dl := by fun_prop
  let G : Set (Fin 2 × Fin 2 × Fin 2 → ℝ) :=
    {f | ∀ z, 0 < mz f z} ∩ ({f | 0 < dl f * dz f 0} ∩
      {f | ∀ x y, dl f * (dz f 0 * f (x, y, 1) + dz f 1 * f (x, y, 0)) < 0})
  have hG : IsOpen G := by
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun z => isOpen_lt continuous_const (hmc z)
    · exact isOpen_lt continuous_const (hlc.mul (hdc 0))
    · simp only [Set.setOf_forall]
      exact isOpen_iInter_of_finite fun x => isOpen_iInter_of_finite fun y =>
        isOpen_lt (hlc.mul (((hdc 0).mul (continuous_apply _)).add
          ((hdc 1).mul (continuous_apply _)))) continuous_const
  have hmem : binaryEveSource.pmf ∈ G := by
    refine ⟨fun z => ?_, ?_, fun x y => ?_⟩
    · fin_cases z <;> norm_num [mz, tb_pmf, tbEntry]
    · show 0 < dl binaryEveSource.pmf * dz binaryEveSource.pmf 0
      norm_num [dl, dz, tb_pmf, tbEntry]
    · fin_cases x <;> fin_cases y <;> norm_num [dl, dz, tb_pmf, tbEntry]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hG _ hmem
  refine ⟨ε, hε, fun Q hQ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := hball (show Q.pmf ∈ Metric.ball binaryEveSource.pmf ε from
    (dist_pi_lt_iff hε).2 fun w => by rw [Real.dist_eq]; exact hQ w)
  have hz : ∀ z, 0 < pz Q z := fun z => by rw [tbs_pz]; exact g1 z
  have hdl : dl Q.pmf = pairDet Q := by unfold pairDet; simp only [tbs_pxy]; rfl
  have g2' : 0 < pairDet Q * sliceDet Q 0 := by rw [← hdl]; exact g2
  have hd : pairDet Q ≠ 0 := left_ne_zero_of_mul g2'.ne'
  refine ⟨threeBits_zero_of_test hz hd fun x y => ?_, threeBits_intrinsic_pos hz hd g2'⟩
  rw [← hdl]; exact (g3 x y).le

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
