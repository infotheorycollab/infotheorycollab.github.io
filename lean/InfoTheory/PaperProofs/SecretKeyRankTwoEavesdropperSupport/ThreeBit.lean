import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.RankTwoCert
import InfoTheory.Solutions.SecretKeyCapacityPublicDiscussionSupport.BinaryEveIntrinsic

/-!
# Proposition 2: the three-bit source has zero secret-key capacity

The source (eq. (15) of the paper) is `binaryEveSource`: `X, Y, Z ∈ Fin 2` (index `0` is the
sign `+` for `X, Y`, and the posterior parameter `−1/2` for `Z`), with slices
`(1/900)[[106,144],[144,206]]` for `Z = −1/2` and `(1/900)[[128,72],[72,28]]` for `Z = 1`.

Posterior line: `t = (−1/2, 1)`, `D = diag(1/6, −1/6)` (in sign order), `κ = 9/25`, `λ = 0`.
The test of Theorem 1 holds on `I = (−25/39, 25/39)`, so `S(X; Y ‖ Z) = 0`, with the binary
certificate `J ∈ {−3/5, 3/5}` uniform and product slices `(p + j a)(q + j b)ᵀ`.
Together with the existing bound `I(X; Y ↓ Z) ≥ 1/(45000 ln 2)` this is bound information with a
binary eavesdropper.
-/

open scoped BigOperators

set_option linter.unusedSimpArgs false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.SecretKeyCapacityPublicDiscussion

/-- Public copy of the slice entries of `binaryEveSource` (units of `1/900`). -/
def tbEntry (x y z : Fin 2) : ℝ :=
  if z = 0 then
    if x ≠ y then 144 else if x = 0 then 106 else 206
  else
    if x ≠ y then 72 else if x = 0 then 128 else 28

lemma tb_pmf (s : Fin 2 × Fin 2 × Fin 2) :
    binaryEveSource.pmf s = tbEntry s.1 s.2.1 s.2.2 / 900 := rfl

/-- `D` in sign order. -/
noncomputable def tbD : Fin 2 → Fin 2 → ℝ := ![![1 / 6, 0], ![0, -1 / 6]]

/-- Posterior parameters `t_z`. -/
noncomputable def tbT : Fin 2 → ℝ := ![-1 / 2, 1]

lemma tb_pxy (x y : Fin 2) :
    pxy binaryEveSource (x, y) = if x = y then 234 / 900 else 216 / 900 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [pxy, tb_pmf, Fin.sum_univ_two, tbEntry]

lemma tb_pz (z : Fin 2) : pz binaryEveSource z = ![2 / 3, 1 / 3] z := by
  fin_cases z <;> norm_num [pz, tb_pmf, Fintype.sum_prod_type, Fin.sum_univ_two,
    tbEntry]

lemma tb_pX (x : Fin 2) : pX binaryEveSource x = 1 / 2 := by
  fin_cases x <;> norm_num [pX, tb_pxy, Fin.sum_univ_two]

lemma tb_pY (y : Fin 2) : pY binaryEveSource y = 1 / 2 := by
  fin_cases y <;> norm_num [pY, tb_pxy, Fin.sum_univ_two]

lemma tb_aD (x : Fin 2) : aD tbD x = ![1 / 6, -1 / 6] x := by
  fin_cases x <;> norm_num [aD, tbD, Fin.sum_univ_two]

lemma tb_bD (y : Fin 2) : bD tbD y = ![1 / 6, -1 / 6] y := by
  fin_cases y <;> norm_num [bD, tbD, Fin.sum_univ_two]

lemma tb_u_bound (s : Fin 2 × Fin 2) :
    -(25 / 39) ≤ uOf binaryEveSource tbD s ∧ uOf binaryEveSource tbD s ≤ 25 / 39 := by
  obtain ⟨x, y⟩ := s
  fin_cases x <;> fin_cases y <;> norm_num [uOf, tb_pxy, tbD]

/-- The test inequality `κ ≤ Δ(v) F(v)` for `|v| ≤ 25/39`. -/
lemma tb_test_ineq {v : ℝ} (h1 : -(25 / 39) ≤ v) (h2 : v ≤ 25 / 39) :
    (9 / 25 : ℝ) ≤ Delta (9 / 25) 0 v * Fpost binaryEveSource tbT v := by
  have ha : 0 < 1 + (-1 / 2 : ℝ) * v := by linarith
  have hb : 0 < 1 + (1 : ℝ) * v := by linarith
  have hF : Fpost binaryEveSource tbT v = (1 / 2) / ((1 + (-1 / 2) * v) * (1 + 1 * v)) := by
    unfold Fpost
    rw [Fin.sum_univ_two, tb_pz, tb_pz]
    simp only [tbT, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [div_add_div _ _ ha.ne' hb.ne']
    congr 1
    ring
  rw [hF, mul_div_assoc', le_div_iff₀ (mul_pos ha hb)]
  unfold Delta
  nlinarith

/-- The posterior-line data satisfy condition (iii) of Theorem 1. -/
theorem threeBit_test : RankTwoTest binaryEveSource tbD tbT (9 / 25) 0 where
  line := by
    intro x y z
    rw [tb_pz, tb_pxy]
    fin_cases x <;> fin_cases y <;> fin_cases z <;>
      norm_num [tb_pmf, tbEntry, tbD, tbT]
  supp := by
    intro x y h
    rw [tb_pxy] at h
    split_ifs at h <;> norm_num at h
  dep := by
    intro h
    have := h 0 0
    rw [tb_pxy, tb_pX, tb_pY] at this
    norm_num at this
  kpos := by norm_num
  structP := by
    intro x y
    rw [tb_pxy, tb_pX, tb_pY, tb_aD, tb_bD]
    fin_cases x <;> fin_cases y <;> norm_num
  structD := by
    intro x y
    rw [tb_pX, tb_pY, tb_aD, tb_bD]
    fin_cases x <;> fin_cases y <;> norm_num [tbD]
  test := by
    rintro v ⟨s, s', -, -, hs, hs'⟩
    exact tb_test_ineq (by linarith [(tb_u_bound s).1]) (by linarith [(tb_u_bound s').2])

lemma tb_sqrt : Real.sqrt ((0 : ℝ) ^ 2 + 4 * (9 / 25)) = 6 / 5 := by
  rw [show (0 : ℝ) ^ 2 + 4 * (9 / 25) = (6 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

lemma tb_jv : jv (9 / 25) 0 = ![-3 / 5, 3 / 5] := by
  unfold jv rootLo rootHi
  rw [tb_sqrt]
  funext j
  fin_cases j <;> norm_num

lemma tb_piv : piv (9 / 25) 0 = ![1 / 2, 1 / 2] := by
  unfold piv rootLo rootHi
  rw [tb_sqrt]
  funext j
  fin_cases j <;> norm_num

/-- **Proposition 2.** The three-bit source has `S(X; Y ‖ Z) = 0`, with the binary less-noisy
    decoupling certificate `J ∈ {−3/5, 3/5}`, uniform, and
    `P_{XY | J = j} = (p + j a)(q + j b)ᵀ`, `p = q = (1/2, 1/2)`, `a = b = (1/6, −1/6)`. -/
theorem threeBit_certificate :
    ∃ V : DMC (Fin 2 × Fin 2) (Fin 2), IsCertificate binaryEveSource V ∧
      ∀ x y j, certJoint binaryEveSource V x y j =
        1 / 2 * ((1 / 2 + ![-3 / 5, 3 / 5] j * ![1 / 6, -1 / 6] x) *
          (1 / 2 + ![-3 / 5, 3 / 5] j * ![1 / 6, -1 / 6] y)) := by
  obtain ⟨V, hV, -, hslice⟩ := rankTwo_certificate threeBit_test
  refine ⟨V, hV, fun x y j => ?_⟩
  rw [hslice, tb_jv, tb_piv, tb_pX, tb_pY, tb_aD, tb_bD]
  fin_cases j <;> simp

/-- **Proposition 2.** `S(X; Y ‖ Z) = 0` for the three-bit source. -/
theorem threeBit_secretKeyCapacity_eq_zero : secretKeyCapacity binaryEveSource = 0 :=
  secretKeyCapacity_eq_zero_of_test threeBit_test

/-- **Bound information with a binary eavesdropper** (Propositions 2 and 3):
    `S(X; Y ‖ Z) = 0 < 1/(45000 ln 2) ≤ I(X; Y ↓ Z)` with `X, Y, Z` binary. -/
theorem threeBit_bound_information :
    secretKeyCapacity binaryEveSource = 0 ∧
      1 / (45000 * Real.log 2) ≤ intrinsicInfo binaryEveSource :=
  ⟨threeBit_secretKeyCapacity_eq_zero, binaryEve_intrinsicInfo_ge⟩

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
