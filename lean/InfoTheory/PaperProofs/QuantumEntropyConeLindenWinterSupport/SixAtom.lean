import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.BoundaryGeometry
import InfoTheory.Known.Entropy
import Mathlib.Analysis.Asymptotics.Defs

/-!
# Six-Atom Classical Family Bridge for Proposition 1(2) (`prop:lw-nonlin`)

Closes Handover 1(a):
1. Connects `subsetEntropyVec (pdeltaProbDist δ h0 h1)` directly to the closed-form expressions
   `pdeltaICAB δ` and `pdeltaIACB δ`, and proves `I(C:D) = 0`, `I(A:B|D) = 0`,
   `I(C:AB) = pdeltaICAB δ`, `I(A:C|B) = pdeltaIACB δ`, and `I(B:C|A) = pdeltaIACB δ`
   directly on the Shannon entropy vector `subsetEntropyVec (pdeltaProbDist δ h0 h1)`.
2. Proves the matching lower bound
   `δ^3 / (2 * (1 - δ^2) * Real.log 2) - δ^4 / (2 * (1 + δ)^3 * Real.log 2) ≤ pdeltaIACB δ`,
   completing the two-sided $O(\delta^4)$ asymptotic characterization of~\eqref{eq:pdelta-asymp}.
-/

open scoped BigOperators
namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
open InfoTheory Finset

noncomputable section

abbrev Triple := Fin 2 → Fin 2 → Fin 2 → ℝ

def rowH (x y : ℝ) : ℝ := (x + y) * binaryEntropy (x / (x + y))
def condAB (p : Triple) : ℝ := ∑ a, ∑ b, rowH (p a b 0) (p a b 1)
def condA (p : Triple) : ℝ := ∑ a, rowH (∑ b, p a b 0) (∑ b, p a b 1)
def condB (p : Triple) : ℝ := ∑ b, rowH (∑ a, p a b 0) (∑ a, p a b 1)
def marginalC (p : Triple) : ℝ := binaryEntropy (∑ a, ∑ b, p a b 0)

theorem row_symm (x y : ℝ) : rowH x y = rowH y x := by
  unfold rowH
  rw [add_comm y x]
  by_cases hz : x + y = 0
  · simp [hz]
  rw [Known.binaryEntropy_symm (x / (x + y))]
  congr 2
  field_simp
  ring

private lemma binEnt_zero : binaryEntropy 0 = 0 := by
  unfold binaryEntropy negPLogP log2; simp

private lemma binEnt_one : binaryEntropy 1 = 0 := by
  unfold binaryEntropy negPLogP log2; simp

/-- Core identity relating `rowH` to `negPLogP`: for `x ≥ 0, y ≥ 0`,
    `negPLogP x + negPLogP y - negPLogP (x + y) = rowH x y`. -/
lemma negPLogP_add_sub_eq_rowH {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negPLogP x + negPLogP y - negPLogP (x + y) = rowH x y := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [rowH, negPLogP, binEnt_zero]
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · have hxne : x ≠ 0 := hx_pos.ne'
    simp [rowH, negPLogP, div_self hxne, binEnt_one]
  have hxy : 0 < x + y := add_pos hx_pos hy_pos
  have h1 : 1 - x / (x + y) = y / (x + y) := by field_simp [hxy.ne']; ring
  unfold rowH binaryEntropy negPLogP log2
  rw [h1, if_neg (not_le.mpr hx_pos), if_neg (not_le.mpr hy_pos),
      if_neg (not_le.mpr hxy), if_neg (not_le.mpr (div_pos hx_pos hxy)),
      if_neg (not_le.mpr (div_pos hy_pos hxy)),
      Real.log_div hx_pos.ne' hxy.ne', Real.log_div hy_pos.ne' hxy.ne']
  have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hxy.ne', hl2]
  ring

def triple {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) : Triple := fun a b c =>
  ∑ d : Fin 2, (pdeltaProbDist δ h0 h1).pmf ![a, b, c, d]

def table (δ : ℝ) : Triple :=
  ![![![1 / 4, (1 - 2 * δ) / 4], ![δ / 2, δ / 2]], ![![0, 0], ![(1 - 2 * δ) / 4, 1 / 4]]]

theorem table_eq {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) : triple h0 h1 = table δ := by
  have hd : 0 < 1 - δ := by linarith
  funext a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [triple, table, pdeltaProbDist, pdeltaPmf, pdeltaAlpha] <;>
    field_simp [hd.ne'] <;> ring

theorem pmf_identities {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    let p := triple h0 h1
    marginalC p - condAB p = pdeltaICAB δ ∧
    condB p - condAB p = pdeltaIACB δ ∧
    condA p - condAB p = pdeltaIACB δ := by
  have hd : 0 < 1 - δ := by linarith
  have hp : 0 < 1 + δ := by linarith
  let a := pdeltaAlpha δ
  let r := (1 - δ) / (1 + δ)
  let l := (1 - 2 * δ) / 4
  have E : rowH l (1 / 4) = ((1 - δ) / 2) * binaryEntropy (1 / 2 - a) := by
    unfold rowH
    rw [show l + 1 / 4 = (1 - δ) / 2 by unfold l; ring]
    congr 2
    unfold l a pdeltaAlpha
    field_simp [hd.ne']
    ring
  have F : rowH (l + δ / 2) (1 / 4 + δ / 2) = ((1 + δ) / 2) * binaryEntropy (1 / 2 - r * a) := by
    unfold rowH
    rw [show l + δ / 2 + (1 / 4 + δ / 2) = (1 + δ) / 2 by unfold l; ring]
    congr 2
    unfold l r a pdeltaAlpha
    field_simp [hd.ne', hp.ne']
    ring
  have J : rowH (δ / 2) (δ / 2) = δ := by
    unfold rowH
    rw [show δ / 2 + δ / 2 = δ by ring, show δ / 2 / δ = 1 / 2 by field_simp,
        Known.binaryEntropy_half, mul_one]
  have hab : condAB (table δ) = (1 - δ) * binaryEntropy (1 / 2 - a) + δ := by
    have hzz : rowH 0 0 = 0 := by simp [rowH]
    simp only [condAB, Fin.sum_univ_two, table, Matrix.cons_val_zero,
      Matrix.cons_val_one, hzz, J]
    rw [row_symm (1 / 4) l, E]
    ring
  have hc : marginalC (table δ) = 1 := by
    unfold marginalC
    rw [show (∑ i, ∑ j, table δ i j 0) = 1 / 2 by simp [table, Fin.sum_univ_two]; ring,
      Known.binaryEntropy_half]
  have ha : condA (table δ) = ((1 + δ) / 2) * binaryEntropy (1 / 2 - r * a) +
      ((1 - δ) / 2) * binaryEntropy (1 / 2 - a) := by
    simp only [condA, Fin.sum_univ_two, table, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_add]
    rw [row_symm (1 / 4 + δ / 2) (l + δ / 2), E, F]
  have hb : condB (table δ) = condA (table δ) := by
    rw [ha]
    simp only [condB, Fin.sum_univ_two, table, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    rw [row_symm (1 / 4) l, E, add_comm (δ / 2) l, add_comm (δ / 2) (1 / 4), F, add_comm]
  dsimp only
  rw [table_eq, hc, hb, ha, hab]
  have hs : binaryEntropy (1 / 2 + a) = binaryEntropy (1 / 2 - a) := by
    rw [Known.binaryEntropy_symm (1 / 2 + a), show 1 - (1 / 2 + a) = 1 / 2 - a by ring]
  unfold pdeltaICAB pdeltaIACB
  dsimp only
  constructor
  · rw [hs]; ring
  · constructor <;> unfold r <;> field_simp [hp.ne'] <;> ring

/-- **Proposition 1(2) matching $O(\delta^4)$ lower bound on `pdeltaIACB`:**
    $\frac{\delta^3}{2(1-\delta^2)\ln 2} - \frac{\delta^4}{2(1+\delta)^3\ln 2} \le I(A:C|B)$. -/
theorem pdelta_iacb_cubic_lower {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    δ ^ 3 / (2 * (1 - δ ^ 2) * Real.log 2) - δ ^ 4 / (2 * (1 + δ) ^ 3 * Real.log 2) ≤
      pdeltaIACB δ := by
  have hd : 0 < 1 - δ := by linarith
  have hp : 0 < 1 + δ := by linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let a := pdeltaAlpha δ
  let r := (1 - δ) / (1 + δ)
  have ha : 0 < a := div_pos h0 (by linarith)
  have hb : a ≤ 1 / 4 := by
    unfold a pdeltaAlpha
    rw [div_le_iff₀ (by linarith : 0 < 2 * (1 - δ))]
    linarith
  have hr : 0 < r := div_pos hd hp
  have hs : r ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have h₁ := (one_sub_binaryEntropy_half_add_bounds
    (show |-a| ≤ 1 / 4 by rw [abs_neg, abs_of_pos ha]; exact hb)).1
  have h₂ := (one_sub_binaryEntropy_half_add_bounds
    (show |-(r * a)| ≤ 1 / 4 by rw [abs_neg, abs_of_pos (mul_pos hr ha)]; nlinarith)).2
  have h := mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left h₁ hr.le) h₂)
    (show 0 ≤ (1 + δ) / 2 by linarith)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · have hfac : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
    rw [hfac]
    unfold r a pdeltaAlpha
    field_simp [hd.ne', hp.ne', hl.ne']
    ring
  · unfold pdeltaIACB r a
    simp only [sub_eq_add_neg]
    ring

/-! ### Direct Bridge to `subsetEntropyVec (pdeltaProbDist δ h0 h1)` -/

/-- Helper: reindex the marginal entropy of `P : ProbDist (Fin 4 → Fin 2)` on a subset `S`
    along an explicit equivalence `e : ι ≃ (↥S → Fin 2)`, using `e.symm` to avoid subtype
    quantifiers in the indicator. -/
private lemma subsetEntropyVec_eq_sum_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ProbDist (Fin 4 → Fin 2)) (S : Finset (Fin 4))
    (e : ι ≃ (↥S → Fin 2)) :
    subsetEntropyVec P S =
      ∑ y : ι, negPLogP (∑ x : Fin 4 → Fin 2,
        if e.symm (fun p : ↥S => x p.1) = y then P.pmf x else 0) := by
  unfold subsetEntropyVec shannonEntropy
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  simp only [ProbDist.map]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : ((fun p : ↥S => x p.1) = e y) ↔ (e.symm (fun p : ↥S => x p.1) = y) :=
    e.symm_apply_eq.symm
  simp only [hiff]

/-- Sum over `Fin 4 → Fin 2` equals nested sum over `Fin 2`. -/
private lemma sum_fin4_fin2 (f : (Fin 4 → Fin 2) → ℝ) :
    ∑ x : Fin 4 → Fin 2, f x =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, ∑ d : Fin 2, f ![a, b, c, d] := by
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) :=
    { toFun := fun ⟨a, b, c, d⟩ => ![a, b, c, d]
      invFun := fun g => (g 0, g 1, g 2, g 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun g => by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk]

private lemma pdelta_H_ABC {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 1, 2} =
      ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, negPLogP (triple h0 h1 a b c) := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (↥({0, 1, 2} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun ⟨a, b, c⟩ p =>
        if p.1 = 0 then a else if p.1 = 1 then b else c
      invFun := fun g => (g ⟨0, by decide⟩, g ⟨1, by decide⟩, g ⟨2, by decide⟩)
      left_inv := fun ⟨a, b, c⟩ => by simp
      right_inv := fun g => by
        funext ⟨p, hp⟩
        have : p = 0 ∨ p = 1 ∨ p = 2 := by revert hp; revert p; decide
        rcases this with rfl | rfl | rfl <;> simp }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [sum_fin4_fin2]
  simp only [triple, e, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

private lemma pdelta_H_AB {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 1} =
      ∑ a : Fin 2, ∑ b : Fin 2, negPLogP (triple h0 h1 a b 0 + triple h0 h1 a b 1) := by
  let e : (Fin 2 × Fin 2) ≃ (↥({0, 1} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun ⟨a, b⟩ p => if p.1 = 0 then a else b
      invFun := fun g => (g ⟨0, by decide⟩, g ⟨1, by decide⟩)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun g => by
        funext ⟨p, hp⟩
        have : p = 0 ∨ p = 1 := by revert hp; revert p; decide
        rcases this with rfl | rfl <;> simp }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [sum_fin4_fin2]
  simp only [triple, e, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
  fin_cases a <;> fin_cases b <;> simp

private lemma pdelta_H_AC {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 2} =
      ∑ a : Fin 2, ∑ c : Fin 2, negPLogP (∑ b : Fin 2, triple h0 h1 a b c) := by
  let e : (Fin 2 × Fin 2) ≃ (↥({0, 2} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun ⟨a, c⟩ p => if p.1 = 0 then a else c
      invFun := fun g => (g ⟨0, by decide⟩, g ⟨2, by decide⟩)
      left_inv := fun ⟨a, c⟩ => by simp
      right_inv := fun g => by
        funext ⟨p, hp⟩
        have : p = 0 ∨ p = 2 := by revert hp; revert p; decide
        rcases this with rfl | rfl <;> simp }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [sum_fin4_fin2]
  simp only [triple, e, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
  fin_cases a <;> fin_cases c <;> simp

private lemma pdelta_H_BC {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {1, 2} =
      ∑ b : Fin 2, ∑ c : Fin 2, negPLogP (∑ a : Fin 2, triple h0 h1 a b c) := by
  let e : (Fin 2 × Fin 2) ≃ (↥({1, 2} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun ⟨b, c⟩ p => if p.1 = 1 then b else c
      invFun := fun g => (g ⟨1, by decide⟩, g ⟨2, by decide⟩)
      left_inv := fun ⟨b, c⟩ => by simp
      right_inv := fun g => by
        funext ⟨p, hp⟩
        have : p = 1 ∨ p = 2 := by revert hp; revert p; decide
        rcases this with rfl | rfl <;> simp }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  rw [sum_fin4_fin2]
  simp only [triple, e, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
  fin_cases b <;> fin_cases c <;> simp

private lemma pdelta_H_A {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {0} =
      ∑ a : Fin 2, negPLogP ((∑ b : Fin 2, triple h0 h1 a b 0) + ∑ b : Fin 2, triple h0 h1 a b 1) := by
  let e : Fin 2 ≃ (↥({0} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun a _ => a
      invFun := fun g => g ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by funext ⟨p, hp⟩; obtain rfl := Finset.mem_singleton.mp hp; rfl }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [sum_fin4_fin2]
  simp only [triple, e, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
  fin_cases a <;> simp <;> ring

private lemma pdelta_H_B {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {1} =
      ∑ b : Fin 2, negPLogP ((∑ a : Fin 2, triple h0 h1 a b 0) + ∑ a : Fin 2, triple h0 h1 a b 1) := by
  let e : Fin 2 ≃ (↥({1} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun b _ => b
      invFun := fun g => g ⟨1, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by funext ⟨p, hp⟩; obtain rfl := Finset.mem_singleton.mp hp; rfl }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [sum_fin4_fin2]
  simp only [triple, e, Equiv.coe_fn_symm_mk, Fin.sum_univ_two]
  fin_cases b <;> simp <;> ring

private lemma pdelta_H_C {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {2} = 1 := by
  let e : Fin 2 ≃ (↥({2} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun c _ => c
      invFun := fun g => g ⟨2, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by funext ⟨p, hp⟩; obtain rfl := Finset.mem_singleton.mp hp; rfl }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e, Fin.sum_univ_two]
  have hd : (1 - δ : ℝ) ≠ 0 := by linarith
  have hterm : ∀ c : Fin 2,
      (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({2} : Finset (Fin 4)) => x p.1) = c then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = 1 / 2 := by
    intro c
    rw [sum_fin4_fin2]
    fin_cases c <;>
      simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha] <;>
      field_simp [hd] <;> ring
  rw [hterm 0, hterm 1, Known.Certificates.QuantumEntropyConeFourParty.negPLogP_half]
  ring

private lemma pdelta_H_D {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {3} = 1 := by
  let e : Fin 2 ≃ (↥({3} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun d _ => d
      invFun := fun g => g ⟨3, by decide⟩
      left_inv := fun _ => rfl
      right_inv := fun g => by funext ⟨p, hp⟩; obtain rfl := Finset.mem_singleton.mp hp; rfl }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e, Fin.sum_univ_two]
  have hd : (1 - δ : ℝ) ≠ 0 := by linarith
  have hterm : ∀ d : Fin 2,
      (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({3} : Finset (Fin 4)) => x p.1) = d then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = 1 / 2 := by
    intro d
    rw [sum_fin4_fin2]
    fin_cases d <;>
      simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha] <;>
      field_simp [hd] <;> ring
  rw [hterm 0, hterm 1, Known.Certificates.QuantumEntropyConeFourParty.negPLogP_half]
  ring

private lemma pdelta_H_CD {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    subsetEntropyVec (pdeltaProbDist δ h0 h1) {2, 3} = 2 := by
  let e : (Fin 2 × Fin 2) ≃ (↥({2, 3} : Finset (Fin 4)) → Fin 2) :=
    { toFun := fun ⟨c, d⟩ p => if p.1 = 2 then c else d
      invFun := fun g => (g ⟨2, by decide⟩, g ⟨3, by decide⟩)
      left_inv := fun ⟨c, d⟩ => by simp
      right_inv := fun g => by
        funext ⟨p, hp⟩
        have : p = 2 ∨ p = 3 := by revert hp; revert p; decide
        rcases this with rfl | rfl <;> simp }
  rw [subsetEntropyVec_eq_sum_equiv _ _ e]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hd : (1 - δ : ℝ) ≠ 0 := by linarith
  have hterm : ∀ c d : Fin 2,
      (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({2, 3} : Finset (Fin 4)) => x p.1) = (c, d) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = 1 / 4 := by
    intro c d
    rw [sum_fin4_fin2]
    fin_cases c <;> fin_cases d <;>
      simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha] <;>
      field_simp [hd] <;> ring
  have hq : negPLogP (1 / 4) = 1 / 2 := by
    have hl : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    unfold negPLogP log2
    rw [if_neg (by norm_num), one_div, Real.log_inv,
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    field_simp [hl]; ring
  rw [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1, hq]
  ring

private lemma pdelta_cmi_ABD_zero_exact {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    cmiOf (subsetEntropyVec (pdeltaProbDist δ h0 h1)) {0} {1} {3} = 0 := by
  have hd : (1 - δ : ℝ) ≠ 0 := by linarith
  have hz0 : negPLogP 0 = 0 := by simp [negPLogP]
  have hAD : subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 3} =
      negPLogP (1 / 2) + negPLogP (δ / 2) + negPLogP ((1 - δ) / 2) := by
    let e : (Fin 2 × Fin 2) ≃ (↥({0, 3} : Finset (Fin 4)) → Fin 2) :=
      { toFun := fun ⟨a, d⟩ p => if p.1 = 0 then a else d
        invFun := fun g => (g ⟨0, by decide⟩, g ⟨3, by decide⟩)
        left_inv := fun ⟨a, d⟩ => by simp
        right_inv := fun g => by
          funext ⟨p, hp⟩
          have : p = 0 ∨ p = 3 := by revert hp; revert p; decide
          rcases this with rfl | rfl <;> simp }
    rw [subsetEntropyVec_eq_sum_equiv _ _ e]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h00 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({0, 3} : Finset (Fin 4)) => x p.1) = (0, 0) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = 1 / 2 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]; field_simp [hd]; ring
    have h01 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({0, 3} : Finset (Fin 4)) => x p.1) = (0, 1) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = δ / 2 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]
    have h10 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({0, 3} : Finset (Fin 4)) => x p.1) = (1, 0) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = 0 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]
    have h11 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({0, 3} : Finset (Fin 4)) => x p.1) = (1, 1) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = (1 - δ) / 2 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]; field_simp [hd]; ring
    rw [h00, h01, h10, h11, hz0]; ring
  have hBD : subsetEntropyVec (pdeltaProbDist δ h0 h1) {1, 3} =
      negPLogP ((1 - δ) / 2) + negPLogP (δ / 2) + negPLogP (1 / 2) := by
    let e : (Fin 2 × Fin 2) ≃ (↥({1, 3} : Finset (Fin 4)) → Fin 2) :=
      { toFun := fun ⟨b, d⟩ p => if p.1 = 1 then b else d
        invFun := fun g => (g ⟨1, by decide⟩, g ⟨3, by decide⟩)
        left_inv := fun ⟨b, d⟩ => by simp
        right_inv := fun g => by
          funext ⟨p, hp⟩
          have : p = 1 ∨ p = 3 := by revert hp; revert p; decide
          rcases this with rfl | rfl <;> simp }
    rw [subsetEntropyVec_eq_sum_equiv _ _ e]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have h00 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({1, 3} : Finset (Fin 4)) => x p.1) = (0, 0) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = (1 - δ) / 2 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]; field_simp [hd]; ring
    have h01 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({1, 3} : Finset (Fin 4)) => x p.1) = (0, 1) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = 0 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]
    have h10 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({1, 3} : Finset (Fin 4)) => x p.1) = (1, 0) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = δ / 2 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]
    have h11 : (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({1, 3} : Finset (Fin 4)) => x p.1) = (1, 1) then
        (pdeltaProbDist δ h0 h1).pmf x else 0) = 1 / 2 := by
      rw [sum_fin4_fin2]; simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha]; field_simp [hd]; ring
    rw [h00, h01, h10, h11, hz0]; ring
  have hABD : subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 1, 3} =
      2 * negPLogP ((1 - δ) / 2) + 2 * negPLogP (δ / 2) := by
    let e : (Fin 2 × Fin 2 × Fin 2) ≃ (↥({0, 1, 3} : Finset (Fin 4)) → Fin 2) :=
      { toFun := fun ⟨a, b, d⟩ p => if p.1 = 0 then a else if p.1 = 1 then b else d
        invFun := fun g => (g ⟨0, by decide⟩, g ⟨1, by decide⟩, g ⟨3, by decide⟩)
        left_inv := fun ⟨a, b, d⟩ => by simp
        right_inv := fun g => by
          funext ⟨p, hp⟩
          have : p = 0 ∨ p = 1 ∨ p = 3 := by revert hp; revert p; decide
          rcases this with rfl | rfl | rfl <;> simp }
    rw [subsetEntropyVec_eq_sum_equiv _ _ e]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hterm : ∀ a b d : Fin 2,
        (∑ x : Fin 4 → Fin 2, if e.symm (fun p : ↥({0, 1, 3} : Finset (Fin 4)) => x p.1) = (a, b, d) then
          (pdeltaProbDist δ h0 h1).pmf x else 0) =
        if (a = 0 ∧ b = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 1 ∧ d = 1) then (1 - δ) / 2
        else if (a = 0 ∧ b = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ d = 1) then δ / 2
        else 0 := by
      intro a b d
      rw [sum_fin4_fin2]
      fin_cases a <;> fin_cases b <;> fin_cases d <;>
        simp [e, pdeltaProbDist, Fin.sum_univ_two, pdeltaPmf, pdeltaAlpha] <;>
        try (field_simp [hd]; ring)
    simp only [hterm, ↓reduceIte, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
      and_false, false_and, or_false, false_or, and_self, or_true, hz0]
    ring
  unfold cmiOf
  have u03 : ({0} ∪ {3} : Finset (Fin 4)) = {0, 3} := by decide
  have u13 : ({1} ∪ {3} : Finset (Fin 4)) = {1, 3} := by decide
  have u013 : ({0} ∪ {1} ∪ {3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  rw [u03, u13, u013, hAD, hBD, hABD, pdelta_H_D h0 h1,
      Known.Certificates.QuantumEntropyConeFourParty.negPLogP_half]
  ring

/-- **Proposition 1(2) full native PMF bridge (`MATCH`):**
    On the actual four-variable Shannon entropy vector `h := subsetEntropyVec (pdeltaProbDist δ h0 h1)`:
    - `I(C:D) = 0` and `I(A:B|D) = 0`,
    - `I(C:AB) = pdeltaICAB δ`,
    - `I(A:C|B) = pdeltaIACB δ` and `I(B:C|A) = pdeltaIACB δ`. -/
theorem pdelta_subsetEntropyVec_identities {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    let h := subsetEntropyVec (pdeltaProbDist δ h0 h1)
    miOf h {2} {3} = 0 ∧
    cmiOf h {0} {1} {3} = 0 ∧
    miOf h {2} {0, 1} = pdeltaICAB δ ∧
    cmiOf h {0} {2} {1} = pdeltaIACB δ ∧
    cmiOf h {1} {2} {0} = pdeltaIACB δ := by
  dsimp only
  have htr_nonneg : ∀ a b c : Fin 2, 0 ≤ triple h0 h1 a b c := fun a b c =>
    Finset.sum_nonneg fun d _ => (pdeltaProbDist δ h0 h1).nonneg _
  have hdiff_AB : subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 1, 2} -
      subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 1} = condAB (triple h0 h1) := by
    rw [pdelta_H_ABC h0 h1, pdelta_H_AB h0 h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_two]
    exact negPLogP_add_sub_eq_rowH (htr_nonneg a b 0) (htr_nonneg a b 1)
  have hdiff_A : subsetEntropyVec (pdeltaProbDist δ h0 h1) {0, 2} -
      subsetEntropyVec (pdeltaProbDist δ h0 h1) {0} = condA (triple h0 h1) := by
    rw [pdelta_H_AC h0 h1, pdelta_H_A h0 h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_two]
    exact negPLogP_add_sub_eq_rowH
      (Finset.sum_nonneg fun b _ => htr_nonneg a b 0)
      (Finset.sum_nonneg fun b _ => htr_nonneg a b 1)
  have hdiff_B : subsetEntropyVec (pdeltaProbDist δ h0 h1) {1, 2} -
      subsetEntropyVec (pdeltaProbDist δ h0 h1) {1} = condB (triple h0 h1) := by
    rw [pdelta_H_BC h0 h1, pdelta_H_B h0 h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fin.sum_univ_two]
    exact negPLogP_add_sub_eq_rowH
      (Finset.sum_nonneg fun a _ => htr_nonneg a b 0)
      (Finset.sum_nonneg fun a _ => htr_nonneg a b 1)
  have hmC : marginalC (triple h0 h1) = 1 := by
    rw [table_eq h0 h1]; unfold marginalC
    rw [show (∑ i, ∑ j, table δ i j 0) = 1 / 2 by simp [table, Fin.sum_univ_two]; ring,
      Known.binaryEntropy_half]
  obtain ⟨hCAB, hACB, hBCA⟩ := pmf_identities h0 h1
  have hCD : miOf (subsetEntropyVec (pdeltaProbDist δ h0 h1)) {2} {3} = 0 := by
    unfold miOf
    have u23 : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
    rw [u23, pdelta_H_C h0 h1, pdelta_H_D h0 h1, pdelta_H_CD h0 h1]; ring
  refine ⟨hCD, pdelta_cmi_ABD_zero_exact h0 h1, ?_, ?_, ?_⟩
  · unfold miOf
    have u201 : ({2} ∪ {0, 1} : Finset (Fin 4)) = {0, 1, 2} := by decide
    rw [u201, pdelta_H_C h0 h1]; linarith
  · unfold cmiOf
    have u01 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by decide
    have u21 : ({2} ∪ {1} : Finset (Fin 4)) = {1, 2} := by decide
    have u021 : ({0} ∪ {2} ∪ {1} : Finset (Fin 4)) = {0, 1, 2} := by decide
    rw [u01, u21, u021]; linarith
  · unfold cmiOf
    have u10 : ({1} ∪ {0} : Finset (Fin 4)) = {0, 1} := by decide
    have u20 : ({2} ∪ {0} : Finset (Fin 4)) = {0, 2} := by decide
    have u120 : ({1} ∪ {2} ∪ {0} : Finset (Fin 4)) = {0, 1, 2} := by decide
    rw [u10, u20, u120]; linarith

open InfoTheory.Problems.QuantumEntropyConeFourParty
open InfoTheory.Known.Certificates.QuantumEntropyConeFourParty (diagState quantumEntropyVec_diagState)

/-- The six-atom distribution as a diagonal state on four qubits. -/
noncomputable def pdeltaState {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) : FourPartyState 2 :=
  diagState (pdeltaProbDist δ h0 h1)

/-- Explicit two-sided error bounds for both expansions in Proposition 1(2). -/
theorem pdelta_remainder_bounds {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 3) :
    |pdeltaICAB δ - δ ^ 2 / (2 * Real.log 2)| ≤ 5 * δ ^ 3 / Real.log 2 ∧
    |2 * pdeltaIACB δ - δ ^ 3 / Real.log 2| ≤ 9 * δ ^ 4 / Real.log 2 := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hm : 0 < 1 - δ := by linarith
  have hp : 0 < 1 + δ := by linarith
  have hδsq : δ ^ 2 ≤ δ := by nlinarith [mul_nonneg h0.le hm.le]
  have hsq : 0 < 1 - δ ^ 2 := by linarith
  have hden : (1 / 8 : ℝ) ≤ (1 - δ) ^ 3 := by
    have htwo : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ)) htwo 3
    norm_num at h
    exact h
  have hlo : 1 ≤ (1 + δ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 : ℝ)) (by linarith : 1 ≤ 1 + δ) 3
    simpa using h
  have hc₄ : δ ^ 4 / ((1 - δ) ^ 3 * L) ≤ 8 * δ ^ 4 / L := by
    rw [div_le_div_iff₀ (mul_pos (pow_pos hm _) hL) hL]
    have h := mul_le_mul_of_nonneg_left hden (show 0 ≤ 8 * δ ^ 4 * L by positivity)
    nlinarith only [h]
  have hc₄' : δ ^ 4 / ((1 + δ) ^ 3 * L) ≤ δ ^ 4 / L := by
    rw [div_le_div_iff₀ (mul_pos (pow_pos hp _) hL) hL]
    have h := mul_le_mul_of_nonneg_left hlo (show 0 ≤ δ ^ 4 * L by positivity)
    nlinarith only [h]
  have hc₃ : δ ^ 3 / (2 * (1 - δ) * L) ≤ δ ^ 3 / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 - δ) by linarith)
      (show 0 ≤ δ ^ 3 * L by positivity)
    nlinarith only [h]
  have h45 : (8 * δ ^ 4 : ℝ) / L ≤ 4 * δ ^ 3 / L := by
    apply div_le_div_of_nonneg_right _ hL.le
    have h := mul_le_mul_of_nonneg_right (show 8 * δ ≤ 4 by linarith) (pow_nonneg h0.le 3)
    nlinarith only [h]
  have hc₅ : 0 ≤ δ ^ 5 / ((1 - δ ^ 2) * L) := by positivity
  have hc₅' : δ ^ 5 / ((1 - δ ^ 2) * L) ≤ δ ^ 4 / L := by
    rw [div_le_div_iff₀ (by positivity) hL]
    have h := mul_le_mul_of_nonneg_left (show δ ≤ 1 - δ ^ 2 by linarith)
      (show 0 ≤ δ ^ 4 * L by positivity)
    nlinarith only [h]
  have heq₂ : δ ^ 2 / (2 * (1 - δ) * L) =
      δ ^ 2 / (2 * L) + δ ^ 3 / (2 * (1 - δ) * L) := by
    field_simp [hm.ne', hL.ne']
    ring
  have heq₃ : 2 * (δ ^ 3 / (2 * (1 - δ ^ 2) * L)) =
      δ ^ 3 / L + δ ^ 5 / ((1 - δ ^ 2) * L) := by
    field_simp [hsq.ne', hL.ne']
    ring
  obtain ⟨hC1, hC2, _, hI2⟩ := pdelta_quantitative_bounds h0 h1
  have hI1 := pdelta_iacb_cubic_lower h0 h1
  change δ ^ 2 / (2 * (1 - δ) * L) ≤ pdeltaICAB δ at hC1
  change pdeltaICAB δ ≤ δ ^ 2 / (2 * (1 - δ) * L) + δ ^ 4 / ((1 - δ) ^ 3 * L) at hC2
  change pdeltaIACB δ ≤ δ ^ 3 / (2 * (1 - δ ^ 2) * L) +
    δ ^ 4 / (2 * (1 - δ) ^ 3 * L) at hI2
  change δ ^ 3 / (2 * (1 - δ ^ 2) * L) -
    δ ^ 4 / (2 * (1 + δ) ^ 3 * L) ≤ pdeltaIACB δ at hI1
  have heq₄ (x : ℝ) : 2 * (δ ^ 4 / (2 * x * L)) = δ ^ 4 / (x * L) := by
    rw [← mul_div_assoc, mul_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hIupper := mul_le_mul_of_nonneg_left hI2 (by norm_num : 0 ≤ (2 : ℝ))
  have hIlower := mul_le_mul_of_nonneg_left hI1 (by norm_num : 0 ≤ (2 : ℝ))
  rw [mul_add, heq₃, heq₄] at hIupper
  rw [mul_sub, heq₃, heq₄] at hIlower
  rw [heq₂] at hC1 hC2
  change |pdeltaICAB δ - δ ^ 2 / (2 * L)| ≤ 5 * δ ^ 3 / L ∧
    |2 * pdeltaIACB δ - δ ^ 3 / L| ≤ 9 * δ ^ 4 / L
  rw [abs_le, abs_le]
  have htail : 0 ≤ δ ^ 3 / (2 * (1 - δ) * L) := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (neg_nonpos.mpr (by positivity)).trans (by linarith only [hC1, htail])
  · calc
      pdeltaICAB δ - δ ^ 2 / (2 * L) ≤
        δ ^ 3 / (2 * (1 - δ) * L) + δ ^ 4 / ((1 - δ) ^ 3 * L) := by linarith only [hC2]
      _ ≤ δ ^ 3 / L + 4 * δ ^ 3 / L := add_le_add hc₃ (hc₄.trans h45)
      _ = 5 * δ ^ 3 / L := by ring
  · calc
      -(9 * δ ^ 4 / L) ≤ -(δ ^ 4 / L) := by
        rw [neg_le_neg_iff]
        apply div_le_div_of_nonneg_right _ hL.le
        linarith only [show 0 ≤ δ ^ 4 by positivity]
      _ ≤ 2 * pdeltaIACB δ - δ ^ 3 / L := by linarith only [hIlower, hc₅, hc₄']
  · calc
      2 * pdeltaIACB δ - δ ^ 3 / L ≤
        δ ^ 5 / ((1 - δ ^ 2) * L) + δ ^ 4 / ((1 - δ) ^ 3 * L) := by
          linarith only [hIupper]
      _ ≤ δ ^ 4 / L + 8 * δ ^ 4 / L := add_le_add hc₅' hc₄
      _ = 9 * δ ^ 4 / L := by ring

open Filter Topology in
/-- The two printed asymptotic orders on the positive side of zero. -/
theorem pdelta_asymptotics :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun δ => pdeltaICAB δ - δ ^ 2 / (2 * Real.log 2)) (fun δ => δ ^ 3) ∧
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ))
      (fun δ => 2 * pdeltaIACB δ - δ ^ 3 / Real.log 2) (fun δ => δ ^ 4) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound (5 / Real.log 2) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with δ hδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hδ.1 3)]
    convert (pdelta_remainder_bounds hδ.1 hδ.2).1 using 1
    ring
  · refine Asymptotics.IsBigO.of_bound (9 / Real.log 2) ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with δ hδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hδ.1 4)]
    convert (pdelta_remainder_bounds hδ.1 hδ.2).2 using 1
    ring

/-- Proposition 1(2) as a counterexample to every linear robustness bound
    on an actual four-qubit state. -/
theorem refute_linear_robustness_four_qubit (κ₁ κ₂ κ₃ : ℝ) :
    ∃ ρ : FourPartyState 2,
      let h := quantumEntropyVec ρ
      κ₁ * cmiOf h {0} {2} {1} + κ₂ * cmiOf h {1} {2} {0} +
        κ₃ * cmiOf h {0} {1} {3} + miOf h {2} {3} - miOf h {2} {0, 1} < 0 := by
  obtain ⟨δ, h0, h1, hviol⟩ := refute_linear_robustness κ₁ κ₂ κ₃
  have hent : quantumEntropyVec (pdeltaState h0 h1) =
      subsetEntropyVec (pdeltaProbDist δ h0 h1) :=
    funext (quantumEntropyVec_diagState (pdeltaProbDist δ h0 h1))
  refine ⟨pdeltaState h0 h1, ?_⟩
  dsimp only
  rw [hent]
  obtain ⟨hCD, hABD, hCAB, hACB, hBCA⟩ := pdelta_subsetEntropyVec_identities h0 h1
  rwa [hCD, hABD, hCAB, hACB, hBCA]

/-- Proposition 1(2) for a modulus required to hold on every four-qubit state. -/
theorem modulus_lower_bound_four_qubit (ω : ℝ → ℝ)
    (hω : ∀ ρ : FourPartyState 2,
      let h := quantumEntropyVec ρ
      miOf h {2} {0, 1} - miOf h {2} {3} ≤
        ω (cmiOf h {0} {2} {1} + cmiOf h {1} {2} {0} + cmiOf h {0} {1} {3})) :
    ∀ η > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ →
      ((8 * Real.log 2) ^ (-(1 : ℝ) / 3) - η) * ε ^ ((2 : ℝ) / 3) ≤ ω ε := by
  apply modulus_lower_bound
  intro δ h0 h1
  have hent : quantumEntropyVec (pdeltaState h0 h1) =
      subsetEntropyVec (pdeltaProbDist δ h0 h1) :=
    funext (quantumEntropyVec_diagState (pdeltaProbDist δ h0 h1))
  have h := hω (pdeltaState h0 h1)
  dsimp only at h
  rw [hent] at h
  obtain ⟨hCD, hABD, hCAB, hACB, hBCA⟩ := pdelta_subsetEntropyVec_identities h0 h1
  rwa [hCD, hABD, hCAB, hACB, hBCA, sub_zero, add_zero, ← two_mul] at h

end
end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
