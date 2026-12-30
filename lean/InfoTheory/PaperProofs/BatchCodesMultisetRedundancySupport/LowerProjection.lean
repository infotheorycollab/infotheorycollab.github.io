import InfoTheory.PaperProofs.BatchCodesMultisetRedundancySupport.Lower
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.CharP.Frobenius

open Finset Module Lean MvPolynomial
open scoped Classical
noncomputable section
namespace InfoTheory.PaperProofs.BatchLower
variable {F : Type*} [Field F] {H : Type*} [DecidableEq H] [Fintype H] {p : ℕ}

def project (p : ℕ) (w : H → F) : MvPolynomial H F →ₗ[F] F :=
  (basisMonomials H F).constr F fun d =>
    if ∀ h, p ∣ d h then eval w (monomial d 1) else 0

lemma project_mono (p : ℕ) (w : H → F) (d : H →₀ ℕ) (a : F) :
    project p w (monomial d a) = if ∀ h, p ∣ d h then eval w (monomial d a) else 0 := by
  have h : monomial d a = a • (basisMonomials H F d) := by
    rw [coe_basisMonomials, ← map_smul, smul_eq_mul,mul_one]
  rw [h,map_smul]
  unfold project
  rw [Basis.constr_basis, coe_basisMonomials, smul_eq_mul]
  split <;> simp [eval_monomial]

lemma project_pow (p : ℕ) (w : H → F) (h : H) (Q : MvPolynomial H F) :
    project p w (X h ^ p * Q) = w h ^ p * project p w Q := by
  rw [Q.as_sum,mul_sum,map_sum,map_sum,mul_sum]
  apply sum_congr rfl
  intro d _
  have he : (∀ j, p ∣ (Finsupp.single h p + d) j) ↔ ∀ j, p ∣ d j := by
    apply forall_congr'
    intro j
    by_cases hj : h = j <;> simp [Finsupp.single_apply,hj]
  rw [X_pow_eq_monomial,monomial_mul_monomial,project_mono,project_mono,
    ← monomial_mul_monomial, ← X_pow_eq_monomial]
  by_cases hh : ∀ j, p ∣ d j
  · rw [if_pos (he.mpr hh), if_pos hh,map_mul,map_pow,eval_X]
  · rw [if_neg (mt he.mp hh), if_neg hh,mul_zero]

lemma project_single (hp : 1 < p) (w : H → F) (h : H) (Q : MvPolynomial H F)
    (hq : h ∉ Q.vars) : project p w (X h * Q) = 0 := by
  rw [Q.as_sum,mul_sum,map_sum]
  apply sum_eq_zero
  intro d hd
  rw [← pow_one (X h : MvPolynomial H F),X_pow_eq_monomial,monomial_mul_monomial,project_mono]
  apply if_neg
  intro he
  have he' := he h
  simp [mem_support_notMem_vars_zero hd hq] at he'
  omega

def form (a : H → F) : MvPolynomial H F := ∑ h, C (a h) * X h

lemma form_vars {a : H → F} {h : H} (hm : h ∈ (form a).vars) : a h ≠ 0 := by
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp (vars_sum_subset univ (fun i => C (a i) * X i) hm)
  have he : h = j := by simpa using vars_mul _ _ hj
  subst j
  intro ha
  simp [ha] at hj

lemma form_pow [Fact p.Prime] [CharP F p] (a w : H → F) (Q : MvPolynomial H F) :
    project p w (form a ^ p * Q) = (∑ h, a h * w h) ^ p * project p w Q := by
  change project p w (frobenius _ p (form a) * Q) = frobenius F p _ * _
  unfold form
  rw [map_sum,map_sum,sum_mul,map_sum,sum_mul]
  apply sum_congr rfl
  intro h _
  rw [map_mul (frobenius _ p),map_mul (frobenius F p)]
  simp only [frobenius_def, ← map_pow, mul_assoc, ← smul_eq_C_mul,
    smul_mul_assoc,map_smul, project_pow, smul_eq_mul]

lemma form_sub (a b : H → F) : form (a-b) = form a - form b := by
  simp [form,sub_mul,sum_sub_distrib]

lemma form_vanish (hp : 1 < p) (w b : H → F) (Q : MvPolynomial H F)
    (hq : ∀ h, b h ≠ 0 → h ∉ Q.vars) : project p w (form b * Q) = 0 := by
  rw [form,sum_mul,map_sum]
  apply sum_eq_zero
  intro h _
  by_cases h0 : b h = 0
  · simp [h0]
  rw [mul_assoc,← smul_eq_C_mul,map_smul,project_single hp _ _ _ (hq h h0),smul_zero]

lemma discard {J : Type*} [Fintype J] [DecidableEq J] (hp : 1 < p)
    (w : H → F) (a b : J → H → F)
    (ha : ∀ i j h, b i h ≠ 0 → a j h = 0)
    (hb : ∀ i j, i ≠ j → ∀ h, b i h ≠ 0 → b j h = 0) :
    project p w (∏ j, form (a j-b j)) = project p w (∏ j, form (a j)) := by
  let v (S : Finset J) (j : J) := if j ∈ S then a j - b j else a j
  suffices ∀ S : Finset J, project p w (∏ j, form (v S j)) =
      project p w (∏ j, form (a j)) by simpa [v] using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [v]
  | @insert i S hi ih =>
    rw [← ih, ← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ
      (fun j => form (v S j)) (mem_univ i)]
    have hprod : (∏ j ∈ univ.erase i, form (v (insert i S) j)) =
        ∏ j ∈ univ.erase i, form (v S j) := by
      exact prod_congr rfl fun j hj => by simp [v,(mem_erase.mp hj).1]
    rw [hprod, show v (insert i S) i = a i - b i by simp [v],
      show v S i = a i by simp [v,hi],form_sub,sub_mul,map_sub]
    rw [form_vanish hp w (b i),sub_zero]
    intro h hbi hm
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp (vars_prod (fun j => form (v S j)) hm)
    exact form_vars hj' (by by_cases hS : j ∈ S <;> simp [v,hS,ha i j h hbi,hb i j (mem_erase.mp hj).1.symm h hbi])

lemma form_pow_prod [Fact p.Prime] [CharP F p] {J : Type*} (s : Finset J)
    (a : J → H → F) (w : H → F) :
    project p w (∏ i ∈ s, (form (a i))^p) = ∏ i ∈ s, (∑ h, a i h * w h)^p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    simpa using project_mono p w 0 1
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi, form_pow,ih]

run_cmd do
  for result in [``project_mono, ``project_pow, ``project_single, ``form_vars, ``form_pow,
      ``form_sub, ``form_vanish, ``discard, ``form_pow_prod] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BatchLower
