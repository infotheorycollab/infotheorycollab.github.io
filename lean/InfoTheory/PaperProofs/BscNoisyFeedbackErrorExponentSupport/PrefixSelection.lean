import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.KSMoment
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PrefixScore

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {I Ω : Type} [Fintype I]

structure Selectable (F : I → Ω → ℝ) : Prop where
  bounded : ∀ i x, |F i x| ≤ 1
  choose : ∀ w : I → ℝ, (∀ i, 0 ≤ w i) → ∃ x, ∑ i, w i*F i x ≤ 0

theorem exp_chord {x : ℝ} (hx : |x| ≤ 1) (t : ℝ) :
    exp (t*x) ≤ cosh t + sinh t * x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1+x)/2 by linarith) (show 0 ≤ (1-x)/2 by linarith)
    (show (1+x)/2 + (1-x)/2 = 1 by ring)
  simp only [smul_eq_mul] at h
  rw [cosh_eq,sinh_eq]
  convert h using 1 <;> ring_nf

theorem select_one {F : I → Ω → ℝ} (h : Selectable F) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ x, ∑ i, w i*exp (t*F i x) ≤ exp (t^2/2)*(∑ i, w i) := by
  obtain ⟨x,hx⟩ := h.choose w hw
  refine ⟨x,?_⟩
  calc
    _ ≤ ∑ i, w i*(cosh t+sinh t*F i x) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_chord (h.bounded i x) t) (hw i)
    _ = cosh t * (∑ i, w i) + sinh t * (∑ i, w i*F i x) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (sinh_nonneg_iff.mpr ht) hx)).trans (mul_le_mul_of_nonneg_right
        (cosh_le_exp_half_sq t) (Finset.sum_nonneg fun i _ => hw i))

theorem select_many {F : I → Ω → ℝ} (h : Selectable F) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ u : Fin n → Ω, ∑ i, exp (t*∑ j, F i (u j)) ≤ (Fintype.card I:ℝ)*exp (n*(t^2/2)) := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu⟩ := ih
    obtain ⟨x,hx⟩ := select_one h (fun i => exp (t*∑ j, F i (u j)))
      (fun _ => (exp_pos _).le) ht
    refine ⟨Fin.cons x u,?_⟩
    refine le_trans ?_ (le_trans (hx.trans (mul_le_mul_of_nonneg_left hu (exp_pos _).le)) ?_)
    · apply Finset.sum_le_sum
      intro i _
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_add,exp_add]
      exact (mul_comm _ _).le
    · rw [Nat.cast_succ,add_mul,one_mul,exp_add]
      exact le_of_eq (by ring)

theorem select_uniform {F : I → Ω → ℝ} (h : Selectable F) (n : ℕ)
    {t : ℝ} (ht : 0 < t) {L : ℝ} (hL : (Fintype.card I:ℝ) ≤ exp L) :
    ∃ u : Fin n → Ω, ∀ i, ∑ j, F i (u j) ≤ L/t + n*t/2 := by
  obtain ⟨u,hu⟩ := select_many h n ht.le
  refine ⟨u,fun i => ?_⟩
  have hi := (Finset.single_le_sum (s:=Finset.univ)
    (f:=fun a => exp (t*∑ j, F a (u j))) (fun _ _ => (exp_pos _).le)
    (Finset.mem_univ i)).trans (hu.trans (mul_le_mul_of_nonneg_right hL (exp_pos _).le))
  rw [← exp_add,exp_le_exp] at hi
  rw [← sub_le_iff_le_add,le_div_iff₀ ht]
  linarith

end
open Lean Elab Command in
run_cmd do
  for result in #[``exp_chord,``select_one,``select_many,``select_uniform] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

variable {M : ℕ}

abbrev PrefixTest (M : ℕ) := Bool × Bool × Fin M × Fin M × Fin M × Fin M

def rowTest (a : PrefixTest M) (x : Word M) :=
  let (s,f,i,j,k,l) := a
  if i=j then (0:ℝ) else
    bitSign s * (if f then
      if i=k ∨ i=l then 0 else bitSign (x k)*bitSign (x l) else 1) *
      (bitSign (x i)*bitSign (x j))

def toggleWord (i : Fin M) (x : Word M) : Word M := fun k => if i=k then !(x k) else x k

def toggleEquiv (i : Fin M) : Word M ≃ Word M where
  toFun := toggleWord i
  invFun := toggleWord i
  left_inv x := by funext k; by_cases h : i=k <;> simp [toggleWord,h]
  right_inv x := by funext k; by_cases h : i=k <;> simp [toggleWord,h]

theorem sign_flip (b : Bool) : bitSign (!b) = -bitSign b := by cases b <;> norm_num [bitSign]
theorem abs_sign (b : Bool) : |bitSign b| = 1 := by cases b <;> norm_num [bitSign]

theorem row_zero (a : PrefixTest M) : ∑ x, rowTest a x = 0 := by
  rcases a with ⟨s,f,i,j,k,l⟩
  let F := rowTest (s,f,i,j,k,l)
  have h (x) : F (toggleEquiv i x) = -F x := by
    by_cases hij : i=j
    · simp [F,rowTest,hij]
    cases f
    · simp [F,rowTest,hij,toggleEquiv,toggleWord,sign_flip]
    by_cases h : i=k ∨ i=l
    · simp [F,rowTest,hij,h]
    push Not at h
    simp [F,rowTest,hij,h.1,h.2,toggleEquiv,toggleWord,sign_flip]
  have e := Equiv.sum_comp (toggleEquiv i) F
  simp only [h,Finset.sum_neg_distrib] at e
  change ∑ x, F x = 0
  linarith

theorem row_selectable (M : ℕ) : Selectable (rowTest (M:=M)) := by
  constructor
  · rintro ⟨s,f,i,j,k,l⟩ x
    dsimp only [rowTest]
    split_ifs <;> simp [abs_mul,abs_sign]
  · intro w _
    by_contra! h
    have hp := Finset.sum_pos (s:=Finset.univ) (fun x _ => h x) Finset.univ_nonempty
    rw [Finset.sum_comm] at hp
    simp only [← Finset.mul_sum,row_zero,mul_zero,Finset.sum_const_zero] at hp
    exact lt_irrefl _ hp

theorem flat_prefix (M m : ℕ) {t L : ℝ} (ht : 0 < t) (hL : 0 ≤ L)
    (hc : (4:ℝ)*M^4 ≤ exp L) :
    ∃ x : Fin M → Word m, FlatPrefix x (L/t + m*t/2) := by
  have he : (Fintype.card (PrefixTest M):ℝ) ≤ exp L := by
    convert hc using 1
    simp [PrefixTest]
    ring
  obtain ⟨u,hu⟩ := select_uniform (row_selectable M) m ht he
  refine ⟨fun i j => u j i,by positivity,?_,?_⟩
  · intro i j hij
    rw [abs_le]
    constructor
    · have h := hu (false,false,i,j,i,j)
      have hs : bitSign false = -1 := rfl
      simp only [rowTest,ite_eq_right hij,Bool.false_eq_true,↓reduceIte,hs,mul_one,neg_one_mul,
        Finset.sum_neg_distrib] at h
      exact neg_le.mp h
    · have hs : bitSign true = 1 := rfl
      simpa [signRow,rowTest,hij,hs] using hu (true,false,i,j,i,j)
  · intro i j k l hij hik hil
    rw [abs_le]
    constructor
    · have h := hu (false,true,i,j,k,l)
      have hs : bitSign false = -1 := rfl
      simp [rowTest,hij,hik,hil,hs,Finset.sum_neg_distrib] at h
      change -(L/t+m*t/2) ≤ ∑ a, bitSign (u a k)*bitSign (u a l)*(bitSign (u a i)*bitSign (u a j))
      linarith
    · have hs : bitSign true = 1 := rfl
      simpa [signRow,rowTest,hij,hik,hil,hs] using hu (true,true,i,j,k,l)

end
open Lean Elab Command in
run_cmd do
  for result in #[``row_zero,``row_selectable,``flat_prefix,``sign_flip,``abs_sign] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
