module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.TheoremOne

@[expose] public section
/-! Binary experiments with unnormalized branches and arbitrary nonnegative priors. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker
variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

theorem reindex_optimum {H : Op ι} (e : κ ≃ ι) {x : ℝ}
    (h : Optimum (H.submatrix e e) x) : Optimum H x := by
  have ht (M : Op ι) : (M.submatrix e e).trace = M.trace :=
    Equiv.sum_comp e (fun i => M i i)
  constructor
  · intro T he
    have hu := h.1 _ (compress_effect he e.injective)
    rwa [submatrix_mul_equiv,ht] at hu
  · obtain ⟨T,hT,he⟩ := h.2
    refine ⟨_,compress_effect hT e.symm.injective,?_⟩
    rw [← ht, ← submatrix_mul_equiv _ _ _ e, submatrix_submatrix]
    rw [show e.symm ∘ e = id by ext; simp, submatrix_id_id]
    exact he

structure Experiment (ι : Type) where
  r : Op ι
  s : Op ι

namespace Experiment

variable (X : Experiment ι) (Y : Experiment κ) (Z : Experiment ν)

def Valid := State X.r ∧ State X.s
def H (a b : ℝ) := (a : ℂ) • X.r - (b : ℂ) • X.s
def Score (a b x : ℝ) := Optimum (X.H a b) x
def swap : Experiment ι := ⟨X.s,X.r⟩
def times : Experiment (ι × κ) := ⟨X.r ⊗ₖ Y.r, X.s ⊗ₖ Y.s⟩
def branch (a b : ℝ) : Experiment ι := ⟨(a : ℂ) • X.r,(b : ℂ) • X.s⟩
def plus : Experiment (ι ⊕ κ) := ⟨joinOp X.r Y.r,joinOp X.s Y.s⟩
def mix (a : ℝ) := (X.branch (1-a) (1-a)).plus (Y.branch a a)
def unit : Experiment Unit := ⟨1,1⟩

variable {X Y Z} {a b c d x y : ℝ}

omit [DecidableEq ι] in
theorem Valid.swap (h : X.Valid) : X.swap.Valid := ⟨h.2,h.1⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem Valid.times (h : X.Valid) (j : Y.Valid) : (X.times Y).Valid := by
  exact ⟨⟨h.1.1.kronecker j.1.1, by simp [Experiment.times,trace_kronecker,h.1.2,j.1.2]⟩,
    ⟨h.2.1.kronecker j.2.1, by simp [Experiment.times,trace_kronecker,h.2.2,j.2.2]⟩⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem Valid.mix (h : X.Valid) (j : Y.Valid) (ha : 0 ≤ a) (hu : a ≤ 1) :
    (X.mix Y a).Valid := by
  have h₁ : (0 : ℂ) ≤ ((1-a : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hu
  have h₂ : (0 : ℂ) ≤ a := by exact_mod_cast ha
  exact ⟨⟨join_psd (h.1.1.smul h₁) (j.1.1.smul h₂),
      by simp [Experiment.mix, plus, branch, join_trace, h.1.2, j.1.2]⟩,
    ⟨join_psd (h.2.1.smul h₁) (j.2.1.smul h₂),
      by simp [Experiment.mix, plus, branch, join_trace, h.2.2, j.2.2]⟩⟩

theorem unit_valid : unit.Valid :=
  ⟨⟨PosSemidef.one,by simp [unit]⟩,⟨PosSemidef.one,by simp [unit]⟩⟩

theorem Score.scale (h : X.Score a b x) (hc : 0 ≤ c) : X.Score (c*a) (c*b) (c*x) := by
  have ho := scale_optimum hc h
  simpa only [Score,H,smul_sub,smul_smul,Complex.ofReal_mul] using ho

theorem Score.of_one (h : X.Score 1 b x) (ha : 0 ≤ a) : X.Score a (a*b) (a*x) := by
  simpa only [mul_one] using h.scale ha

theorem Score.reverse (h : X.Score a b x) (hv : X.Valid) :
    X.swap.Score b a (x-(a-b)) := by
  have ht : (X.H a b).trace.re = a-b := by
    simp [H,trace_sub,trace_smul,hv.1.2,hv.2.2]
  have ho := reverse_optimum h
  rw [ht,H,neg_sub] at ho
  exact ho

theorem Valid.left (h : X.Valid) (ha : 0 ≤ a) : X.Score a 0 a := by
  have ho := psd_optimum (h.1.1.smul (show (0 : ℂ) ≤ a by exact_mod_cast ha))
  simpa [Score,H,h.1.2] using ho

theorem Valid.right (h : X.Valid) (ha : 0 ≤ a) : X.Score 0 a 0 := by
  have ho := neg_optimum (h.2.1.smul (show (0 : ℂ) ≤ a by exact_mod_cast ha))
  simpa [Score,H] using ho

theorem Score.plus (h : X.Score a b x) (j : Y.Score a b y) :
    (X.plus Y).Score a b (x+y) := by
  have he : (X.plus Y).H a b = joinOp (X.H a b) (Y.H a b) := by
    ext i j
    cases i <;> cases j <;> simp [H,Experiment.plus,joinOp]
  rw [Score,he]
  exact join_optimum h j

theorem Score.branch (h : X.Score (a*c) (b*d) x) : (X.branch c d).Score a b x := by
  simpa only [Experiment.branch,Score,H,smul_smul,Complex.ofReal_mul] using h

theorem Score.mix (h : X.Score a b x) (j : Y.Score a b y) (hc : 0 ≤ c) (hu : c ≤ 1) :
    (X.mix Y c).Score a b ((1-c)*x+c*y) := by
  apply Score.plus
  · apply Score.branch
    rw [mul_comm a, mul_comm b]
    exact h.scale (sub_nonneg.mpr hu)
  · apply Score.branch
    rw [mul_comm a, mul_comm b]
    exact j.scale hc

theorem Score.comm (h : (X.times Y).Score a b x) : (Y.times X).Score a b x := by
  apply reindex_optimum (Equiv.prodComm ι κ)
  have he : ((Y.times X).H a b).submatrix (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) =
      (X.times Y).H a b := by
    ext i j
    simp [H,times,mul_comm]
  rw [he]
  exact h

theorem Score.times_plus (h : (X.times Z).Score a b x) (j : (Y.times Z).Score a b y) :
    ((X.plus Y).times Z).Score a b (x+y) := by
  apply reindex_optimum (Equiv.sumProdDistrib ι κ ν).symm
  let e := (Equiv.sumProdDistrib ι κ ν).symm
  have he : (((X.plus Y).times Z).H a b).submatrix e e =
      joinOp ((X.times Z).H a b) ((Y.times Z).H a b) := by
    ext i j
    cases i <;> cases j <;> simp [H,times,Experiment.plus,joinOp,e]
  rw [he]
  exact join_optimum h j

theorem Score.times_branch (h : (X.times Y).Score (a*c) (b*d) x) :
    ((X.branch c d).times Y).Score a b x := by
  simpa only [Experiment.branch,Score,H,times,smul_kronecker,smul_smul,
    Complex.ofReal_mul] using h

theorem Score.times_mix (h : (X.times Z).Score a b x) (j : (Y.times Z).Score a b y)
    (hc : 0 ≤ c) (hu : c ≤ 1) : ((X.mix Y c).times Z).Score a b ((1-c)*x+c*y) := by
  apply Score.times_plus
  · apply Score.times_branch
    rw [mul_comm a, mul_comm b]
    exact h.scale (sub_nonneg.mpr hu)
  · apply Score.times_branch
    rw [mul_comm a, mul_comm b]
    exact j.scale hc

theorem Score.times_unit (h : X.Score a b x) : (unit.times X).Score a b x := by
  apply reindex_optimum (Equiv.punitProd ι).symm
  have he : ((unit.times X).H a b).submatrix (Equiv.punitProd ι).symm
      (Equiv.punitProd ι).symm = X.H a b := by
    ext i j
    simp [unit,times,H]
  rw [he]
  exact h

theorem Score.square {t : ℝ} (h : Optimum (tensor 2 X.r - (t : ℂ) • tensor 2 X.s) x) :
    (X.times X).Score 1 t x := by
  apply reindex_optimum (finTwoArrowEquiv ι)
  have he : ((X.times X).H 1 t).submatrix (finTwoArrowEquiv ι) (finTwoArrowEquiv ι) =
      tensor 2 X.r - (t : ℂ) • tensor 2 X.s := by
    ext i j
    simp [times,H,tensor,Fin.prod_univ_two]
  rw [he]
  exact h

end Experiment

open Lean in
run_cmd do
  for n in #[``Experiment.Score.times_mix, ``Experiment.Score.square, ``Experiment.Valid.times,
      ``Experiment.Score.reverse, ``Experiment.Score.times_unit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Conditioning a test on a randomized-response or exclusive classical output. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition.Experiment
open Matrix
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {X : Experiment ι} {Y : Experiment κ} {a b c d x y g s : ℝ}

def high (g : ℝ) := g/(g+1)
def low (g : ℝ) := 1/(g+1)
def rr (g : ℝ) := (unit.branch (high g) (low g)).plus (unit.branch (low g) (high g))
def flagged (X : Experiment ι) (c d : ℝ) :=
  (X.branch c d).plus ((unit.branch 0 (1-d)).plus (unit.branch (1-c) 0))
def canonical (g s : ℝ) := (rr g).flagged s s

omit [DecidableEq ι] in
theorem Valid.flagged (h : X.Valid) (hc : 0 ≤ c) (hc' : c ≤ 1) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (X.flagged c d).Valid := by
  have h1 : (0 : ℂ) ≤ c := by exact_mod_cast hc
  have h2 : (0 : ℂ) ≤ d := by exact_mod_cast hd
  have h3 : (0 : ℂ) ≤ ((1-c : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hc'
  have h4 : (0 : ℂ) ≤ ((1-d : ℝ) : ℂ) := by exact_mod_cast sub_nonneg.mpr hd'
  have h0 : (0 : ℂ) ≤ ((0 : ℝ) : ℂ) := by simp
  refine ⟨⟨join_psd (h.1.1.smul h1) (join_psd (unit_valid.1.1.smul h0)
    (unit_valid.1.1.smul h3)),?_⟩,⟨join_psd (h.2.1.smul h2)
      (join_psd (unit_valid.2.1.smul h4) (unit_valid.2.1.smul h0)),?_⟩⟩ <;>
    simp [Experiment.flagged,branch,plus,join_trace,h.1.2,h.2.2,unit]

theorem Score.flagged (h : X.Score (a*c) (b*d) x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : c ≤ 1) (hd : d ≤ 1) : (X.flagged c d).Score a b (x+a*(1-c)) := by
  have hL : unit.Score (a*0) (b*(1-d)) 0 := by
    rw [mul_zero]
    exact unit_valid.right (mul_nonneg hb (sub_nonneg.mpr hd))
  have hR : unit.Score (a*(1-c)) (b*0) (a*(1-c)) := by
    rw [mul_zero]
    exact unit_valid.left (mul_nonneg ha (sub_nonneg.mpr hc))
  simpa only [zero_add,Experiment.flagged] using h.branch.plus (hL.branch.plus hR.branch)

theorem Score.times_flagged (h : (X.times Y).Score (a*c) (b*d) x) (hy : Y.Valid)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ 1) (hd : d ≤ 1) :
    ((X.flagged c d).times Y).Score a b (x+a*(1-c)) := by
  have hL : Y.Score (a*0) (b*(1-d)) 0 := by
    rw [mul_zero]
    exact hy.right (mul_nonneg hb (sub_nonneg.mpr hd))
  have hR : Y.Score (a*(1-c)) (b*0) (a*(1-c)) := by
    rw [mul_zero]
    exact hy.left (mul_nonneg ha (sub_nonneg.mpr hc))
  simpa only [zero_add,Experiment.flagged] using h.times_branch.times_plus
    (hL.times_unit.times_branch.times_plus hR.times_unit.times_branch)

theorem rr_valid (hg : 0 < g) : (rr g).Valid := by
  have h1 : (0 : ℂ) ≤ high g := by exact_mod_cast (by unfold high; positivity : 0 ≤ high g)
  have h2 : (0 : ℂ) ≤ low g := by exact_mod_cast (by unfold low; positivity : 0 ≤ low g)
  have h : high g+low g = 1 := by unfold high low; field_simp
  refine ⟨⟨join_psd (unit_valid.1.1.smul h1) (unit_valid.1.1.smul h2),?_⟩,
    ⟨join_psd (unit_valid.2.1.smul h2) (unit_valid.2.1.smul h1),?_⟩⟩
  · simpa [rr,plus,branch,unit,join_trace] using congrArg Complex.ofReal h
  · simpa [rr,plus,branch,unit,join_trace,add_comm] using congrArg Complex.ofReal h

theorem unit_zero (hab : a ≤ b) : unit.Score a b 0 := by
  have he : unit.H a b = -(((b-a : ℝ) : ℂ) • (1 : Op Unit)) := by
    rw [H, Complex.ofReal_sub, sub_smul, neg_sub]
    rfl
  unfold Score
  rw [he]
  exact neg_optimum (PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr hab :
    (0 : ℂ) ≤ ((b-a : ℝ) : ℂ)))

theorem rr_tail (hg : 1 ≤ g) (h : a*g ≤ b) (ha : 0 ≤ a) :
    (rr g).Score a b 0 ∧ (rr g).swap.Score a b 0 := by
  have hg0 : 0 < g := by linarith
  have h' : a ≤ b*g := by
    have hab : a ≤ b := by nlinarith
    nlinarith
  have h1 : a*high g ≤ b*low g := by
    unfold high low
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right h (by positivity)
  have h2 : a*low g ≤ b*high g := by
    unfold high low
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right h' (by positivity)
  have hL := (unit_zero h1).branch
  have hR := (unit_zero h2).branch
  constructor
  · simpa only [add_zero,rr] using hL.plus hR
  · have he : (rr g).swap =
        (unit.branch (low g) (high g)).plus (unit.branch (high g) (low g)) := rfl
    rw [he]
    simpa only [add_zero] using hR.plus hL

theorem rr_step (h : X.Score (a*g) b x) (j : X.Score a (b*g) y) (hg : 0 < g) :
    ((rr g).times X).Score a b ((x+y)/(g+1)) := by
  have hl : 0 ≤ low g := by unfold low; positivity
  have he : high g = low g*g := by unfold high low; ring
  have h1 : X.Score (a*high g) (b*low g) (low g*x) := by
    rw [he, mul_left_comm a, mul_comm b]
    exact h.scale hl
  have h2 : X.Score (a*low g) (b*high g) (low g*y) := by
    rw [he, mul_left_comm b, mul_comm a]
    exact j.scale hl
  rw [show (x+y)/(g+1) = low g*x + low g*y by unfold low; ring]
  exact h1.times_unit.times_branch.times_plus h2.times_unit.times_branch

/-- At the equal-prior threshold, matching both local inequalities exactly
suffices for a mixed quantum/classical product to meet the benchmark. -/
theorem rr_match (hv : X.Valid) (hf : X.Score 1 g (1-s)) (hr : X.swap.Score 1 g (1-s))
    (hg : 0 < g) : ((rr g).times X).Score 1 1 (1-2*s/(g+1)) := by
  have h : X.Score (1*g) 1 (1-s-(1-g)) := by rw [one_mul]; exact hr.reverse hv.swap
  have j : X.Score 1 (1*g) (1-s) := by rw [one_mul]; exact hf
  convert rr_step h j hg using 1
  field_simp
  ring

theorem rr_match_tail (hg : 0 < g) {t : ℝ} (ht : g^2 ≤ t) (hg1 : 1 ≤ g)
    (h : ∀ u, g ≤ u → X.Score 1 u (1-s)) :
    ((rr g).swap.times X).Score 1 t (1-s) := by
  have hl : 0 ≤ low g := by unfold low; positivity
  have hh : 0 ≤ high g := by unfold high; positivity
  have he : high g = low g*g := by unfold high low; ring
  have h1 : X.Score (1*low g) (t*high g) (low g*(1-s)) := by
    have hu : g ≤ t*g := by nlinarith [mul_nonneg (show 0 ≤ t-1 by nlinarith) hg.le]
    rw [one_mul, he, mul_left_comm t]
    exact (h _ hu).of_one hl
  have h2 : X.Score (1*high g) (t*low g) (high g*(1-s)) := by
    have hu : g ≤ t/g := by rw [le_div_iff₀ hg]; nlinarith
    rw [one_mul, show t*low g = high g*(t/g) by rw [he]; field_simp]
    exact (h _ hu).of_one hh
  rw [show 1-s = low g*(1-s)+high g*(1-s) by unfold low high; field_simp; ring]
  rw [show (rr g).swap = (unit.branch (low g) (high g)).plus (unit.branch (high g) (low g)) from rfl]
  exact h1.times_unit.times_branch.times_plus h2.times_unit.times_branch

open Lean in
run_cmd do
  for n in #[``rr_step, ``rr_match, ``rr_match_tail, ``Score.times_flagged, ``rr_tail] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition.Experiment
end

/-! Five-dimensional randomized-response lift with unequal additive parameters. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment
open scoped Matrix MatrixOrder ComplexOrder Kronecker

def qpair (s p q w z : ℝ) : Experiment Trit := ⟨qR p q, qS s w z⟩
def five (g s p q w z a : ℝ) := (rr g).mix (qpair s p q w z) a

variable {g s p q w z a b t : ℝ}

theorem Family.qvalid (h : Family g s p q w z) : (qpair s p q w z).Valid := h.states

theorem Family.qforward (h : Family g s p q w z) :
    (qpair s p q w z).Score 1 g (1-s) := by
  simpa [Score,H,qpair] using h.forward_exact

theorem Family.qreverse (h : Family g s p q w z) {u : ℝ} (hu : g ≤ u) :
    (qpair s p q w z).swap.Score 1 u (1-s) := by
  simpa [Score,H,qpair,swap] using h.reverse_exact hu

theorem Family.five_local (h : Family g s p q w z) (ha : 0 ≤ a) (hu : a ≤ 1) :
    let X := five g s p q w z a
    X.Valid ∧ X.Score 1 g (a*(1-s)) ∧ X.swap.Score 1 g (a*(1-s)) := by
  intro X
  have hg := h.hg
  have hv := rr_valid (by linarith : 0 < g)
  obtain ⟨hL,hR⟩ := rr_tail hg.le (by simp : 1*g ≤ g) zero_le_one
  refine ⟨hv.mix h.qvalid ha hu,?_,?_⟩
  · simpa only [mul_zero,zero_add] using! hL.mix h.qforward ha hu
  · simpa only [mul_zero,zero_add] using! hR.mix (h.qreverse le_rfl) ha hu

theorem Family.five_exact (h : Family g s p q w z)
    (ha : 0 ≤ a) (hau : a ≤ 1) (hb : 0 ≤ b) (hbu : b ≤ 1)
    {x : ℝ} (hx : Optimum (difference 2 s p q w z 1) x) :
    let X := five g s p q w z a
    let Y := five g s p q w z b
    let y := 1-2*(1-a*(1-s))*(1-b*(1-s))/(g+1) + a*b*(x-classicalTwo g (1-s))
    (X.times Y).Score 1 1 y ∧ (X.swap.times Y.swap).Score 1 1 y := by
  intro X Y y
  have hg := h.hg
  have hg0 : 0 < g := by linarith
  have hq : ((qpair s p q w z).times (qpair s p q w z)).Score 1 1 x :=
    Score.square (X := qpair s p q w z) hx
  have hmix := rr_match h.qvalid h.qforward (h.qreverse le_rfl) hg0
  obtain ⟨hL,hR⟩ := rr_tail hg.le (by simp : 1*g ≤ g) zero_le_one
  have hrr := rr_match (s := 1) (rr_valid hg0) (by simpa using hL) (by simpa using hR) hg0
  have he : (X.times Y).Score 1 1 y := by
    have hh := (hrr.times_mix hmix.comm hb hbu).comm.times_mix
      (hmix.times_mix hq hb hbu).comm ha hau
    unfold y
    rw [classical_formula hg h.hs h.hu]
    convert hh using 1 <;> first | rfl | (field_simp; ring)
  have hv := (h.five_local ha hau).1.times (h.five_local hb hbu).1
  exact ⟨he,by simpa only [sub_self,sub_zero] using! he.reverse hv⟩

theorem Family.five_tail (h : Family g s p q w z)
    (ha : 0 ≤ a) (hau : a ≤ 1) (hb : 0 ≤ b) (hbu : b ≤ 1) (ht : g^2 ≤ t) :
    let X := five g s p q w z a
    let Y := five g s p q w z b
    (X.swap.times Y.swap).Score 1 t (1-(1-a*(1-s))*(1-b*(1-s))) := by
  intro X Y
  have hg := h.hg
  have hg0 : 0 < g := by linarith
  have hq : ((qpair s p q w z).swap.times (qpair s p q w z).swap).Score 1 t (1-s^2) :=
    Score.square (X := (qpair s p q w z).swap) (h.reverse_all 2 ht)
  have hmix := rr_match_tail hg0 ht hg.le (X := (qpair s p q w z).swap)
    (fun _ hu => h.qreverse hu)
  have hrr := rr_match_tail hg0 ht hg.le (s := 1) (X := (rr g).swap) (by
    intro u hu
    simpa using (rr_tail hg.le (by simpa using hu : 1*g ≤ u) zero_le_one).2)
  have hh := (hrr.times_mix hmix.comm hb hbu).comm.times_mix
    (hmix.times_mix hq hb hbu).comm ha hau
  change (((rr g).swap.mix (qpair s p q w z).swap a).times
    ((rr g).swap.mix (qpair s p q w z).swap b)).Score 1 t _
  convert hh using 1
  ring

open Lean in
run_cmd do
  for n in #[``Family.five_local, ``Family.five_exact, ``Family.five_tail] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
