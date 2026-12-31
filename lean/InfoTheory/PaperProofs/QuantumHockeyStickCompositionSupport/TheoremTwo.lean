module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Four
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
/-! Stability of a strict separation under changes of threshold and multipliers. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Set Filter Topology Experiment
open scoped Matrix MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem effects_compact : IsCompact {T : Op ι | Effect T} := by
  have he : {T : Op ι | Effect T} = Icc 0 1 := by
    ext T
    simp only [Effect, mem_ofPred_eq, mem_Icc, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]
  rw [he]
  let := FiniteDimensional.proper ℝ (Op ι)
  refine (isCompact_closedBall (0 : Op ι) ‖(1 : Op ι)‖).of_isClosed_subset isClosed_Icc ?_
  intro T ht
  rw [Metric.mem_closedBall, dist_zero_right]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg ht.2 ht.1

theorem test_bounds {T R : Op ι} (ht : Effect T) (hr : State R) :
    0 ≤ (T*R).trace.re ∧ (T*R).trace.re ≤ 1 := by
  have h := positivePairing ht.2 hr.1
  rw [sub_mul,one_mul,trace_sub,hr.2,Complex.sub_re,Complex.one_re] at h
  exact ⟨positivePairing ht.1 hr.1, sub_nonneg.mp h⟩

def blend (A B : Op ι) (a : ℝ) := (a : ℂ) • A + ((1-a : ℝ) : ℂ) • B

omit [DecidableEq ι] in
theorem blend_state {A B : Op ι} (ha : State A) (hb : State B) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    State (blend A B a) := by
  refine ⟨(ha.1.smul (by exact_mod_cast h0 : (0 : ℂ) ≤ a)).add
    (hb.1.smul (by exact_mod_cast sub_nonneg.mpr h1 : (0 : ℂ) ≤ ((1-a : ℝ) : ℂ))),?_⟩
  simp [blend, trace_add, ha.2, hb.2]

def flexibility (g δ r : ℝ) := δ/(δ+max (g-r) 0)

theorem flex_bounds {g δ : ℝ} (hd : 0 < δ) (r : ℝ) :
    0 < flexibility g δ r ∧ flexibility g δ r ≤ 1 := by
  have h := le_max_right (g-r) 0
  unfold flexibility
  exact ⟨div_pos hd (by linarith), (div_le_one (by linarith : 0 < δ+max (g-r) 0)).mpr
    (by linarith)⟩

omit [DecidableEq ι] in
theorem blend_test (T A B : Op ι) (a : ℝ) :
    (T*blend A B a).trace.re = a*(T*A).trace.re+(1-a)*(T*B).trace.re := by
  simp [blend, mul_add, mul_smul_comm, trace_add, trace_smul]

theorem private_blend {g δ r : ℝ} {R S A : Op ι} (hs : State S) (ha : State A)
    (h : Private R S g δ) (hd : 0 < δ) (hr : 1 ≤ r) :
    Private (blend R A (flexibility g δ r)) (blend S A (flexibility g δ r)) r δ := by
  intro T ht
  have hu := h T ht
  simp only [mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hu ⊢
  rw [blend_test,blend_test]
  have hs' := test_bounds ht hs
  have ha' := (test_bounds ht ha).1
  let a := flexibility g δ r
  obtain ⟨ha0,ha1⟩ := flex_bounds (g := g) hd r
  have h₁ : (g-r)*(T*S).trace.re ≤ max (g-r) 0 := by
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hs'.1).trans
      (mul_le_of_le_one_right (le_max_right _ _) hs'.2)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hu h₁) ha0.le
  have h₃ := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hr)) ha'
  have h₄ : flexibility g δ r * (δ+max (g-r) 0) = δ :=
    div_mul_cancel₀ _ (add_pos_of_pos_of_nonneg hd (le_max_right _ _)).ne'
  linarith

def Admissible (X : Experiment ι) (g δ : ℝ) :=
  X.Valid ∧ Private X.r X.s g δ ∧ Private X.s X.r g δ

def adapted (X : Experiment ι) (g δ r : ℝ) : Experiment ι :=
  ⟨blend X.r X.r (flexibility g δ r),blend X.s X.r (flexibility g δ r)⟩

theorem admissible_near {g δ r : ℝ} {X : Experiment ι} (hx : Admissible X g δ)
    (hd : 0 < δ) (hr : 1 ≤ r) : Admissible (adapted X g δ r) r δ := by
  obtain ⟨h1,h2⟩ := flex_bounds (g := g) hd r
  exact ⟨⟨blend_state hx.1.1 hx.1.1 h1.le h2,blend_state hx.1.2 hx.1.1 h1.le h2⟩,
    private_blend hx.1.2 hx.1.1 hx.2.1 hd hr, private_blend hx.1.1 hx.1.1 hx.2.2 hd hr⟩

omit [DecidableEq ι] [Fintype ι] in
theorem adapted_self (X : Experiment ι) (g : ℝ) {δ : ℝ} (hd : 0 < δ) :
    adapted X g δ g = X := by
  simp [adapted, blend, flexibility, hd.ne']

open Lean in
run_cmd do
  for n in #[``effects_compact,``admissible_near,``adapted_self] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Strict gaps are stable under entrywise continuous perturbations. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Set Filter Topology Experiment
open scoped Matrix MatrixOrder ComplexOrder Kronecker

variable {U ι κ : Type} [TopologicalSpace U] {u : U}

def Varies (X : U → Experiment ι) (u : U) :=
  (∀ i j, ContinuousAt (fun z => (X z).r i j) u) ∧
  (∀ i j, ContinuousAt (fun z => (X z).s i j) u)

theorem Varies.times {X : U → Experiment ι} {Y : U → Experiment κ}
    (hx : Varies X u) (hy : Varies Y u) : Varies (fun z => (X z).times (Y z)) u := by
  exact ⟨fun i j => (hx.1 _ _).mul (hy.1 _ _), fun i j => (hx.2 _ _).mul (hy.2 _ _)⟩

theorem Varies.adapted (X : Experiment ι) {r : U → ℝ} (hr : ContinuousAt r u)
    {δ : ℝ} (hd : 0 < δ) : Varies (fun z => adapted X (r u) δ (r z)) u := by
  have hc : ContinuousAt (fun z => flexibility (r u) δ (r z)) u := by
    exact continuousAt_const.div (continuousAt_const.add
      ((continuousAt_const.sub hr).max continuousAt_const)) (by simp [hd.ne'])
  have h (A : Op ι) (i j : ι) :
      ContinuousAt (fun z => blend A X.r (flexibility (r u) δ (r z)) i j) u := by
    simp only [blend, Matrix.add_apply, Matrix.smul_apply,smul_eq_mul]
    exact (hc.ofReal.mul continuousAt_const).add
      ((continuousAt_const.sub hc).ofReal.mul continuousAt_const)
  exact ⟨h X.r,h X.s⟩

theorem Varies.plus {X : U → Experiment ι} {Y : U → Experiment κ}
    (hx : Varies X u) (hy : Varies Y u) : Varies (fun z => (X z).plus (Y z)) u := by
  constructor
  · intro i j
    cases i <;> cases j
    · exact hx.1 _ _
    · exact continuousAt_const
    · exact continuousAt_const
    · exact hy.1 _ _
  · intro i j
    cases i <;> cases j
    · exact hx.2 _ _
    · exact continuousAt_const
    · exact continuousAt_const
    · exact hy.2 _ _

theorem Varies.branch {X : U → Experiment ι} {a b : U → ℝ}
    (hx : Varies X u) (ha : ContinuousAt a u) (hb : ContinuousAt b u) :
    Varies (fun z => (X z).branch (a z) (b z)) u :=
  ⟨fun i j => ha.ofReal.mul (hx.1 i j), fun i j => hb.ofReal.mul (hx.2 i j)⟩

theorem Varies.const (X : Experiment ι) (u : U) : Varies (fun _ => X) u :=
  ⟨fun _ _ => continuousAt_const,fun _ _ => continuousAt_const⟩

theorem Varies.canonical {r : U → ℝ} (hr : ContinuousAt r u) (hg : 1 < r u) (s : ℝ) :
    Varies (fun z => canonical (r z) s) u := by
  have h : ContinuousAt (fun z => high (r z)) u :=
    hr.div (hr.add continuousAt_const) (by linarith)
  have l : ContinuousAt (fun z => low (r z)) u :=
    continuousAt_const.div (hr.add continuousAt_const) (by linarith)
  have hu := Varies.const unit u
  have hr' : Varies (fun z => rr (r z)) u := (hu.branch h l).plus (hu.branch l h)
  exact (hr'.branch continuousAt_const continuousAt_const).plus (Varies.const _ _)

structure PathExp (U : Type) where
  label : Type
  [fin : Fintype label]
  [dec : DecidableEq label]
  run : U → Experiment label

attribute [instance] PathExp.fin PathExp.dec

def PathExp.atPoint (X : PathExp U) (u : U) : Register := ⟨_,X.run u⟩
def PathExp.extend (X : PathExp U) (p : Budget) : PathExp U :=
  ⟨_,fun z => p.pair.times (X.run z)⟩
def PathExp.pad (X : PathExp U) : List Budget → PathExp U
  | [] => X
  | p :: ps => (X.pad ps).extend p

omit [TopologicalSpace U] in
theorem PathExp.pad_at (X : PathExp U) (ps : List Budget) (u : U) :
    (X.pad ps).atPoint u = (X.atPoint u).pad ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [Register.pad,← ih]
    rfl

theorem PathExp.pad_varies {X : PathExp U} (h : Varies X.run u) (ps : List Budget) :
    Varies (X.pad ps).run u := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact (Varies.const p.pair u).times ih

variable [Fintype ι] [DecidableEq ι]

def testValue (X : Experiment ι) (t : ℝ) (M : Op ι) := (M * X.H 1 t).trace.re

omit [DecidableEq ι] in
theorem Varies.test {X : U → Experiment ι} (hx : Varies X u)
    {r : U → ℝ} (hr : ContinuousAt r u) {M : U → Op ι}
    (hm : ∀ i j, ContinuousAt (fun z => M z i j) u) :
    ContinuousAt (fun z => testValue (X z) (r z) (M z)) u := by
  unfold testValue
  refine Complex.continuous_re.continuousAt.comp (f := fun z => (M z * (X z).H 1 (r z)).trace) ?_
  simp only [trace,diag_apply,Matrix.mul_apply,H,Complex.ofReal_one,one_smul,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  unfold ContinuousAt
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact (hm i j).mul ((hx.1 _ _).sub (hr.ofReal.mul (hx.2 _ _)))

def Beats (X Y : Register) (t : ℝ) :=
  ∃ M : Op X.label, Effect M ∧ ∀ T : Op Y.label, Effect T →
    testValue Y.exp t T < testValue X.exp t M

theorem nearby {X Y : PathExp U} (hx : Varies X.run u) (hy : Varies Y.run u)
    {r : U → ℝ} (hr : ContinuousAt r u)
    (h : Beats (X.atPoint u) (Y.atPoint u) (r u)) :
    ∀ᶠ z in 𝓝 u, Beats (X.atPoint z) (Y.atPoint z) (r z) := by
  obtain ⟨M,hm,he⟩ := h
  have hh : ∀ᶠ z in 𝓝 u, ∀ T ∈ {T : Op Y.label | Effect T},
      testValue (Y.run z) (r z) T < testValue (X.run z) (r z) M := by
    apply effects_compact.eventually_forall_of_forall_eventually
    intro T ht
    have hv : Varies (fun z : U × Op Y.label => Y.run z.1) (u,T) :=
      ⟨fun i j => (hy.1 i j).comp (f := Prod.fst) (x := (u,T)) continuousAt_fst, fun i j => (hy.2 i j).comp (f := Prod.fst) (x := (u,T)) continuousAt_fst⟩
    have hr' : ContinuousAt (fun z : U × Op Y.label => r z.1) (u,T) := hr.comp continuousAt_fst
    have hs : ContinuousAt (fun z => testValue (X.run z) (r z) M) u :=
      hx.test hr (fun _ _ => continuousAt_const)
    have hm' : ∀ i j, ContinuousAt (fun z : U × Op Y.label => z.2 i j) (u,T) :=
      fun i j => (continuous_snd.matrix_elem i j).continuousAt
    exact (hv.test hr' hm').eventually_lt (hs.comp (f := Prod.fst) (x := (u,T)) continuousAt_fst) (he T ht)
  exact hh.mono fun z hz => ⟨M,hm,hz⟩

open Lean in
run_cmd do
  for n in #[``nearby,``PathExp.pad_varies,``Varies.adapted,``Varies.canonical] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Open neighborhood of the separating parameters in (u, g₁, g₂). -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Set Filter Topology
open scoped Matrix MatrixOrder ComplexOrder

abbrev FiveDim := (Unit ⊕ Unit) ⊕ Trit
abbrev Coords := ℝ × ℝ × ℝ

def localProduct (X Y : Experiment FiveDim) : Register := ⟨_, X.times Y⟩
def cmpProduct (r t a b : ℝ) : Register := ⟨_, (canonical r (1-a)).times (canonical t (1-b))⟩

def Separated (ps : List Budget) (a b : ℝ) (z : Coords) :=
  ∃ X Y : Experiment FiveDim, Admissible X z.2.1 a ∧ Admissible Y z.2.2 b ∧
    Beats ((localProduct X Y).pad ps) ((cmpProduct z.2.1 z.2.2 a b).pad ps) (Real.exp z.1)

theorem robust {X Y : Experiment FiveDim} {g a b u : ℝ} (ps : List Budget)
    (hg : 1 < g) (ha : 0 < a) (hb : 0 < b) (hx : Admissible X g a) (hy : Admissible Y g b)
    (h : Beats ((localProduct X Y).pad ps) ((cmpProduct g g a b).pad ps) (Real.exp u)) :
    ∀ᶠ z in 𝓝 ((u,g,g) : Coords), Separated ps a b z := by
  let z₀ : Coords := (u,g,g)
  let Q : PathExp Coords := ⟨_,fun z =>
    (adapted X g a z.2.1).times (adapted Y g b z.2.2)⟩
  let C : PathExp Coords := ⟨_,fun z =>
    (canonical z.2.1 (1-a)).times (canonical z.2.2 (1-b))⟩
  have h1 : ContinuousAt (fun z : Coords => z.2.1) z₀ := by fun_prop
  have h2 : ContinuousAt (fun z : Coords => z.2.2) z₀ := by fun_prop
  have h3 : ContinuousAt (fun z : Coords => Real.exp z.1) z₀ := by fun_prop
  have hQ : Varies Q.run z₀ :=
    (Varies.adapted X h1 ha).times (Varies.adapted Y h2 hb)
  have hC : Varies C.run z₀ :=
    (Varies.canonical h1 hg (1-a)).times (Varies.canonical h2 hg (1-b))
  have h0 : Beats ((Q.pad ps).atPoint z₀) ((C.pad ps).atPoint z₀) (Real.exp z₀.1) := by
    rw [PathExp.pad_at,PathExp.pad_at]
    have he : Q.atPoint z₀ = localProduct X Y := by
      change localProduct (adapted X g a g) (adapted Y g b g) = _
      rw [adapted_self _ _ ha,adapted_self _ _ hb]
    rw [he]
    exact h
  have he := nearby (PathExp.pad_varies hQ ps) (PathExp.pad_varies hC ps) h3 h0
  filter_upwards [he,h1.eventually (lt_mem_nhds hg),h2.eventually (lt_mem_nhds hg)]
    with z hz hz1 hz2
  rw [PathExp.pad_at,PathExp.pad_at] at hz
  exact ⟨_,_,admissible_near hx ha (le_of_lt (show 1 < z.2.1 from hz1)),
    admissible_near hy hb (le_of_lt (show 1 < z.2.2 from hz2)),hz⟩

theorem score_private {X : Experiment FiveDim} {g a : ℝ} (h : X.Score 1 g a) :
    Private X.r X.s g a := by
  unfold Score H at h
  rw [Complex.ofReal_one,one_smul] at h
  exact h.1

theorem neighborhood {g a b δ : ℝ} (hg : 1 < g)
    (ha : 0 < a) (hb : 0 < b) (ha' : a < δ) (hb' : b < δ)
    (hu : δ < 1) (hsep : 1-1/g < δ) (ps : List Budget) (hp : ∀ p ∈ ps, g ≤ p.g) :
    let t := (ps.map Budget.g).prod
    ∀ᶠ z in 𝓝 ((Real.log t,g,g) : Coords),
      Separated ps a b z ∧ Real.exp z.1 < z.2.1*z.2.2*t := by
  intro t
  obtain ⟨p,q,w,z,_,hx,hy,hxf,hxr,hyf,hyr,hh⟩ := five_parameter_choice hg ha hb ha' hb' hu hsep
  obtain ⟨x,y,hq,hc,hl,ht,hg'⟩ := hh ps hp
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let X := (five g (1-δ) p q w z (a/δ)).swap
  let Y := (five g (1-δ) p q w z (b/δ)).swap
  have haX : Admissible X g a := ⟨hx.swap,score_private hxr,score_private hxf⟩
  have hbY : Admissible Y g b := ⟨hy.swap,score_private hyr,score_private hyf⟩
  have H : Beats ((localProduct X Y).pad ps) ((cmpProduct g g a b).pad ps)
      (Real.exp (Real.log t)) := by
    rw [Real.exp_log ht0]
    obtain ⟨M,hm,he⟩ := hq.2
    exact ⟨M,hm,fun T hT => lt_of_le_of_lt (hc.1 T hT) (hl.trans_eq he.symm)⟩
  have he := robust ps hg ha hb haX hbY H
  have h1 : ContinuousAt (fun z : Coords => Real.exp z.1) (Real.log t,g,g) := by fun_prop
  have h2 : ContinuousAt (fun z : Coords => z.2.1*z.2.2*t) (Real.log t,g,g) := by fun_prop
  exact he.and (h1.eventually_lt h2 (by rw [Real.exp_log ht0]; simpa [sq] using hg'))

open Lean in
run_cmd do
  for n in #[``neighborhood,``robust] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Exact rational enclosures of both optimal excesses at the amplified benchmark. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Experiment

variable {g s p q w z a b : ℝ}

theorem Optimum.unique {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Op ι} {x y : ℝ} (h : Optimum A x) (j : Optimum A y) : x = y := by
  obtain ⟨T,ht,hx⟩ := h.2
  obtain ⟨U,hu,hy⟩ := j.2
  exact le_antisymm (hx.symm.trans_le (j.1 _ ht)) (hy.symm.trans_le (h.1 _ hu))

def rationalS (g s c : ℝ) :=
  let m := s*(1-s)/(g+1)
  let a := g*(1-s)/(g+1)
  (a^2*m+c*(a*(2-a)-m)+c^2) / ((m+c)*((m+c)^2+c*(1-4*m)))

theorem Family.rationalS_eq (h : Family g s p q w z) {c : ℝ} (hc : 0 < c) :
    rationalS g s c = binomialS 2 p q w z c := by
  rw [two_rational h.hp h.hq hc h.hpq h.hwz,h.hm,h.ha]
  rfl

theorem Family.gap_interval (h : Family g s p q w z) {x l u : ℝ}
    (hx : Optimum (difference 2 s p q w z 1) x) (hl : 0 < l) (hu : 0 < u)
    (hL : 1/s^2 < rationalS g s (l+excessRoot g s))
    (hU : rationalS g s (u+excessRoot g s) < 1/s^2) :
    l < x-classicalTwo g (1-s) ∧ x-classicalTwo g (1-s) < u := by
  have hg0 : 0 < g := by linarith [h.hg]
  have ht : 1/g^2 < 1 := (div_lt_iff₀ (by positivity : 0 < g^2)).mpr (by nlinarith [h.hg])
  obtain ⟨c,⟨hc,hr,ho⟩,_⟩ := h.above 2 ht
  have he : 0 < excessRoot g s := div_pos (mul_pos (pow_pos h.hs _) (sub_pos.mpr h.hg))
    (by positivity)
  rw [one_mul] at hr ho
  rw [h.rationalS_eq (add_pos hl he),← hr,← copies_resolvent,← copies_resolvent] at hL
  rw [h.rationalS_eq (add_pos hu he),← hr,← copies_resolvent,← copies_resolvent] at hU
  have hm := resolvent_decreases (copies_pos 2 h.hp h.hq) (copies_pos 2 h.hw h.hz)
  have h₁ := (hm.lt_iff_gt hc.le (add_pos hl he).le).mp hL
  have h₂ := (hm.lt_iff_gt (add_pos hu he).le hc.le).mp hU
  rw [hx.unique ho,classical_formula h.hg h.hs h.hu]
  unfold excessRoot at h₁ h₂
  constructor <;> linarith

theorem Family.four_gains (h : Family g s p q w z) (ha : 0 < a) (hau : a < s)
    (hb : 0 < b) (hbu : b < s) (hsep : 1-1/g < 1-s) :
    let X := four s p q w z (a/s)
    let Y := four s p q w z (b/s)
    X.Valid ∧ Y.Valid ∧ X.Score 1 g (1-a) ∧ X.swap.Score 1 g (1-a) ∧
    Y.Score 1 g (1-b) ∧ Y.swap.Score 1 g (1-b) ∧
    (∀ t, g^2 ≤ t → (X.swap.times Y.swap).Score 1 t (1-a*b)) ∧
      ∃ x y, Optimum (difference 2 s p q w z 1) x ∧ (X.times Y).Score 1 1 y ∧
        y-(1-2*a*b/(g+1)) = a*b/s^2*(x-classicalTwo g (1-s)) ∧ 1-2*a*b/(g+1) < y := by
  intro X Y
  have ha0 := div_pos ha h.hs
  have ha1 := ((div_lt_one h.hs).mpr hau).le
  have hb0 := div_pos hb h.hs
  have hb1 := ((div_lt_one h.hs).mpr hbu).le
  have hx := h.four_local ha0 ha1
  have hy := h.four_local hb0 hb1
  have hs := h.hs
  simp only [div_mul_cancel₀ _ hs.ne'] at hx hy
  refine ⟨hx.1,hy.1,hx.2.1,hx.2.2 _ le_rfl,hy.2.1,hy.2.2 _ le_rfl,?_,?_⟩
  · intro t ht
    simpa only [div_mul_cancel₀ _ hs.ne'] using! h.four_tail ha0 ha1 hb0 hb1 ht
  · obtain ⟨x,h0,h1⟩ := h.four_exact ha0 ha1 hb0 hb1
    obtain ⟨x',hx',he⟩ := h.threshold
    rw [← h0.unique hx'] at he
    have hp := sub_pos.mpr (he.mpr hsep)
    rw [div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne'] at h1
    refine ⟨x,_,h0,h1,?_,lt_add_of_pos_right _ (by positivity)⟩
    rw [add_sub_cancel_left,div_mul_div_comm,sq]

theorem direct_interval :
    ∃ x, Optimum (difference 2 (1/2) (7/8) (1/8) (19/24) (5/24) 1) x ∧
      158801/100000000 < x-25/32 ∧ x-25/32 < 158802/100000000 := by
  obtain ⟨x,hx,_⟩ := benchmark_family.threshold
  have hh := benchmark_family.gap_interval hx
    (by norm_num : (0 : ℝ) < 158801/100000000)
    (by norm_num : (0 : ℝ) < 158802/100000000)
    (by norm_num [rationalS,excessRoot]) (by norm_num [rationalS,excessRoot])
  norm_num [classical_value] at hh
  exact ⟨x,hx,by norm_num; exact hh⟩

theorem lifted_interval :
    let s : ℝ := 3013/5000
    ∃ p q w z y, Family (9/7) s p q w z ∧
      let X := four s p q w z ((1/2)/s)
      (X.times X).Score 1 1 y ∧
      191466/100000000 < y-25/32 ∧ y-25/32 < 191467/100000000 := by
  intro s
  obtain ⟨p,q,w,z,h⟩ := family_exists (by norm_num : (1 : ℝ) < 9/7)
    (by norm_num [s] : 0 < s) (by norm_num [s])
  obtain ⟨_,_,_,_,_,_,_,x,y,hx,hy,he,_⟩ := h.four_gains
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num [s])
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num [s]) (by norm_num [s])
  have hh := h.gap_interval hx
    (by norm_num [s] : 0 < 4*s^2*(191466/100000000))
    (by norm_num [s] : 0 < 4*s^2*(191467/100000000))
    (by norm_num [s,rationalS,excessRoot]) (by norm_num [s,rationalS,excessRoot])
  refine ⟨p,q,w,z,y,h,hy,?_⟩
  norm_num [s] at he hh
  constructor <;> linarith

theorem relative_gain {x y : ℝ}
    (hx : 158801/100000000 < x ∧ x < 158802/100000000)
    (hy : 191466/100000000 < y ∧ y < 191467/100000000) :
    2055/10000 < (y-x)/x ∧ (y-x)/x < 2065/10000 := by
  have hp : 0 < x := by linarith
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

open Lean in
run_cmd do
  for n in #[``Family.four_gains,``direct_interval,``lifted_interval,``relative_gain] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
