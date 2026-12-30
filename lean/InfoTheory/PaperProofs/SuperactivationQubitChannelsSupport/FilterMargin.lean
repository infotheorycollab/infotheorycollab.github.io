import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterNormalization
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

abbrev Triple := Op ((Qb × Qb) × Qb)
def flip (x : (Qb × Qb) × Qb) := ((x.1.1,x.2),x.1.2)
def exchange (Y : Triple) := Y.submatrix flip flip

/-- An unnormalized extension, with equal two-qubit reduced operators.
Exchange averaging would give a swap-invariant extension. -/
def Ext (J : Joint) :=
  ∃ Y : Triple, Y.PosSemidef ∧ trR Y = J ∧ trR (exchange Y) = J

def K (J : Joint) := IsState J ∧ Ext J

def f (J : Joint) : ℝ :=
  ((trL J * trL J).trace - (J*J).trace).re + 4 * Real.sqrt J.det.re

/-- Package the pairing with its evaluation rule to prevent the kernel from
eagerly expanding all entries of a matrix inverse in order comparisons. -/
lemma pairing_exists : ∃ g : Joint → Joint → ℝ, ∀ A B, g A B = (A*B).trace.re :=
  ⟨fun A B => (A*B).trace.re,fun _ _ => rfl⟩

def ev := Classical.choose pairing_exists

lemma ev_def (A B : Joint) : ev A B = (A*B).trace.re :=
  Classical.choose_spec pairing_exists A B

/-- The cited two-qubit criterion and supporting plane. Chen et al.,
arXiv:1310.3530, Theorems 1 and 2, equations (4) and (5). -/
structure Chen : Prop where
  criterion : ∀ J, IsState J → (K J ↔ 0 ≤ f J)
  support : ∀ X, IsState X → X.PosDef → f X = 0 →
    ev (H X) X = 0 ∧ ∀ Y, K Y → 0 ≤ ev (H X) Y

def white : Joint := (4:ℂ)⁻¹ • (1 : Joint)
def mix (J : Joint) (t : ℝ) : Joint := ((1-t:ℝ):ℂ) • J + (t:ℂ) • white

def margin (J : Joint) := sInf {t : ℝ | t ∈ Set.Icc (0:ℝ) 1 ∧ K (mix J t)}

lemma white_pos : white.PosDef :=
  Matrix.PosDef.one.smul (inv_pos.mpr (by norm_num : (0:ℂ) < 4))

lemma white_trace : white.trace = 1 := by
  norm_num [white,trace_smul,trace_one,Qb,Fintype.card_prod]

lemma white_f : 0 < f white := by
  have hl : trL white = (2:ℂ)⁻¹ • (1:Single) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [white,trL,Fin.sum_univ_two,Matrix.one_apply]
  rw [f,hl]
  have hs := Real.sqrt_nonneg white.det.re
  have hv : ((((2:ℂ)⁻¹ • (1:Single))*((2:ℂ)⁻¹ • (1:Single))).trace -
      (white*white).trace).re = 1/4 := by
    norm_num [white,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_one,Qb,Fintype.card_prod]
  rw [hv]
  linarith

lemma mix_pos {J : Joint} (hj : IsState J) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    (mix J t).PosDef :=
  Matrix.PosDef.posSemidef_add
    (hj.1.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2.le)))
    (white_pos.smul (Complex.zero_lt_real.mpr ht.1))

lemma mix_state {J : Joint} (hj : IsState J) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsState (mix J t) := by
  refine ⟨(hj.1.smul (Complex.zero_le_real.mpr (sub_nonneg.mpr ht.2))).add
    (white_pos.posSemidef.smul (Complex.zero_le_real.mpr ht.1)),?_⟩
  simp [mix,trace_add,trace_smul,hj.2,white_trace]

lemma real_mul_re (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re = r*z.re := by
  simp [Complex.mul_re]

lemma ev_mix (A J : Joint) (t : ℝ) :
    ev A (mix J t) = (1-t) * ev A J + t * ev A white := by
  simp only [ev_def,mix,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,smul_eq_mul,
    Complex.add_re,real_mul_re]

lemma ev_white_formula (A : Joint) : ev A white = (4:ℝ)⁻¹ * A.trace.re := by
  have eq : (4:ℂ)⁻¹ = Complex.ofReal ((4:ℝ)⁻¹) := by norm_num
  rw [ev_def,white,Matrix.mul_smul,Matrix.mul_one,trace_smul,smul_eq_mul,eq,real_mul_re]

lemma ev_white_aux (A : Joint) (ha : (trR A).PosDef) : 0 < ev A white := by
  have he : (trR A).trace = A.trace := by
    simp [trR,Matrix.trace,Fintype.sum_prod_type]
  have hp := (Complex.pos_iff.mp ha.trace_pos).1
  rw [he] at hp
  rw [ev_white_formula]
  exact mul_pos (by norm_num : (0:ℝ) < (4:ℝ)⁻¹) hp

lemma ev_white {X : Joint} (hx : X.PosDef) : 0 < ev (H X) white :=
  ev_white_aux (H X) (M_pos (X:=X) hx)

lemma f_cont : Continuous f := by
  have hc : Continuous (fun J : Joint => trL J) := by
    unfold trL
    fun_prop
  have hi := continuous_id (X:=Joint)
  exact (Complex.continuous_re.comp ((hc.matrix_mul hc).matrix_trace.sub
    (hi.matrix_mul hi).matrix_trace)).add
    (continuous_const.mul (Complex.continuous_re.comp hi.matrix_det).sqrt)

lemma mix_cont (J : Joint) : Continuous (mix J) := by
  unfold mix
  fun_prop

lemma boundary (c : Chen) {J : Joint} (hj : IsState J) (hk : ¬ K J) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, f (mix J t) = 0 := by
  have hn := lt_of_not_ge (mt (c.criterion J hj).mpr hk)
  change (0:ℝ) ∈ (f ∘ mix J) '' Set.Ioo 0 1
  apply intermediate_value_Ioo zero_le_one (f_cont.comp (mix_cont J)).continuousOn
  simpa [Function.comp_apply,mix] using And.intro hn white_f

lemma before_boundary {a b t s : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hb : 0 < b) (h : (1-t)*a + t*b = 0) (hs : s < t) :
    (1-s)*a + s*b < 0 := by
  have ha : a < 0 := by
    by_contra! h'
    have := mul_nonneg (sub_nonneg.mpr ht.2.le) h'
    linarith [mul_pos ht.1 hb]
  nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr (ha.trans hb))]

lemma margin_eq {J : Joint} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (h : K (mix J t)) (hn : ∀ s ∈ Set.Ico (0:ℝ) t, ¬ K (mix J s)) :
    margin J = t := by
  apply IsLeast.csInf_eq
  refine ⟨⟨⟨ht.1.le,ht.2.le⟩,h⟩,?_⟩
  intro s hs
  exact le_of_not_gt fun hl => hn s ⟨hs.1.1,hl⟩ hs.2

lemma ev_before (A J : Joint) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hp : 0 < ev A white) (hb : ev A (mix J t) = 0) :
    ∀ s < t, ev A (mix J s) < 0 := by
  intro s hs
  rw [ev_mix] at hb ⊢
  exact before_boundary (a := ev A J) (b := ev A white) ht hp hb hs

def Separates (J A : Joint) (t : ℝ) :=
  (∀ s < t, ev A (mix J s) < 0) ∧ (∀ Y, K Y → 0 ≤ ev A Y)

lemma separator (c : Chen) {J : Joint} {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (hp : (mix J t).PosDef) (hs : IsState (mix J t)) (hz : f (mix J t) = 0) :
    Separates J (H (mix J t)) t := by
  obtain ⟨hb,hw⟩ := c.support _ hs hp hz
  exact ⟨ev_before (H (mix J t)) J ht (ev_white (X:=mix J t) hp) hb,hw⟩

lemma threshold (J A : Joint) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (he : K (mix J t)) (hs : Separates J A t) : margin J = t :=
  margin_eq ht he fun s h hy => (hs.1 s h.2).not_ge (hs.2 _ hy)

def AtBoundary (J : Joint) (t : ℝ) :=
  t ∈ Set.Ioo (0:ℝ) 1 ∧ (mix J t).PosDef ∧ K (mix J t) ∧ f (mix J t) = 0 ∧
    Separates J (H (mix J t)) t

theorem at_margin (c : Chen) {J : Joint} (hj : IsState J) (hk : ¬ K J) :
    AtBoundary J (margin J) := by
  obtain ⟨t,ht,hz⟩ := boundary c hj hk
  have hp := mix_pos hj ht
  have hs := mix_state hj (Set.Ioo_subset_Icc_self ht)
  have he := (c.criterion _ hs).mpr hz.ge
  have hw := separator c ht hp hs hz
  rw [threshold J _ ht he hw]
  exact ⟨ht,hp,he,hz,hw⟩

open Lean in
run_cmd do
  for n in #[``white_pos, ``white_trace, ``white_f, ``mix_pos, ``mix_state, ``ev_mix, ``ev_white, ``f_cont, ``boundary, ``before_boundary, ``margin_eq, ``at_margin] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter
end
