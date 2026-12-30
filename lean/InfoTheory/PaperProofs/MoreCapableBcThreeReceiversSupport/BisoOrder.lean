import Mathlib.Analysis.Convex.Jensen
import InfoTheory.PaperProofs.MoreCapableBcThreeReceiversSupport.BisoCompare

noncomputable section
namespace InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
open Real Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

variable {L M : Law} {Y Z : Type} [Fintype Y] [Fintype Z] {A : DMC Bool Y} {B : DMC Bool Z}

lemma across {H : ℝ → ℝ} (ha : Rep A L) (hb : Rep B M)
    (he : ∀ q ∈ Half, H (L.f q) = M.f q) (P : ProbDist Bool) :
    H (A.mutualInfo P) = B.mutualInfo P := by
  rw [ha,hb]
  by_cases ht : P.pmf true ≤ 1/2
  · exact he _ ⟨P.nonneg _,ht⟩
  rw [← L.symm (P.pmf true),← M.symm (P.pmf true)]
  exact he _ ⟨sub_nonneg.mpr (pmf_le_one P _),by linarith⟩

lemma Compare.mc (hc : Compare L M) (ha : Rep A L) (hb : Rep B M) :
    MC A B ↔ M.cap ≤ L.cap := by
  constructor
  · intro h
    have u := h (ProbDist.bernoulli (1/2) (by norm_num) (by norm_num))
    rw [ha,hb] at u
    exact u
  intro h P
  obtain ⟨H,hH,he⟩ := hc
  have hz := he _ zero_mem
  rw [Law.zero,Law.zero] at hz
  have hu : H L.cap = M.cap := he _ half_mem
  obtain ⟨q,hq,eq⟩ := ha.value P
  rw [← across ha hb he, eq]
  have hr := L.range hq
  rcases hr.1.eq_or_lt with e|a
  · rw [←e,hz]
  rcases hr.2.eq_or_lt with e|b
  · rw [e,hu]; exact h
  have c := hH.secant_mono_aux1 (show (0:ℝ) ∈ Icc 0 L.cap from ⟨le_rfl,hr.1.trans hr.2⟩)
    (show L.cap ∈ Icc 0 L.cap from ⟨hr.1.trans hr.2,le_rfl⟩) a b
  rw [hz,hu] at c
  apply le_of_mul_le_mul_left _ (a.trans b)
  nlinarith only [c,mul_le_mul_of_nonneg_left h a.le]

lemma ln_of_K (ha : Rep A L) (hb : Rep B M)
    (hk : ∀ x ∈ Ioo (0:ℝ) 1, M.K x ≤ L.K x) : LN A B := by
  have hc : ConcaveOn ℝ (Icc (0:ℝ) 1) (fun x => L.f x - M.f x) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (L.cont.sub M.cont)
      (f' := fun x => L.fp x - M.fp x) (f'' := fun x => -c0 * L.K x - -c0 * M.K x)
    all_goals rw [interior_Icc]; intro x hx
    · exact ((L.df hx).sub (M.df hx)).hasDerivWithinAt
    · exact ((L.df' hx).sub (M.df' hx)).hasDerivWithinAt
    exact sub_nonpos.mpr (mul_le_mul_of_nonpos_left (hk x hx) (neg_nonpos.mpr c0_pos.le))
  intro l
  have hj := hc.le_map_sum (p := fun i => (l.row i).pmf true)
    (fun i _ => l.weight.nonneg i) l.weight.sum_one (fun i _ => ⟨(l.row i).nonneg _,pmf_le_one _ _⟩)
  simp only [smul_eq_mul,mul_sub,Finset.sum_sub_distrib] at hj
  unfold Layer.info Layer.avg
  unfold Rep at ha hb
  simp only [ha,hb,Layer.mix]
  linarith

lemma ln_moment (ha : Rep A L) (hb : Rep B M) (h : LN A B) : M.m 0 ≤ L.m 0 := by
  have hc : ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun x => L.f x - M.f x) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a b h1 h2 hab
    let l : Layer Bool := ⟨Bool,ProbDist.bernoulli a h1 (by linarith),
      fun i => if i then ProbDist.bernoulli x hx.1.le hx.2.le else ProbDist.bernoulli y hy.1.le hy.2.le⟩
    have hg := h l
    unfold Rep at ha hb
    simp only [Layer.info,Layer.avg,ha,hb,Layer.mix,l,Fintype.sum_bool,ProbDist.bernoulli,
      ite_true,Bool.false_eq_true,ite_false,show 1-a=b by linarith] at hg
    simp only [smul_eq_mul]
    linarith
  have ht := hc.antitoneOn_deriv (fun _ hx => ((L.df hx).sub (M.df hx)).differentiableAt)
  have hh : AntitoneOn (fun x => L.fp x - M.fp x) (Ioo (0:ℝ) 1) := by
    intro x hx y hy hxy
    have t := ht hx hy hxy
    change deriv (L.f - M.f) y ≤ deriv (L.f - M.f) x at t
    rwa [((L.df hx).sub (M.df hx)).deriv,((L.df hy).sub (M.df hy)).deriv] at t
  have hx : (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 := ⟨by norm_num,by norm_num⟩
  have hz := hh.derivWithin_nonpos (x := (1:ℝ)/2)
  rw [derivWithin_of_isOpen isOpen_Ioo hx] at hz
  change deriv (L.fp - M.fp) (1/2) ≤ 0 at hz
  rw [((L.df' hx).sub (M.df' hx)).deriv,
    Law.Khalf,Law.Khalf] at hz
  apply le_of_mul_le_mul_left _ c0_pos
  linarith

/-- Convex comparison, more-capable and less-noisy tests, under ordered even moments. -/
theorem criterion (ha : Rep A L) (hb : Rep B M) (hl : L.live) (h : Ratio L M) :
    Compare L M ∧ (MC A B ↔ M.cap ≤ L.cap) ∧ (LN A B ↔ M.m 0 ≤ L.m 0) :=
  ⟨h.compare hl,(h.compare hl).mc ha hb,ln_moment ha hb,
    fun hm => ln_of_K ha hb (fun _ hx => h.Kle hl hm hx)⟩

open Lean in
run_cmd do
  for n in #[``criterion] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MoreCapableBcThreeReceivers.Biso
end
