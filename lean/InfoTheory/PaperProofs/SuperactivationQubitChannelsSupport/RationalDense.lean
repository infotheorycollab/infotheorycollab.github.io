import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.RationalNonzero

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Kronecker Matrix ComplexOrder ComplexConjugate Classical

open InfoTheory.PaperProofs.SuperactivationQubitChannels.Filter


namespace Noise

def post (p : Tuple) (m : Vector) : Tuple := coeffs (fun i => m i / bloch p i)

def good (p : Tuple) : Set Vector :=
  {m | (∀ i, 0 < coeffs m i) ∧ (∀ i, 0 < post p m i) ∧ f (Tie.rho (coeffs m)) < 0}

lemma coeff_cont : Continuous (fun m : Vector => coeffs m) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [coeffs] <;> fun_prop

lemma post_cont (p : Tuple) : Continuous (post p) :=
  coeff_cont.comp (show Continuous (fun m : Vector => fun i => m i / bloch p i) by fun_prop)

lemma functional_cont : Continuous (fun m : Vector => f (Tie.rho (coeffs m))) := by
  have h : Continuous Tie.rho := by
    unfold Tie.rho
    fun_prop
  exact f_cont.comp (h.comp coeff_cont)

lemma good_open (p : Tuple) : IsOpen (good p) := by
  have ho (g : Vector → Tuple) (hg : Continuous g) :
      IsOpen {m | ∀ i, 0 < g m i} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const ((continuous_apply i).comp hg)
  exact (ho _ coeff_cont).inter ((ho _ (post_cont p)).inter
    (isOpen_lt functional_cont continuous_const))

lemma perturb {p : Tuple} (hp : Weights p) (hn : f (Tie.rho p) < 0) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, f (Tie.rho (coeffs (fun i => (1-s)*bloch p i))) < 0 := by
  let g (s : ℝ) : Vector := fun i => (1-s)*bloch p i
  have hg : Continuous g := by unfold g; fun_prop
  have ho : IsOpen {s | f (Tie.rho (coeffs (g s))) < 0} :=
    isOpen_lt (functional_cont.comp hg) continuous_const
  have hz : (0:ℝ) ∈ {s | f (Tie.rho (coeffs (g s))) < 0} := by
    simpa [g,inverse hp] using hn
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp ho 0 hz
  obtain ⟨s,hs,ht⟩ := exists_between (lt_min hε (show (0:ℝ) < 1 by norm_num))
  refine ⟨s,⟨hs,(lt_min_iff.mp ht).2⟩,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
  exact (lt_min_iff.mp ht).1

lemma good_nonempty {p : Tuple} (hp : Weights p) (hn : f (Tie.rho p) < 0) :
    (good p).Nonempty := by
  obtain ⟨s,hs,hf⟩ := perturb hp hn
  have hμ := bloch_ne hp hn
  refine ⟨(fun i => (1-s)*bloch p i),?_,?_,hf⟩
  · intro i
    rw [coeff_noise hp]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (hp.1 i))
      (div_pos hs.1 (by norm_num))
  · have he : (fun i => (1-s)*bloch p i / bloch p i) = (fun _ => 1-s) := by
      funext i
      exact mul_div_cancel_right₀ _ (hμ i)
    intro j
    rw [post,he]
    fin_cases j <;> simp [coeffs] <;> linarith [hs.1,hs.2]

lemma rational_good {p : Tuple} (hp : Weights p) (hn : f (Tie.rho p) < 0) :
    ∃ m : Fin 3 → ℚ, (fun i => (m i:ℝ)) ∈ good p := by
  have h : DenseRange (fun m : Fin 3 → ℚ => fun i => (m i:ℝ)) :=
    DenseRange.piMap (X:=fun _ : Fin 3 => ℚ) (Y:=fun _ => ℝ)
      (f:=fun _ => Rat.cast) (fun _ => Rat.denseRange_cast)
  exact h.exists_mem_open (good_open p) (good_nonempty hp hn)

end Noise

open Lean in
run_cmd do
  for n in #[``Noise.coeff_cont, ``Noise.post_cont, ``Noise.functional_cont, ``Noise.good_open, ``Noise.perturb, ``Noise.good_nonempty, ``Noise.rational_good] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
