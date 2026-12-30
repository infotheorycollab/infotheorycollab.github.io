module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Checks
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Upper

/-! # Theorem 3 reduced to finite scalar checks -/
@[expose] public section
noncomputable section
open Real Set Finset MeasureTheory Filter
open scoped Topology FourierTransform
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box

variable {n : ℕ} (v : Fin n → Atom)

theorem mix_pair (s : Finset (Fin n)) :
    Pair (fun x => ∑ i ∈ s, (v i).c*(v i).spatial |x|)
      (fun y => ∑ i ∈ s, (v i).c*(v i).spectral (ang y)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact ⟨continuous_const,tendsto_const_nhds,fun _ => rfl,integrable_zero _ _ _,
      by funext x;simp [cm,Real.fourier_eq]⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    have hh := (v i).pair.scaled (v i).c
    refine ⟨hh.cont.add ih.cont,?_,?_,hh.int.add ih.int,?_⟩
    · simpa using hh.vanish.add ih.vanish
    · intro x
      simp only [abs_neg]
    rw [raw_add hh.int ih.int,hh.ft,ih.ft]
    funext y
    simp [cm]

theorem certified_primal {d : ℝ} (hc : Checked v d) :
    Primal d (fun x => mix v Atom.c Atom.spatial |x|)
      (fun y => mix v Atom.c Atom.spectral (ang y)) where
  toPair := mix_pair v univ
  freq := integrable_finsetSum _ (fun i _ => (v i).freq_integrable.const_mul _)
  cap y := by
    rcases le_total 0 (ang y) with h|h
    · exact spectral_global v hc h
    have he := spectral_global v hc (neg_nonneg.mpr h)
    simpa only [mix,Atom.even] using he
  minor x := by
    have he := spatial_global v hc (abs_nonneg x)
    unfold value at he
    linarith

theorem bracket {d : ℝ} (hc : Checked v d) :
    d ≤ dStar ∧ dStar < 3.1415474 ∧ 3.1415474 < π ∧ 0.000045317 < π-dStar :=
  ⟨(certified_primal v hc).lower,Wilson.upper.1.trans_lt Wilson.upper.2.1,Wilson.upper.2.2⟩

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Line.Box
