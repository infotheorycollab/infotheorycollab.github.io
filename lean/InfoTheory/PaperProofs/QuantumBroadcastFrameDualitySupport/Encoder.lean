import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.GibbsMatrix
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Assignment

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Real Set Measured Assignment Increment
open scoped Classical ComplexOrder
variable {U V D : Type} [Fintype U] [Fintype V] [Fintype D] [DecidableEq D]

lemma Ensemble.concave (E : Ensemble U D) :
    ConcaveOn ℝ (stdSimplex ℝ U) (fun p => -negS (E.state p)) := by
  refine ⟨convex_stdSimplex ℝ U,?_⟩
  intro p hp q hq a b ha hb hab
  let M := E.profile (E.chosen (a • p + b • q))
  have hm (u : U) := readout_nn (E.chosen (a • p+b • q)) (E.psd u)
  have he : mix M (a • p+b • q) = a • mix M p+b • mix M q := by
    funext i
    simp [mix,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hg : energy (mix M (a • p+b • q)) ≤ a*energy (mix M p)+b*energy (mix M q) := by
    rw [he]
    simp only [energy,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    exact Real.convexOn_mul_log.2
      (show mix M p i ∈ Ici (0:ℝ) from Finset.sum_nonneg fun u _ => mul_nonneg (hp.1 u) (hm u i))
      (show mix M q i ∈ Ici (0:ℝ) from Finset.sum_nonneg fun u _ => mul_nonneg (hq.1 u) (hm u i))
      ha hb hab
  have eq : energy (mix M (a • p+b • q)) = negS (E.state (a • p+b • q)) := by
    exact sub_left_inj.mp (E.equality _)
  have ub (r : U → ℝ) (hr : ∀ i, 0 ≤ r i) :
      energy (mix M r) ≤ negS (E.state r) :=
    (sub_le_sub_iff_right _).mp (E.maximum r hr (E.chosen (a • p+b • q)))
  rw [eq] at hg
  simp only [smul_eq_mul,mul_neg,← neg_add,neg_le_neg_iff]
  exact hg.trans (add_le_add (mul_le_mul_of_nonneg_left (ub p hp.1) ha)
    (mul_le_mul_of_nonneg_left (ub q hq.1) hb))

namespace Family
variable (A : Family U V D)

def flat : Ensemble (U × V) D :=
  ⟨fun t => A.M t.1 t.2,fun _ => A.psd _ _,fun _ => A.tr _ _⟩

def joint (p : U → ℝ) (k : U → V → ℝ) (t : U × V) := p t.1 * k t.1 t.2

lemma law {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    {k : U → V → ℝ} (hk : k ∈ kernel U V) :
    joint p k ∈ stdSimplex ℝ (U × V) := by
  refine ⟨fun t => mul_nonneg (hp.1 t.1) ((hk t.1).1 t.2),?_⟩
  simp only [joint,Fintype.sum_prod_type,← Finset.mul_sum,(hk _).2,mul_one,hp.2]

lemma affine {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U) :
    ConcaveOn ℝ (kernel U V) (fun k => -negS (A.flat.state (joint p k))) := by
  constructor
  · intro k hk l hl a b ha hb hab u
    exact convex_stdSimplex ℝ V (hk u) (hl u) ha hb hab
  intro k hk l hl a b ha hb hab
  have he : joint p (a • k+b • l) = a • joint p k + b • joint p l := by
    funext t
    simp [joint]
    ring
  dsimp only
  rw [he]
  exact A.flat.concave.2 (law hp hk) (law hp hl) ha hb hab

lemma exact_state (p : U → ℝ) (g : U → V) :
    A.flat.state (joint p (sectionLaw g)) = (A.choose g).state p := by
  simp [Ensemble.state,flat,joint,sectionLaw,Fintype.sum_prod_type,
    mul_ite,apply_ite,choose,ite_smul]

theorem reduction [Nonempty V] {p : U → ℝ} (hp : p ∈ stdSimplex ℝ U)
    {k : U → V → ℝ} (hk : k ∈ kernel U V) :
    ∃ g : U → V, negS (A.flat.state (joint p k)) - energy p ≤ (A.choose g).objective p := by
  obtain ⟨g,hg⟩ := deterministic _ (A.affine hp) k hk
  rw [A.exact_state,neg_le_neg_iff] at hg
  exact ⟨g,sub_le_sub hg le_rfl⟩

end Family
open Lean in
run_cmd do
  for n in #[``Ensemble.concave, ``Family.affine, ``Family.exact_state, ``Family.reduction] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
