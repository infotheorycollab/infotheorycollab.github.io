import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Model
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.GibbsProfile

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
open Real Set Gibbs Measured
open scoped Classical ComplexOrder
variable {U V D : Type} [Fintype U] [Fintype V] [Fintype D]
  [Nonempty U] [Nonempty V] [DecidableEq D]

structure Family (U V D : Type) [Fintype D] where
  M : U → V → Op D
  psd : ∀ u v, (M u v).PosSemidef
  tr : ∀ u v, (M u v).trace = 1

abbrev Trial (D : Type) [Fintype D] [DecidableEq D] :=
  unitary (Op D) × (stdSimplex ℝ D)

namespace Family
variable (A : Family U V D)

def choose (g : U → V) : Ensemble U D :=
  ⟨fun u => A.M u (g u),fun u => A.psd _ _,fun u => A.tr _ _⟩

def z (q : Trial D) (u : U) (v : V) :=
  exponent (readout q.1 (A.M u v)) q.2.val

lemma rows (g : U → V) (W : unitary (Op D)) :
    ∀ u, (A.choose g).profile W u ∈ stdSimplex ℝ D :=
  fun u => ⟨readout_nn W ((A.choose g).psd u),(A.choose g).profile_sum W u⟩

def achievable := {v | ∃ g p, p ∈ stdSimplex ℝ U ∧ (A.choose g).objective p = v}

lemma maximum : IsGreatest A.achievable (sSup A.achievable) := by
  have he : A.achievable = ⋃ g, (A.choose g).objective '' stdSimplex ℝ U := by
    ext v
    simp [achievable]
  have hc : IsCompact A.achievable := by
    rw [he]
    exact isCompact_iUnion fun g => (isCompact_stdSimplex ℝ U).image_of_continuousOn
      (A.choose g).cont
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨v⟩ := ‹Nonempty V›
  have hn : A.achievable.Nonempty := ⟨_,fun _ => v,
    fun i => if i=u then 1 else 0,⟨fun i => by dsimp; split <;> norm_num,by simp⟩,rfl⟩
  exact ⟨hc.sSup_mem hn,fun _ h => le_csSup hc.bddAbove h⟩

theorem gibbs :
    IsGreatest (Set.range fun q => ∑ i, pick A.z q i) (exp (sSup A.achievable)) := by
  refine formula A.z (fun g => (A.choose g).objective) _ (fun _ _ _ => expo_nn _ _)
    ?_ ?_ A.maximum
  · intro g p q hp hs
    exact (klein hp (A.rows g q.1) q.2.property hs).trans
      ((A.choose g).maximum p hp.1 q.1)
  intro g p hp
  let W := (A.choose g).chosen p
  refine ⟨⟨W,⟨_,mix_simplex hp (A.rows g W)⟩⟩,?_⟩
  exact ⟨(attains hp (A.rows g W)).1,
    ((A.choose g).equality p).symm.trans (attains hp (A.rows g W)).2⟩

end Family
open Lean in
run_cmd do
  for n in #[``Family.rows, ``Family.maximum, ``Family.gibbs] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral
end
