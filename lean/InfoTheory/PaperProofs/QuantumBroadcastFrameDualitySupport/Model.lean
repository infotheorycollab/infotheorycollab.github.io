import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Orthogonal
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Profile
import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Duality

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
open Matrix Measured Increment Set
open scoped Classical Matrix MatrixOrder ComplexOrder
variable {U D : Type} [Fintype U] [Fintype D] [DecidableEq D]
variable (E : Ensemble U D)

def objective (p : U → ℝ) := negS (E.state p) - energy p

lemma diagonal (p : U → ℝ) :
    mix (E.profile (E.chosen p)) p = (E.hermitian p).eigenvalues := by
  rw [← spectral_readout]
  exact funext (E.profile_mix _ _)

lemma equality (p : U → ℝ) : gain (E.profile (E.chosen p)) p = E.objective p := by
  rw [gain,E.diagonal,objective,negS_eq (E.hermitian p)]
  rfl

lemma maximum (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (V : unitary (Op D)) :
    gain (E.profile V) p ≤ E.objective p := by
  let W := star V * E.chosen p
  have he : mix (E.profile V) p = fun i =>
      ∑ j, transition W i j * (E.hermitian p).eigenvalues j :=
    funext fun i => (E.profile_mix V p i).trans (transition_eq (E.hermitian p) V i)
  rw [gain,he,objective,negS_eq (E.hermitian p)]
  exact sub_le_sub (schur (transition W) (fun _ _ => Complex.normSq_nonneg _)
    (transition_row W) (transition_col W) _ (E.ps hp).eigenvalues_nonneg) le_rfl

lemma domain : IsCompact (closure (range E.profile)) := by
  have h : IsCompact ((univ : Set U).pi fun _ => stdSimplex ℝ D) :=
    isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ D
  apply h.of_isClosed_subset isClosed_closure
  apply closure_minimal _ h.isClosed
  rintro _ ⟨V,rfl⟩ u _
  exact ⟨readout_nn V (E.psd u),E.profile_sum V u⟩

private lemma generic_cont {B : Type} (f : B → U → D → ℝ)
    (obj : (U → ℝ) → ℝ) (sel : (U → ℝ) → B)
    (hd : IsCompact (closure (range f)))
    (he : ∀ p, gain (f (sel p)) p = obj p)
    (hm : ∀ p, (∀ u, 0 ≤ p u) → ∀ v, gain (f v) p ≤ obj p) :
    ContinuousOn obj (stdSimplex ℝ U) := by
  refine cont_envelope hd obj (fun p hp => ?_)
  have hs : f (sel p) ∈ closure (range f) := subset_closure ⟨sel p,rfl⟩
  refine ⟨⟨f (sel p),hs,he p⟩,?_⟩
  rintro _ ⟨M,hM,rfl⟩
  have hc : Continuous (fun N : U → D → ℝ => gain N p) := by
    unfold gain energy mix
    apply Continuous.sub _ continuous_const
    apply continuous_finsetSum
    intro i _
    exact Real.continuous_mul_log.comp (by fun_prop)
  have h : closure (range f) ⊆ {N | gain N p ≤ obj p} := by
    refine closure_minimal ?_ (isClosed_le hc continuous_const)
    rintro _ ⟨v,rfl⟩
    exact hm p hp.1 v
  exact h hM

lemma cont : ContinuousOn E.objective (stdSimplex ℝ U) :=
  generic_cont E.profile E.objective E.chosen E.domain E.equality E.maximum

lemma scale (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (t : ℝ) (ht : 0 ≤ t) :
    E.objective (t • p) = t*E.objective p := by
  have he (V : unitary (Op D)) := scale_gain (E.profile V) (E.profile_sum V) p t
  refine le_antisymm ?_ ?_
  · rw [← E.equality,he]
    exact mul_le_mul_of_nonneg_left (E.maximum p hp _) ht
  rw [← E.equality p,← he]
  exact E.maximum _ (fun u => mul_nonneg ht (hp u)) _

lemma separated (p q r : U → ℝ) (hq : ∀ u, 0 ≤ q u) (hr : ∀ u, 0 ≤ r u)
    (h : ∀ u v, 0 < q u → 0 < r v → ∀ i,
      0 < E.profile (E.chosen p) u i → E.profile (E.chosen p) v i = 0) :
    E.objective (q+r) = E.objective q + E.objective r := by
  have disj (u : U) : q u = 0 ∨ r u = 0 := by
    by_contra! he
    have hz (i : D) : E.profile (E.chosen p) u i = 0 := by
      rcases (readout_nn (E.chosen p) (E.psd u) i).eq_or_lt with hz|hz
      · exact hz.symm
      exact h u u (lt_of_le_of_ne (hq u) (Ne.symm he.1))
        (lt_of_le_of_ne (hr u) (Ne.symm he.2)) i hz
    have := E.profile_sum (E.chosen p) u
    simp [hz] at this
  have et : energy (q+r) = energy q + energy r := by
    unfold energy
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases disj i with e|e <;> simp [e,phi]
  unfold objective
  rw [E.state_add,negS_add (E.states_disjoint q r hq hr _ h),et]
  ring

/-- The measurement model is instantiated directly on finite PSD unit-trace
matrices, with no regularity assumption on the selected eigenbases. -/
def model : Measured.Spectral U D where
  M p := E.profile (E.chosen p)
  F := E.objective
  nonneg p u := readout_nn _ (E.psd u)
  total p := E.profile_sum _
  exact_gain p _ := E.equality p
  measured _ q _ hq := E.maximum q hq _
  cont := E.cont
  homogeneous := E.scale
  blocks p q r _ := E.separated p q r

open Lean in
run_cmd do
  for n in #[``diagonal, ``equality, ``maximum, ``domain, ``cont, ``scale, ``separated, ``model] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Ensemble
end
