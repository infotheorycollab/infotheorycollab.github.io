import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.Profile

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Measured
open Increment Real Set
open scoped Classical
variable {U D : Type} [Fintype U] [Fintype D]

/-- Data available from diagonalization. K is the set of squared coordinate
profiles. M p is measured in an eigenbasis of the p-mixture.
The last field is simultaneous diagonalization for orthogonal ranges. -/
structure Diagonal (U D : Type) [Fintype U] [Fintype D] where
  K : Set (U → D → ℝ)
  compact : IsCompact K
  M : (U → ℝ) → U → D → ℝ
  chosen : ∀ p, M p ∈ K
  nn : ∀ N ∈ K, ∀ u i, 0 ≤ N u i
  row : ∀ N ∈ K, ∀ u, ∑ i, N u i = 1
  diag : ∀ p, (∀ u, 0 ≤ p u) → ∀ N ∈ K, ∃ P : D → D → ℝ,
    (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) ∧
    (∀ i, mix N p i = ∑ j, P i j * mix (M p) p j)
  joint : ∀ p q r, (∀ u, 0 ≤ p u) → (∀ u, 0 ≤ q u) → (∀ u, 0 ≤ r u) →
    (∀ u v, 0 < q u → 0 < r v → ∀ i, 0 < M p u i → M p v i = 0) →
    ∃ N ∈ K, (∀ i, mix N q i = 0 ∨ mix N r i = 0) ∧
      ∀ t ∈ ({q,r,q+r} : Set (U → ℝ)), ∃ e : Equiv.Perm D, mix N t = mix (M t) t ∘ e

namespace Diagonal
variable (A : Diagonal U D)

def F (p : U → ℝ) := gain (A.M p) p

lemma maximum {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) {N : U → D → ℝ} (hN : N ∈ A.K) :
    gain N p ≤ A.F p := by
  obtain ⟨P,hn,hr,hc,he⟩ := A.diag p hp N hN
  unfold F gain
  refine sub_le_sub ?_ le_rfl
  rw [funext he]
  exact schur P hn hr hc _ fun i =>
    Finset.sum_nonneg fun u _ => mul_nonneg (hp u) (A.nn _ (A.chosen p) u i)

lemma hom {p : U → ℝ} (hp : ∀ u, 0 ≤ p u) {t : ℝ} (ht : 0 ≤ t) :
    A.F (t • p) = t*A.F p := by
  have eq (q : U → ℝ) := scale_gain (A.M q) (A.row _ (A.chosen q)) p t
  refine le_antisymm ?_ ?_
  · unfold F
    rw [eq]
    exact mul_le_mul_of_nonneg_left (A.maximum hp (A.chosen _)) ht
  rw [show A.F p = gain (A.M p) p from rfl,← eq]
  exact A.maximum (fun u => mul_nonneg ht (hp u)) (A.chosen _)

lemma splitEnergy {V : Type} [Fintype V] {x y : V → ℝ}
    (h : ∀ i, x i = 0 ∨ y i = 0) :
    energy (x+y) = energy x + energy y := by
  unfold energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with e|e <;> simp [e,phi]

lemma block (p q r : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hq : ∀ u, 0 ≤ q u)
    (hr : ∀ u, 0 ≤ r u)
    (h : ∀ u v, 0 < q u → 0 < r v → ∀ i, 0 < A.M p u i → A.M p v i = 0) :
    A.F (q+r) = A.F q + A.F r := by
  obtain ⟨N,_,hd,he⟩ := A.joint p q r hp hq hr h
  have eq (t : U → ℝ) (ht : t ∈ ({q,r,q+r} : Set (U → ℝ))) :
      A.F t = gain N t := by
    obtain ⟨e,ee⟩ := he t ht
    rw [gain,ee]
    exact congrArg (· - energy t)
      (Equiv.sum_comp e (fun i => phi (mix (A.M t) t i))).symm
  have hm : mix N (q+r) = mix N q + mix N r := by
    funext i
    simp [mix,add_mul,Finset.sum_add_distrib]
  have disj (u : U) : q u = 0 ∨ r u = 0 := by
    by_contra! he'
    have hz (i : D) : A.M p u i = 0 := by
      rcases (A.nn _ (A.chosen p) u i).eq_or_lt with hz|hz
      · exact hz.symm
      exact h u u (lt_of_le_of_ne (hq u) (Ne.symm he'.1))
        (lt_of_le_of_ne (hr u) (Ne.symm he'.2)) i hz
    have := A.row _ (A.chosen p) u
    simp [hz] at this
  rw [eq (q+r) (by simp),eq q (by simp),eq r (by simp),gain,gain,gain,
    hm,splitEnergy hd,splitEnergy disj]
  ring

def spectral : Spectral U D where
  M := A.M
  F := A.F
  nonneg p := A.nn _ (A.chosen p)
  total p := A.row _ (A.chosen p)
  exact_gain _ _ := rfl
  measured p _ _ hq := A.maximum hq (A.chosen p)
  cont := by
    apply cont_envelope A.compact
    intro p hp
    refine ⟨⟨A.M p,A.chosen p,rfl⟩,?_⟩
    rintro _ ⟨N,hN,rfl⟩
    exact A.maximum hp.1 hN
  homogeneous _ hp _ ht := A.hom hp ht
  blocks := A.block

end Diagonal
open Lean in
run_cmd do
  for n in #[``Diagonal.maximum, ``Diagonal.hom, ``Diagonal.block, ``Diagonal.spectral] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Measured
end
