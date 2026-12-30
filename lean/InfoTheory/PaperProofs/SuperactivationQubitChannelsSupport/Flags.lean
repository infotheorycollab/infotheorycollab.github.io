import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Pure
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq B] [DecidableEq C]

def Apart (M N : Matrix (B × C) A ℂ) : Prop :=
  ∀ i j a b, M i a ≠ 0 → N j b ≠ 0 → i.1 ≠ j.1 ∧ i.2 ≠ j.2

def flipBC (M : Matrix (B × C) A ℂ) := M.submatrix Prod.swap id

lemma rhoE_flip (M : Matrix (B × C) A ℂ) : rhoE M = rhoB (flipBC M) := by
  ext i j
  simp only [rhoE,rhoB,flipBC,trR,trL,Matrix.of_apply,Matrix.mul_apply,
    Matrix.submatrix_apply,Prod.swap_prod_mk,Matrix.conjTranspose_apply,id_eq]

variable {M N : Matrix (B × C) A ℂ}

lemma Apart.flip (h : Apart M N) : Apart (flipBC M) (flipBC N) := by
  intro i j a b u v
  exact (h i.swap j.swap a b u v).symm

lemma Apart.scale (h : Apart M N) (x y : ℂ) : Apart (x • M) (y • N) := by
  intro i j a b u v
  apply h i j a b <;> intro k
  · exact u (by simp [k])
  exact v (by simp [k])

lemma Apart.add (h : Apart M N) {L : Matrix (B × C) A ℂ} (k : Apart M L) :
    Apart M (N + L) := by
  intro i j a b u v
  by_cases hz : N j b = 0
  · exact k i j a b u (by simpa [hz] using v)
  exact h i j a b u hz

lemma Apart.left_add (h : Apart M N) : rhoB (M+N) = rhoB M + rhoB N := by
  ext i j
  simp only [rhoB,trR,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.add_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro a _
  have e (i j : B) : M (i,c) a = 0 ∨ N (j,c) a = 0 := by
    by_contra! hk
    exact (h _ _ _ _ hk.1 hk.2).2 rfl
  rcases e i j with h₁|h₁ <;> rcases e j i with h₂|h₂ <;> simp [h₁,h₂]

lemma Apart.left_orth (h : Apart M N) : rhoB M * rhoB N = 0 := by
  ext i j
  rw [Matrix.zero_apply,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : ∀ c a, M (k,c) a = 0
  · simp [rhoB,trR,Matrix.mul_apply,hk]
  push Not at hk
  obtain ⟨c,a,hk⟩ := hk
  have he (d b) : N (k,d) b = 0 := by
    by_contra hb
    exact (h _ _ _ _ hk hb).1 rfl
  simp [rhoB,trR,Matrix.mul_apply,he]

lemma Apart.coh_add (h : Apart M N) : coh (M+N) = coh M + coh N := by
  have hf : flipBC (M+N) = flipBC M + flipBC N := rfl
  rw [coh,coh,coh,rhoE_flip,rhoE_flip,rhoE_flip,hf,
    h.left_add,h.flip.left_add,S_add h.left_orth,S_add h.flip.left_orth]
  ring

lemma coh_sum {I : Type} (F : I → Matrix (B × C) A ℂ)
    (h : ∀ i j, i ≠ j → Apart (F i) (F j)) (s : Finset I) :
    coh (∑ i ∈ s, F i) = ∑ i ∈ s, coh (F i) := by
  induction s using Finset.induction_on with
  | empty =>
    have hz : coh (0 : Matrix (B × C) A ℂ) = 0 := by
      simpa using coh_scale (0 : Matrix (B × C) A ℂ) 0
    simp [hz]
  | @insert i s hi ih =>
    have hz : Apart (F i) (∑ j ∈ s, F j) := by
      intro a b x y u v
      rw [Matrix.sum_apply] at v
      obtain ⟨j,hj,he⟩ := Finset.exists_ne_zero_of_sum_ne_zero v
      exact h _ _ (by rintro rfl; exact hi hj) a b x y u he
    rw [Finset.sum_insert hi, Finset.sum_insert hi,hz.coh_add,ih]


open Lean in
run_cmd do
  for n in #[``Apart, ``flipBC, ``rhoE_flip, ``Apart.flip, ``Apart.scale, ``Apart.add, ``Apart.left_add, ``Apart.left_orth, ``Apart.coh_add, ``coh_sum] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
