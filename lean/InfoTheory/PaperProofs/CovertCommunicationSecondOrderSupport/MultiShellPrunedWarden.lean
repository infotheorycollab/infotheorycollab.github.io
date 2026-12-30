import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellSoftCovering
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PrunedWardenTV

/-! Warden total variation for the actual retained permutation codebook. -/

open InfoTheory Finset

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {n K M m : ℕ} {Z : Type*} [Fintype Z]

/-- The probability law underlying the empirical mass function. -/
def multiEmpiricalLaw {A : Type*} [Fintype A] [Nonempty A]
    (R : Fin n → ProbDist Z) (X : A → Equiv.Perm (Fin n)) : ProbDist (Fin n → Z) :=
  uniformWardenMixture (fun a => trueWordLaw (R ∘ X a)) univ univ_nonempty

theorem multiEmpiricalLaw_pmf {A : Type*} [Fintype A] [Nonempty A]
    (R : Fin n → ProbDist Z) (X : A → Equiv.Perm (Fin n)) :
    (multiEmpiricalLaw R X).pmf = multiEmpirical R X := by
  funext z
  simp only [multiEmpiricalLaw, uniformWardenMixture, multiEmpirical, card_univ]

/-- Restrict the empirical law along an injection of codeword indices. -/
theorem multiEmpirical_embed_tv {A B : Type*} [DecidableEq A]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (R : Fin n → ProbDist Z) (X : B → Equiv.Perm (Fin n)) (f : A ↪ B) :
    finiteTV (multiEmpirical R (X ∘ f)) (multiEmpirical R X) ≤
      1 - (Fintype.card A : ℝ) / Fintype.card B := by
  unfold multiEmpirical
  exact embeddedWarden_tv (fun i => trueWordLaw (R ∘ X i)) f

/-- The retained warden law moves by at most the fraction of removed pairs. -/
theorem multiPrunedWarden_tv (R : Fin n → ProbDist Z)
    (X : Fin K → Fin (M+1) → Equiv.Perm (Fin n))
    {S : Finset (Fin K)} (hS : S.Nonempty)
    (e : ↥S → Fin m ↪ Fin (M+1)) (hm : 0 < m) (hK : 0 < K)
    {η : ℝ} (hcount : (1-2*η)*(K:ℝ)*((M+1:ℕ):ℝ) - K ≤ (S.card:ℝ)*m) :
    finiteTV (multiEmpirical R (fun p : ↥S × Fin m => X p.1.val (e p.1 p.2)))
      (multiEmpirical R (Function.uncurry X)) ≤ 2*η + 1 / ((M+1:ℕ):ℝ) := by
  letI : Nonempty ↥S := let ⟨k, hk⟩ := hS; ⟨⟨k, hk⟩⟩
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let f : ↥S × Fin m ↪ Fin K × Fin (M+1) :=
    ⟨fun p => (p.1.val, e p.1 p.2), by
      rintro ⟨k, i⟩ ⟨l, j⟩ h
      have hkl : k = l := Subtype.ext (congrArg Prod.fst h)
      subst l
      exact Prod.ext rfl ((e k).injective (congrArg Prod.snd h))⟩
  have htv := multiEmpirical_embed_tv R (Function.uncurry X) f
  have hcomp : Function.uncurry X ∘ f = fun p : ↥S × Fin m => X p.1.val (e p.1 p.2) := rfl
  rw [hcomp] at htv
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.cast_mul] at htv
  refine htv.trans ?_
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hM : (0:ℝ) < ((M+1:ℕ):ℝ) := by positivity
  have hdiv : ((1-2*η)*(K:ℝ)*((M+1:ℕ):ℝ) - K) / ((K:ℝ)*((M+1:ℕ):ℝ)) ≤
      ((S.card:ℝ)*m) / ((K:ℝ)*((M+1:ℕ):ℝ)) :=
    div_le_div_of_nonneg_right hcount (mul_nonneg hk.le hM.le)
  have heq : ((1-2*η)*(K:ℝ)*((M+1:ℕ):ℝ) - K) / ((K:ℝ)*((M+1:ℕ):ℝ)) =
      1-2*η - 1 / ((M+1:ℕ):ℝ) := by
    field_simp [hk.ne', hM.ne'] <;> ring
  rw [heq] at hdiv
  linarith only [hdiv]

end

open Lean in
run_cmd do
  for decl in #[``multiEmpiricalLaw_pmf, ``multiEmpirical_embed_tv, ``multiPrunedWarden_tv] do
    let extra := (← Lean.collectAxioms decl).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
