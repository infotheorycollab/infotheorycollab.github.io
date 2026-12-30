import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PermutationKey
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellSoftCovering

/-! Theorem 2(2). The permutation book used by the soft-covering estimate
induces precisely the ordered iid support book in the ML failure bound. -/
open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n w M : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]


def keylessSupport (S : ShellWord n w) (σ : Equiv.Perm (Fin n)) : ShellWord n w :=
  ⟨S.val.map σ.symm.toEmbedding,mem_powersetCard.mpr
    ⟨subset_univ _, (card_map _).trans (mem_powersetCard.mp S.property).2⟩⟩

theorem keylessSupport_mean (S : ShellWord n w) (f : ShellWord n w → ℝ) :
    (∑ σ, f (keylessSupport S σ)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ) =
    (∑ T, f T) / Fintype.card (ShellWord n w) := by
  let F := fun T => if h : T ∈ binarySupports n w then f ⟨T,h⟩ else 0
  have he (σ : Equiv.Perm (Fin n)) : f (keylessSupport S σ) =
      F (S.val.map σ.symm.toEmbedding) :=
    by
      change f (keylessSupport S σ) = F (keylessSupport S σ).val
      unfold F
      rw [dif_pos (keylessSupport S σ).property]
  have hh : (∑ T ∈ binarySupports n w, F T) = ∑ T, f T := by
    rw [← sum_finset_coe F]
    exact sum_congr rfl fun T _ => dif_pos T.property
  simp_rw [he]
  have hinv : (∑ σ : Equiv.Perm (Fin n), F (S.val.map σ.symm.toEmbedding)) =
      ∑ σ : Equiv.Perm (Fin n), F (S.val.map σ.toEmbedding) :=
    Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl
  rw [hinv]
  rw [permutationKey_mean,shellMean,hh,Fintype.card_coe]

theorem keylessBook_mean (S : ShellWord n w) (f : (Fin M → ShellWord n w) → ℝ) :
    (∑ X : Fin M → Equiv.Perm (Fin n), f (keylessSupport S ∘ X)) /
      Fintype.card (Fin M → Equiv.Perm (Fin n)) =
    (∑ Y, f Y) / Fintype.card (Fin M → ShellWord n w) := by
  let T := ShellWord n w
  let G := Equiv.Perm (Fin n)
  let g := keylessSupport S
  have h (Y : Fin M → T) :
      (∑ X : Fin M → G, if g ∘ X = Y then (1:ℝ) else 0) / Fintype.card (Fin M → G) =
      1 / (Fintype.card (Fin M → T) : ℝ) := by
    let H := fun (i : Fin M) (σ : G) => if g σ = Y i then (1:ℝ) else 0
    have hd (X : Fin M → G) : (if g ∘ X = Y then (1:ℝ) else 0) =
        ∏ i, H i (X i) := by
      simp only [H,Fintype.prod_boole,funext_iff,Function.comp_apply]
      split_ifs <;> rfl
    have hi (i : Fin M) : (∑ σ, H i σ) / Fintype.card G = 1 / (Fintype.card T : ℝ) := by
      simpa only [H,g,G,T,Finset.sum_ite_eq',mem_univ,ite_true] using
        keylessSupport_mean S (fun s => if s = Y i then (1:ℝ) else 0)
    simp_rw [hd]
    rw [← Fintype.prod_sum H]
    have hh : (∏ i, (∑ σ, H i σ) / Fintype.card G) =
        ∏ _ : Fin M, 1 / (Fintype.card T : ℝ) := prod_congr rfl fun i _ => hi i
    simpa only [prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow,
      one_pow] using hh
  calc
    _ = (∑ X : Fin M → G, ∑ Y, f Y * (if g ∘ X = Y then (1:ℝ) else 0)) /
        Fintype.card (Fin M → G) := by
      simp [mul_ite,g,G]
    _ = _ := by
      rw [sum_comm,Finset.sum_div,Finset.sum_div]
      refine sum_congr rfl fun Y _ => ?_
      rw [← mul_sum,mul_div_assoc,h Y,← mul_div_assoc,mul_one]

def keylessRows (W : DMC Bool Z) (S : ShellWord n w) (i : Fin n) :=
  dmcRow W (decide (i ∈ S.val))

theorem keylessRow_eq (W : DMC Bool Z) (S : ShellWord n w) (σ : Equiv.Perm (Fin n))
    (z : Fin n → Z) :
    (trueWordLaw (keylessRows W S ∘ σ)).pmf z = shellMLLaw W (keylessSupport S σ) z := by
  simp only [trueWordLaw,Function.comp_apply,keylessRows,dmcRow,shellMLLaw,
    DMC.power,keylessSupport,mem_map_equiv,Equiv.symm_symm]

theorem keylessRows_average (W : DMC Bool Z) (hw : w ≤ n) (S : ShellWord n w) :
    (permutedRows (keylessRows W S)).pmf =
      (binaryShell (dmcRow W false) (dmcRow W true) hw).pmf := by
  funext z
  refine Eq.trans ?_ (permutationKey_single W hw (fun _ : Unit => S) () z)
  change (∑ σ : Equiv.Perm (Fin n), (trueWordLaw (keylessRows W S ∘ σ)).pmf z) /
    Fintype.card (Equiv.Perm (Fin n)) = _
  congr 1
  exact Fintype.sum_equiv (Equiv.inv _) _ _ fun _ => rfl

def keylessEmpirical (W : DMC Bool Z) (X : Fin M → ShellWord n w) (z : Fin n → Z) :=
  (∑ i, shellMLLaw W (X i) z) / M

theorem keylessBook_covering (W : DMC Bool Z) (hw : w ≤ n) (S : ShellWord n w)
    (hW : ∀ z, 0 < W.trans false z) (T : ℝ) (hM : 0 < M) :
    let F := binaryShell (dmcRow W false) (dmcRow W true) hw
    (∑ X : Fin M → ShellWord n w, finiteTV (keylessEmpirical W X) F.pmf) /
      Fintype.card (Fin M → ShellWord n w) ≤
      multiDeletedMass (dmcRow W false) (keylessRows W S) T + √(exp T / M) / 2 := by
  intro F
  have h := multiSoftCovering (dmcRow W false) (keylessRows W S) hW T hM
  rw [keylessRows_average W hw S] at h
  rw [← keylessBook_mean S (fun X : Fin M → ShellWord n w =>
    finiteTV (keylessEmpirical W X) F.pmf)]
  have he (X : Fin M → Equiv.Perm (Fin n)) :
      keylessEmpirical W (keylessSupport S ∘ X) = multiEmpirical (keylessRows W S) X := by
    funext z
    simp only [multiEmpirical,keylessEmpirical,Fintype.card_fin,keylessRow_eq,
      Function.comp_apply]
  simp_rw [he]
  exact h

end
open Lean in
run_cmd do
  for decl in [``keylessSupport,
      ``keylessSupport_mean,
      ``keylessBook_mean,
      ``keylessRows,
      ``keylessRow_eq,
      ``keylessRows_average,
      ``keylessEmpirical,
      ``keylessBook_covering] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

