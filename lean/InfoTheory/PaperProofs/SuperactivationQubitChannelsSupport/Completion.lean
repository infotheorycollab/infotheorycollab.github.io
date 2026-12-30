import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.OneWay
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {A B C D X Y E F : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype X] [Fintype Y] [Fintype E] [Fintype F]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq E] [DecidableEq F]
open scoped MatrixOrder

def pin (i : A) : Op A := Matrix.single i i 1

lemma pin_sum (U : Op A) : ∑ i, (pin i * U)ᴴ * (pin i * U) = Uᴴ * U := by
  have hs : ∑ i : A, (pin i)ᴴ * pin i = 1 := by
    ext x y
    by_cases h : x = y <;>
      simp [pin,Matrix.sum_apply,Matrix.mul_apply,Matrix.single_apply,apply_ite star,ite_mul,
        mul_ite,ite_and,← Finset.ite_sum_zero,Matrix.one_apply,h,Ne.symm]
  simp_rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (pin _)ᴴ (pin _)]
  rw [← Matrix.mul_sum,← Matrix.sum_mul,hs,Matrix.one_mul]

lemma pin_cond (i : A) (ρ : Op (A × B)) :
    conditional (alice (pin i) ρ) = 0 := by
  let V := basisMap (fun b : B => (i,b))
  have hv : Vᴴ * V = 1 := basisMap_iso (fun _ _ e => congrArg Prod.snd e)
  have ht : pin i ⊗ₖ (1 : Op B) = V * Vᴴ := by
    ext ⟨x,b⟩ ⟨y,c⟩
    simp [V,pin,Matrix.single_apply,Matrix.mul_apply,Matrix.one_apply,basisMap,
      apply_ite star,ite_mul,mul_ite,ite_and,← Finset.ite_sum_zero]
    split_ifs <;> simp_all
  have he : alice (pin i) ρ = V * (Vᴴ * ρ * V) * Vᴴ := by
    simp only [alice,ht,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hh (T : Op B) : trL (V*T*Vᴴ) = T := by
    ext x y
    simp [V,trL,Matrix.mul_apply,Fintype.sum_prod_type,basisMap,
      apply_ite star,ite_mul,mul_ite,ite_and,← Finset.ite_sum_zero]
  rw [conditional,he,hh,S_iso _ hv,sub_self]

lemma completion {ρ : Op (A × B)} (hp : ρ.PosSemidef) (K : Op A)
    (he : 0 < conditional (alice K ρ)) :
    ∃ (r : ℕ) (L : Fin r → Op A), (∑ i, (L i)ᴴ * L i) = 1 ∧
      0 < ∑ i, conditional (alice (L i) ρ) := by
  obtain ⟨c,hc,hk⟩ := unit_bound K
  let T := (c:ℂ) • K
  let U := CFC.sqrt ((1 : Op A) - Tᴴ * T)
  have hu : Uᴴ * U = 1 - Tᴴ * T := by
    have hr : U.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    rw [hr.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hk.nonneg
  let M : Option A → Op A := fun i => i.elim T (fun a => pin a * U)
  let e := (Fintype.equivFin (Option A)).symm
  refine ⟨_,M ∘ e,?_,?_⟩
  · change ∑ i, (M (e i))ᴴ * M (e i) = 1
    rw [e.sum_comp (fun a => (M a)ᴴ * M a),Fintype.sum_option]
    simp only [M,Option.elim_none,Option.elim_some,pin_sum,hu,add_sub_cancel]
  change 0 < ∑ i, conditional (alice (M (e i)) ρ)
  rw [e.sum_comp (fun a => conditional (alice (M a) ρ)),Fintype.sum_option]
  have hz (a : A) : conditional (alice (M (some a)) ρ) = 0 := by
    change conditional (alice (pin a * U) ρ) = 0
    rw [← alice_mul,pin_cond]
  simp only [hz,Finset.sum_const_zero,add_zero]
  change 0 < conditional (alice ((c:ℂ) • K) ρ)
  rw [alice_smul,cond_smul (ρ:=alice K ρ) (hp.mul_mul_conjTranspose_same _) (mul_pos hc hc).le]
  exact mul_pos (mul_pos hc hc) he

theorem distills_iff {ρ : Op (A × B)} (h : IsState ρ) : OneWay ρ ↔ Postselect ρ := by
  refine ⟨oneWay_select,?_⟩
  rintro ⟨n,hn,K,hk⟩
  exact ⟨n,hn,completion (copies_pos h n) K hk⟩


open Lean in
run_cmd do
  for n in #[``pin, ``pin_sum, ``pin_cond, ``completion, ``distills_iff] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
