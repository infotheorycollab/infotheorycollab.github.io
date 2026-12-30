import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedPass
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedSize

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {a m : ℕ}

lemma translate (u v : BitVector m) (y : Fin m → Fin 2) :
    hammingDistVec (showBits (readBits y - (u-v))) (showBits v) =
      hammingDistVec y (showBits u) := by
  unfold hammingDistVec
  congr 1
  apply Finset.filter_congr
  intro i _
  simp only [showBits,readBits,Pi.sub_apply]
  rw [ne_eq,ne_eq,bits.injective.eq_iff,sub_eq_iff_eq_add]
  rw [show v i + (u i - v i) = u i by abel, bits.symm_apply_eq]

lemma translate_member (G : BitVector a →ₗ[ZMod 2] BitVector m)
    (U V : BitSubspace a) (t : ℝ) (y : Fin m → Fin 2)
    {x v : BitVector a} (hx : x ∈ localSet G U t y) (hv : v ∈ V) :
    v ∈ localSet G V t (showBits (readBits y - G (x-v))) := by
  simp only [localSet,Finset.mem_filter,Set.mem_toFinset,SetLike.mem_coe,
    Known.mem_hammingBall] at hx ⊢
  rw [map_sub,translate]
  exact ⟨hv,hx.2⟩

lemma double_count (G : BitVector a →ₗ[ZMod 2] BitVector m)
    {U V : BitSubspace a} (h : V ≤ U) {t : ℝ} {L : ℕ}
    (hh : ∀ y, (localSet G V t y).card ≤ L) (y : Fin m → Fin 2) :
    (localSet G U t y).card * 2^rank V ≤ 2^rank U * L := by
  let D := (U : Set (BitVector a)).toFinset
  let S := (V : Set (BitVector a)).toFinset
  let B := fun u => localSet G V t (showBits (readBits y - G u))
  let f : BitVector a × BitVector a → (Σ _ : BitVector a, BitVector a) :=
    fun z => ⟨z.1-z.2,z.2⟩
  have hi : Function.Injective f := by
    rintro ⟨x,v⟩ ⟨z,w⟩ he
    have h₁ : x-v = z-w := congrArg Sigma.fst he
    have h₂ : v = w := congrArg (fun z => z.2) he
    subst w
    exact Prod.ext (sub_left_inj.mp h₁) rfl
  have hf : ((localSet G U t y) ×ˢ S).card ≤ (D.sigma B).card := by
    apply Finset.card_le_card_of_injOn f _ hi.injOn
    rintro ⟨x,v⟩ hx
    obtain ⟨hx,hv⟩ := Finset.mem_product.mp hx
    have hu : x ∈ U := by simpa using (Finset.mem_filter.mp hx).1
    have hw : v ∈ V := by simpa [S] using hv
    exact Finset.mem_sigma.mpr ⟨by simpa [D,f] using U.sub_mem hu (h hw),
      translate_member G U V t y hx hw⟩
  rw [Finset.card_product,Finset.card_sigma] at hf
  have hh' := hf.trans (Finset.sum_le_sum (s:=D)
    (g:=fun _ => L) (fun u _ => hh (showBits (readBits y - G u))))
  simpa only [D,S,Finset.sum_const,smul_eq_mul,subspace_card] using hh'

lemma projected {Y : Type} [DecidableEq Y] (proj : BitVector a → Y)
    (G : BitVector a →ₗ[ZMod 2] BitVector m) {U V : BitSubspace a} (h : V ≤ U)
    {t : ℝ} {J : ℕ} (hh : ∀ y, (localSet G V t y).card ≤ 2^(J-1)) (y : Fin m → Fin 2) :
    ((localSet G U t y).image proj).card ≤ 2^(J-1+rank U-rank V) := by
  apply Finset.card_image_le.trans
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^rank V)
  have he : rank V ≤ rank U := Submodule.finrank_mono h
  rw [← pow_add,Nat.sub_add_cancel (by omega),pow_add,mul_comm (2^(J-1))]
  exact double_count G h hh y


open Lean in
run_cmd do
  for n in #[``translate, ``translate_member, ``double_count, ``projected] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
