import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildConfig
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildMarkov

/-! Uniform constant-list row recovery and the common inner map. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode InfoTheory.PaperProofs.CssStabilizerGvBarriers
open scoped Classical

variable {p η z : ℝ} {M J N b H a : ℕ} {x : ℚ} {L : List (Step p)}

def Row (D : Step p) (η : ℝ) (M J N b H : ℕ) : Prop :=
  ∃ (A C : Type) (fc : Fintype C) (_ : A ≃ BitVector (D.W M*b)) (X : C → Fin N → A),
    @Fintype.card C fc = 2^(b*D.K M N) ∧ Function.Injective X ∧
    Nonempty (Recovery X (fun _ : Unit => 2^J) (fun _ => ⌈((D.r:ℝ)+η)*N⌉₊) H)

def Small (G : Inner a (M*b)) (J : ℕ) (D : Step p) : Prop :=
  ∀ y, (Nested.localSet G (Nested.initial a (dim M D.e*b)) D.t y).card ≤ 2^J

theorem inner (C : Config L) (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (d : Chain p L x z)
    (hb : 0 < b)
    (hf : 2*Fintype.card L.toFinset < 2^(C.M*b)) (rows : List (BitVector (dim C.M x*b)))
    (hl : ∀ v, v ∈ rows) :
    ∃ G : Inner (dim C.M x*b) (C.M*b), Function.Injective G ∧ ∀ D ∈ L, Small G C.J D := by
  have hx := chain_end d hp
  have ha := (Nat.floor_lt (mul_nonneg hx.1.1 (Nat.cast_nonneg C.M))).mpr
    (mul_lt_of_lt_one_left (Nat.cast_pos.mpr C.mult) hx.1.2)
  let k (i : L.toFinset) := dim C.M i.val.e*b
  let t (i : L.toFinset) : ℝ := i.val.t
  have hi (i : L.toFinset) : i.val ∈ L := List.mem_toFinset.mp i.property
  have hk (i : L.toFinset) : k i ≤ dim C.M x*b :=
    Nat.mul_le_mul_right b (dim_mono _ (hx.2 _ (hi i)))
  have ht (i : L.toFinset) : t i ∈ Set.Icc (0:ℝ) (1/2) :=
    Set.Ioo_subset_Icc_self (i.val.ball_mem hp)
  have hc (i : L.toFinset) : (k i:ℝ) ≤ (c (t i)-C.η)*(C.M*b:ℕ) := by
    unfold k t
    rw [Nat.cast_mul,Nat.cast_mul,(C.fits _ (hi i)).2.1,mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(C.slack _ (hi i)).1]) (by positivity)
  have h := Nested.small_lists k t (C.η:ℝ) rows hl
    (Nat.mul_lt_mul_of_pos_right ha hb) hf hk ht hc C.rank
  exact ⟨_,h.1,fun D hD y => (h.2 ⟨D,List.mem_toFinset.mpr hD⟩ y).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩

open Lean in
run_cmd do
  for n in #[``Row, ``Small, ``inner] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
