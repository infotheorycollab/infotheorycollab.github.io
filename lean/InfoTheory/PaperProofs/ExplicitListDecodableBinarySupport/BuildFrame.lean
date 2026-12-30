import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildTree
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildDimension
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildPad

/-! Fixed-depth reduction to the folded outer list-recovery step. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode InfoTheory.PaperProofs.CssStabilizerGvBarriers Filter Set
open scoped Classical

variable {p R z : ℝ} {L : List (Step p)} {x : ℚ}

def Config.H (C : Config L) := ⌈((2:ℝ)^C.J/(C.η:ℝ))^(C.w-1)⌉₊

def Folded : Prop :=
  ∀ {p : ℝ} {L : List (Step p)} (C : Config L) (D : Step p), D ∈ L →
    p ∈ Ioo (0:ℝ) (1/2) → ∀ b N : ℕ, 0 < b → 0 < N →
    0 < D.K C.M N → D.W C.M*N < 2^b → Row D C.η C.M C.J N b C.H

lemma folded_eventual (h : Folded) (C : Config L) (hp : p ∈ Ioo (0:ℝ) (1/2)) :
    ∀ᶠ n : ℕ in atTop, ∀ D ∈ L, Row D C.η C.M C.J (blocks C.M n) (bits n) C.H := by
  have hr : ∀ᶠ n : ℕ in atTop, ∀ D ∈ L.toFinset, 0 < D.K C.M (blocks C.M n) :=
    (eventually_all_finset _).mpr (fun D hD => per_row_rank C D (List.mem_toFinset.mp hD))
  filter_upwards [hr,eventually_ge_atTop 1,large_blocks C.M 1 C.mult] with n hk hn hN
  intro D hD
  have hb := (field_bounds hn).1
  refine h C D hD hp _ _ hb hN (hk D (List.mem_toFinset.mpr hD)) ?_
  have he : (D.e:ℝ) ≤ 1 := D.stop.le.trans (c_maps hp).2.le
  have hw : D.W C.M ≤ C.M :=
    (Nat.sub_le _ _).trans (Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) he))
  exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ (hw.trans (Nat.le_mul_of_pos_right C.M hb))).trans
    (padding _ _ C.mult hn).1) (field_bounds hn).2.1

theorem frame (h : Folded) (d : Chain p L x z) (C : Config L) (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hR : 0 < R) (hz : R < z) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ R*n → Nonempty (Binary p k n (C.H^L.length)) := by
  filter_upwards [folded_eventual h C hp,message_budget d C hR hz,radius C.M C.mult hp.1 C.pos,
    eventually_ge_atTop (2*Fintype.card L.toFinset),eventually_ge_atTop 1] with n hf hm hr hi hn
  intro k hk
  have hb := (field_bounds hn).1
  have hu : 2*Fintype.card L.toFinset < 2^(C.M*bits n) :=
    (lt_of_le_of_lt hi (field_bounds hn).2.1).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ C.mult))
  obtain ⟨G,hG,hs⟩ := inner C hp d hb hu Finset.univ.toList (by simp)
  have ht := tree d hp (Nat.mul_pos C.mult hb)
    (fun D hD => Nat.mul_le_mul_right _ (dim_mono _ ((chain_end d hp).2 D hD)))
    C.slack hs hf
  exact exact_code ht hG (Nat.cast_le.mp (hk.trans hm)) (padding _ _ C.mult hn).1 hr

theorem fixed_depth (h : Folded) {s A B : ℕ} (hp : p ∈ Ioo (0:ℝ) (1/2))
    (hA : 0 < A) (hB : 0 < B) (hr : (A:ℝ)/B < depth p s) :
    ∃ (L : List (Step p)) (C : Config L), L.length = s ∧
      ∀ᶠ t in atTop, Nonempty (Binary p (A*t) (B*t) (C.H^s)) := by
  obtain ⟨L,x,z,d,hs,_,hz⟩ := chain hp hr
  obtain ⟨C⟩ := config hp L
  refine ⟨L,C,hs,?_⟩
  obtain ⟨n,hn⟩ := eventually_atTop.1 (frame h d C hp (by positivity) hz)
  filter_upwards [eventually_ge_atTop n] with t ht
  rw [← hs]
  apply hn _ (ht.trans (Nat.le_mul_of_pos_left _ hB))
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr hB).ne']

open Lean in
run_cmd do
  for n in #[``Config.H, ``Folded, ``folded_eventual, ``frame, ``fixed_depth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
