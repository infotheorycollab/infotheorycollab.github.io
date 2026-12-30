import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.DataBits
import Mathlib.LinearAlgebra.Matrix.Rank
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

open scoped Kronecker
variable {F G X B E : Type} [Fintype F] [Fintype G] [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq F] [DecidableEq G] [DecidableEq X] [DecidableEq B] [DecidableEq E]
variable (N : Chan X B E) (M : Matrix (X × (F × G)) Bit ℂ)

def gap := coh (post N (1 : Op (F × G)) M) + coh (post N (basisMap Prod.swap) M)

lemma cut_gap {m l : ℕ} (f : F ↪ Word l) (g : G ↪ Word l) (hm : m+1=2*l) :
    cutBase N M (dataWord hm f g) (oddCut _) +
      cutBase N M (dataWord hm f g) (revCut (oddCut _)) = gap N M := by
  have he : (1 : Op (F × G)) = basisMap (fun p : F × G => (p.1,p.2)) := by
    ext i j; simp [basisMap,Matrix.one_apply,eq_comm]
  rw [gap,he,post_route,show (Prod.swap : F × G → G × F) = (fun p => (p.2,p.1)) from rfl,post_route]
  unfold cutBase
  congr 1
  · apply route_coh <;> intros <;>
      simp only [leftRead,rightRead,Prod.mk.injEq,data_odd,data_even]
  apply route_coh <;> intros <;>
      simp only [leftRead,rightRead,rev_rev,Prod.mk.injEq,data_odd,data_even]

lemma balanced_rank {T : Matrix X Bit ℂ} (h : Tᴴ * T = mixed 2) :
    (T*Tᴴ).rank = 2 ∧ (T*Tᴴ)*(T*Tᴴ) = (2:ℂ)⁻¹ • (T*Tᴴ) := by
  constructor
  · rw [rank_self_mul_conjTranspose,← rank_conjTranspose_mul_self,h,mixed,
      rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr (by norm_num))]
    simp
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Tᴴ,h,mixed,Matrix.smul_mul,Matrix.one_mul,
    Matrix.mul_smul]
  norm_num

def UniformTwo (ρ : Op X) := IsState ρ ∧ ρ.rank = 2 ∧ ρ * ρ = (2:ℂ)⁻¹ • ρ

theorem path_raw (hp : Pure M) {l n : ℕ} (hl : 0 < l) (hf : Fintype.card F ≤ 2^l)
    (hg : Fintype.card G ≤ 2^l) (hn : 64*l-48 ≤ n) :
    ∃ τ : Op (X × Word n), UniformTwo τ ∧
      (N.tensor (damping.power n)).ic τ = (1/2 : ℝ)^(2*l) * gap N M := by
  obtain ⟨f⟩ := bits_embed hf
  obtain ⟨g⟩ := bits_embed hg
  let m := 2*l-1
  have he : m+1=2*l := by unfold m; omega
  have hm : 0 < m := by omega
  have hn' : 32*(m+1)-48 ≤ n := by omega
  let D := dataWord he f g
  let A := sites hm hn' D
  have hi : Function.Injective D := data_inj f g he
  let T := encoded A (expand M m)
  have ht := iso_left X (basisMap_iso (sites_inj hm hn' D hi))
  have hr : Tᴴ * T = mixed 2 := by
    rw [show T = encoded (sites hm hn' D) (expand M m) from rfl,encoded,conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc _ _ (expand M m),ht,Matrix.one_mul]
    obtain ⟨i,hi'⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [hi',expand_balanced M hp]
  refine ⟨T*Tᴴ,⟨((expand_pure M hp m).apply ht).state,balanced_rank hr⟩,?_⟩
  rw [show T = encoded (sites hm hn' D) (expand M m) from rfl,cut_ic _ _ _
    (separate_sites hm hn' D),path_sum N M hm hn' D hp hi,cut_gap,he]


open Lean in
run_cmd do
  for n in #[``gap, ``cut_gap, ``balanced_rank, ``UniformTwo, ``path_raw] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
