import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.UniversalRate
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {A B C D X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Chan.sideRates (N : Chan X A B) : Set ℝ :=
  {r | ∃ n d : ℕ, 0 < n ∧ 0 < d ∧ ∃ M : Matrix (X × Twin d) (Fin n) ℂ,
    Pure M ∧ Symmetric M ∧ coh (post N (twinSide d) M) = r}

def Chan.Qss (N : Chan X A B) := sSup N.sideRates

/-- Smith–Smolin–Winter Theorem 2 and Lemma 3, in the symmetric-vector
form (25), (27). The unassisted channel is a special case. -/
def SSW : Prop :=
  (∀ {I R E : Type} [Fintype I] [Fintype R] [Fintype E]
    [DecidableEq I] [DecidableEq R] [DecidableEq E] [Nonempty I] [Nonempty R] [Nonempty E]
    (N : Chan I R E), N.Q ≤ N.Qss) ∧
  (∀ {I R E J T F : Type} [Fintype I] [Fintype R] [Fintype E]
    [Fintype J] [Fintype T] [Fintype F]
    [DecidableEq I] [DecidableEq R] [DecidableEq E]
    [DecidableEq J] [DecidableEq T] [DecidableEq F]
    [Nonempty I] [Nonempty R] [Nonempty E] [Nonempty J] [Nonempty T] [Nonempty F]
    (N : Chan I R E) (L : Chan J T F), (N.tensor L).Qss = N.Qss + L.Qss)

lemma damping_score {d n : ℕ} (M : Matrix (Bit × Twin d) (Fin n) ℂ) (h : Symmetric M) :
    coh (post damping (twinSide d) M) = 0 := by
  have he : flipBC (post damping (twinSide d) M) = post damping (twinSide d) M := by
    ext ⟨⟨b,i⟩,e,j⟩ a
    simp only [flipBC,Matrix.submatrix_apply,Prod.swap_prod_mk,post,sideV,Matrix.mul_apply,
      Matrix.of_apply,twinSide,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
      id_eq,Fintype.sum_prod_type, Prod.mk.injEq,ite_and,← Finset.ite_sum_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    apply Finset.sum_congr rfl
    intro x _
    rw [damping_symm,h]
  have hk := coh_flip (post damping (twinSide d) M)
  rw [he] at hk
  linarith

lemma damping_ss_le : damping.Qss ≤ 0 := by
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨n,d,_,_,M,_,h,rfl⟩
  exact (damping_score M h).le

theorem damping_zero : damping.Q = 0 := by
  apply le_antisymm _ damping.Q_nonneg
  apply Chan.Q_le
  intro n hn
  apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
  apply Chan.Q1_le
  intro ρ _
  have he : (damping.power n).out ρ = (damping.power n).env ρ := by
    ext i j
    simp only [Chan.out,Chan.env,trR,trL,Matrix.of_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp_rw [power_symm i k, power_symm j k]
  rw [Chan.ic,he,sub_self]

variable [Nonempty X] [Nonempty A] [Nonempty B] [Nonempty Y] [Nonempty C] [Nonempty D]

theorem upper (h : SSW) (N : Chan X A B) : (N.tensor damping).Q ≤ N.Qss := by
  apply le_trans (h.1 _)
  rw [h.2]
  exact add_le_of_nonpos_right damping_ss_le

theorem universal_partner (h : SSW) (N : Chan X A B) :
    0 < (N.tensor damping).Q ↔ 0 < N.Qss := by
  refine ⟨fun k => k.trans_le (upper h N),?_⟩
  intro k
  by_contra! hz
  apply k.not_ge
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨n,d,hn,hd,M,hp,hs,rfl⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero d := ⟨hd.ne'⟩
  have he := (universal_rate N M hp hs).trans hz
  rw [div_le_iff₀ (by positivity : 0 < 4*(d:ℝ)*n^2), zero_mul] at he
  exact he

theorem universal_pair (h : SSW) (N : Chan X A B) (L : Chan Y C D)
    (hn : N.Q = 0) (hl : L.Q = 0) (hp : 0 < (N.tensor L).Q) :
    (N.Q = 0 ∧ 0 < (N.tensor damping).Q) ∨ (L.Q = 0 ∧ 0 < (L.tensor damping).Q) := by
  have hq := hp.trans_le (h.1 _)
  rw [h.2] at hq
  by_cases k : 0 < N.Qss
  · exact Or.inl ⟨hn,(universal_partner h N).mpr k⟩
  exact Or.inr ⟨hl,(universal_partner h L).mpr (by linarith)⟩


open Lean in
run_cmd do
  for n in #[``Chan.sideRates, ``Chan.Qss, ``SSW, ``damping_score, ``damping_ss_le, ``damping_zero, ``upper, ``universal_partner, ``universal_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
