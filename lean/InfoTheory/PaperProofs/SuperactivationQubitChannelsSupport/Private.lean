import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Rail
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Padding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.SuperactivationQubitChannels
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate Classical

variable {X B E : Type} [Fintype X] [Fintype B] [Fintype E]
  [DecidableEq X] [DecidableEq B] [DecidableEq E]

lemma IsState.rank_pos {ρ : Op X} (h : IsState ρ) : 0 < ρ.rank := by
  rw [h.1.isHermitian.rank_eq_rank_diagonal, Matrix.rank_diagonal,Fintype.card_pos_iff]
  by_contra h0
  have he (i : X) : h.spectrum.pmf i = 0 := by
    by_contra hi
    exact h0 ⟨⟨i,hi⟩⟩
  have hs := h.spectrum.sum_one
  simp [he] at hs

structure Ensemble (X : Type) [Fintype X] where
  count : ℕ
  p : ProbDist (Fin count)
  ρ : Fin count → Op X
  state : ∀ i, IsState (ρ i)

def Ensemble.size (s : Ensemble X) := ∑ i, (s.ρ i).rank

lemma Ensemble.size_pos (s : Ensemble X) : 0 < s.size := by
  have hn : 0 < s.count := by
    by_contra! h
    have h0 : s.count = 0 := by omega
    haveI : IsEmpty (Fin s.count) := by rw [h0]; infer_instance
    simpa using s.p.sum_one
  haveI : NeZero s.count := ⟨hn.ne'⟩
  exact Finset.sum_pos (fun i _ => (s.state i).rank_pos) Finset.univ_nonempty

def Ensemble.holevo (s : Ensemble X) (M : Op X → Op B) :=
  S (∑ i, (s.p.pmf i:ℂ) • M (s.ρ i)) - ∑ i, s.p.pmf i * S (M (s.ρ i))

def Ensemble.gain (s : Ensemble X) (N : Chan X B E) :=
  s.holevo N.out - s.holevo N.env

def Chan.privateCap (N : Chan X B E) :=
  sSup {r | ∃ n : ℕ, 0 < n ∧ ∃ s : Ensemble (Fin n → X), s.gain (N.power n) / (n:ℝ) = r}

/-- Smith and Yard, supplementary Theorem, Eq. (4), with the sum of ranks
as the input dimension of the erasure channel. -/
def SmithYard : Prop :=
  ∀ {I R F : Type} [Fintype I] [Fintype R] [Fintype F]
    [DecidableEq I] [DecidableEq R] [DecidableEq F] [Nonempty I] [Nonempty R] [Nonempty F]
    (N : Chan I R F) (s : Ensemble I),
    ∃ τ : Op (I × Fin s.size), IsState τ ∧
      (N.tensor (erase (Fin s.size))).ic τ = s.gain N / 2

variable [Nonempty X] (N : Chan X B E)

lemma rail_rate {m : ℕ} (hm : 0 < m) :
    (N.tensor (erase (Fin m))).Q / (m:ℝ) ≤ (N.tensor damping).Q := by
  haveI : NeZero m := ⟨hm.ne'⟩
  apply (div_le_iff₀ (by exact_mod_cast hm : 0 < (m:ℝ))).mpr
  exact ((dualRail m).left N).capacity.trans (N.pad_right damping hm)

variable [Nonempty B] [Nonempty E]

theorem private_rate (h : SmithYard) (s : Ensemble X) :
    s.gain N / (2 * (s.size:ℝ)) ≤ (N.tensor (erase (Fin s.size))).Q / (s.size:ℝ) ∧
    (N.tensor (erase (Fin s.size))).Q / (s.size:ℝ) ≤ (N.tensor damping).Q := by
  haveI : NeZero s.size := ⟨s.size_pos.ne'⟩
  refine ⟨?_,rail_rate N s.size_pos⟩
  obtain ⟨τ,ht,he⟩ := h N s
  rw [div_mul_eq_div_div,← he]
  exact div_le_div_of_nonneg_right ((Chan.ic_le_Q1 _ ht).trans (Chan.Q1_le_Q _))
    (Nat.cast_nonneg _)

theorem private_activation (h : SmithYard) (hp : 0 < N.privateCap) :
    0 < (N.tensor damping).Q := by
  by_contra! hz
  apply hp.not_ge
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨n,hn,s,rfl⟩
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < (s.size:ℝ) := by exact_mod_cast s.size_pos
  obtain ⟨hb,hc⟩ := private_rate (N.power n) h s
  have h0 := ((hb.trans hc).trans (N.pad_left damping hn)).trans
    (mul_nonpos_of_nonpos_of_nonneg hz hn'.le)
  rw [div_le_iff₀ (by positivity : 0 < 2*(s.size:ℝ)),zero_mul] at h0
  exact div_nonpos_of_nonpos_of_nonneg h0 hn'.le


open Lean in
run_cmd do
  for n in #[``IsState.rank_pos, ``Ensemble, ``Ensemble.size, ``Ensemble.size_pos, ``Ensemble.holevo, ``Ensemble.gain, ``Chan.privateCap, ``SmithYard, ``rail_rate, ``private_rate, ``private_activation] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.SuperactivationQubitChannels
end
