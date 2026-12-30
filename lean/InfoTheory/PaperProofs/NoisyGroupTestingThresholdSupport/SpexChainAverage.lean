import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexChainProfile
import InfoTheory.PaperProofs.NoisyGroupTestingThresholdSupport.SpexItemAverage

/-! Average success for balanced labels. Both tests use the same outcome vector. -/

namespace InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Finset
open scoped Classical

theorem observation_nonneg {n T : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (pool : Fin T → Finset (Fin n)) (S : Finset (Fin n)) (E : (Fin T → Bool) → Prop) :
    0 ≤ observationProb p pool S E := by
  unfold observationProb
  apply sum_nonneg
  intro b _
  split
  · apply prod_nonneg
    intro j _
    unfold noisyRowMass
    split
    · exact sub_nonneg.mpr hp.2
    · exact hp.1
  · exact le_rfl

namespace ChainConfig

variable {θ p x β : ℝ} (K : ChainConfig θ p x β) {n J R B m budget : ℕ} [Nonempty (Fin B)]
variable {g : Fin n → Fin (J*K.s)} {S : Finset (Fin n)}

theorem balanced_success (hp : p ∈ Set.Ioo (0:ℝ) (1/2)) (hx : 0 < x)
    (hb : 1 < B) (hm : (m:ℝ)/(B-1:ℝ) ≤ (x+K.z)/K.s) (h : Balanced g S m)
    (he : weight (fun a : Fin n → Fin (R*K.s) → Fin B =>
      ¬Expands (K.design g a) univ (R*K.s) budget K.η) ≤
        (Fintype.card (Fin n → Fin (R*K.s) → Fin B):ℝ)*(2/(n+1:ℝ))) :
    (Fintype.card (Fin n → Fin (R*K.s) → Fin B):ℝ) *
        (1-K.risk (R*K.s) n S.card budget) ≤
      ∑ a : Fin n → Fin (R*K.s) → Fin B, K.success g a S := by
  let D := R*K.s
  let P (a : Fin n → Fin D → Fin B) (i : Fin n) :=
    observationProb p (K.design g a) S (fun b =>
      i ∈ exceptional (K.design g a) b (chainWeights g K.w) (groupID g) S
        (K.τ*D) (K.η*K.C*D))
  let Q (a : Fin n → Fin D → Fin B) (i : Fin n) :=
    observationProb p (K.design g a) S (badMargin (K.design g a) S D K.c K.η i)
  have hp' : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1.le,by linarith [hp.2]⟩
  have hh (i : Fin n) := chain_tail (R := R) hp hx.le K.he.le K.hz.1.le hb hm K.ho K.hD h i
    K.τ (K.η*K.C)
  have hP := item_average S P (fun H => Real.exp (-(D:ℝ)*K.first H)) hh
  have hq : Real.exp (-(x+K.d)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [K.hz.1,K.hz.2])⟩
  have hu (i) (j : Fin D) : Real.exp (-(x+K.d)) ≤ clearProb B (sameBand g) S i j :=
    (Real.exp_le_exp.mpr (by linarith [K.hz.2] : -(x+K.d) ≤ -(x+K.z))).trans
      (chain_clear hb hx.le K.hz.1.le hm h i j).1
  have hQ := item_average S Q (fun H => Real.exp (-(D:ℝ)*K.last H)) (by
    intro i
    rw [neg_mul]
    exact bad_margin_le (chain_groups g) hp K.hu hq S i (hu i) K.c K.η)
  unfold risk
  rw [← sub_sub,← sub_sub (1:ℝ)]
  refine item_success P Q (fun a => K.success g a S) (fun a => Expands (K.design g a) univ D budget K.η) (by positivity) he hP hQ
    (fun a => K.success_nonneg hp' g a S)
    (fun a i => observation_nonneg hp' _ _ _) (fun a i => observation_nonneg hp' _ _ _) ?_
  intro a ha
  unfold P
  rw [mul_right_comm K.η K.C]
  exact finite_success hp' ha (g := groupID g) (fun i => (g i).isLt) K.hC (K.bounded (R := R) (B := B) g) S (K.τ*D) K.c

end ChainConfig
end InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex

open Lean InfoTheory.PaperProofs.NoisyGroupTestingThreshold.SignedSpex.ChainConfig in
run_cmd do
  let axs ← collectAxioms ``balanced_success
  let extra := axs.filter fun a => !#[``propext,``Classical.choice,``Quot.sound].contains a
  unless extra.isEmpty do throwError "Non-standard axioms: {extra}"
