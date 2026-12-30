import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Single
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Bounds

/-! Fano and common-channel accounting, with arbitrary dependent receiver alphabets. -/
namespace InfoTheory.PaperProofs.Dmbc
open Solutions.WiretapWithFeedbackCapacitySupport Finset Bridge
open scoped Classical
noncomputable section

variable {Ω A B C : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  (P : ProbDist Ω)

lemma private_rate [Nonempty A] [Nonempty B] (m : Ω → A) (v : Ω → B) (u : Ω → C)
    (d : C → B → A) {ε : ℝ}
    (he : (∑ x, if d (u x) (v x) ≠ m x then P.pmf x else 0) ≤ ε) :
    Hc P m u ≤ log2 (Fintype.card B) - Hc P v (fun x ↦ (m x,u x)) +
      1 + ε * log2 (Fintype.card A) := by
  let obs := fun x ↦ (v x,u x)
  let J := P.map fun x ↦ (m x,obs x)
  let g := fun t : B × C ↦ d t.2 t.1
  have ep : estErrorProb J g ≤ ε := by
    have h := sum_map P (fun x ↦ (m x,obs x))
      (fun a ↦ if g a.2 ≠ a.1 then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at h
    exact le_trans h.le he
  have hlog : 0 ≤ log2 (Fintype.card A) :=
    (condEntropy_nonneg J).trans (condEntropy_le_log2_card J)
  have hf : Hc P m obs ≤ 1 + ε * log2 (Fintype.card A) :=
    (fano_inequality_card J g).trans (add_le_add
      (Known.binaryEntropy_le_one (estErrorProb_nonneg J g) (estErrorProb_le_one J g))
      (mul_le_mul_of_nonneg_right ep hlog))
  have hswap : Hc P (fun x ↦ (m x,v x)) u = Hc P (fun x ↦ (v x,m x)) u := by
    apply swapCond P (fun _ _ ↦ Iff.rfl)
    intro x y _
    simp only [Prod.mk.injEq,and_comm]
  rw [Hc_chain,Hc_chain] at hswap
  unfold obs at hf
  linarith [Hc_card P v u]

variable {I : Type} [Fintype I] {M : I → Type} [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]

lemma log_msg : log2 (Fintype.card (Msg M)) = ∑ i, log2 (Fintype.card (M i)) := by
  unfold log2 Msg
  rw [Fintype.card_pi,Nat.cast_prod,Real.log_prod (fun i _ ↦ by positivity),sum_div]

theorem common_budget (m : Ω → Msg M) (hm : P.map m = ProbDist.uniform) (u : Ω → C) :
    (∑ i, (log2 (Fintype.card (M i)) - Hc P (fun x ↦ m x i) u)) ≤
      H P u - Hc P u m := by
  have he : H P m = log2 (Fintype.card (Msg M)) := by
    rw [H,hm,Known.shannonEntropy_uniform]
  rw [sum_sub_distrib,← log_msg]
  have eq := condTuple P m u
  rw [Hc_eq,H_swap] at eq
  rw [Hc_eq]
  linarith

variable {X Z Y : Type} {Xp Zp Yp : I → Type} {n : ℕ}
    (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
    [Fintype Z] [∀ i, Fintype (Zp i)] (μ : ProbDist (Bundle Z Zp))
    (e : Enc M (Bundle Z Zp) (Bundle X Xp) n) (d : Dec M Y Yp n)

abbrev Sample (M : I → Type) (Z : Type) (Zp : I → Type) (n : ℕ) :=
  Path (Msg M) (Bundle Z Zp) n

abbrev sampleLaw (M : I → Type) [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
    (μ : ProbDist (Bundle Z Zp)) (n : ℕ) : ProbDist (Sample M Z Zp n) :=
  law ProbDist.uniform μ n

def publicWord (w : Sample M Z Zp n) := fun t ↦ (output φ ψ e w.1 w.2 t).1
def privateWord (i : I) (w : Sample M Z Zp n) := fun t ↦ (output φ ψ e w.1 w.2 t).2 i

lemma error_event (i : I) :
    (∑ w, if d i (publicWord φ ψ e w) (privateWord φ ψ e i w) ≠ w.1 i
      then (sampleLaw M μ n).pmf w else 0) ≤ error φ ψ μ e d := by
  unfold error
  rw [Fintype.sum_prod_type,sum_div]
  refine sum_le_sum fun m _ ↦ ?_
  rw [sum_div]
  refine sum_le_sum fun z _ ↦ ?_
  have hp : 0 ≤ (iid μ n).pmf z / (Fintype.card (Msg M) : ℝ) :=
    div_nonneg ((iid μ n).nonneg z) (by positivity)
  split
  · next h =>
    have h' : ¬success φ ψ e d m z := fun hs ↦ h (hs i)
    rw [if_neg h']
    change 1 / (Fintype.card (Msg M) : ℝ) * (iid μ n).pmf z ≤ _
    exact le_of_eq (by ring)
  · split
    · simp
    · exact hp

end
end InfoTheory.PaperProofs.Dmbc
