import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Converse

namespace InfoTheory.PaperProofs.Dmbc
open Solutions.WiretapWithFeedbackCapacitySupport Finset Bridge
open scoped Classical
noncomputable section

variable {I X Y Z : Type} {Xp Yp Zp M : I → Type} {n : ℕ}
  (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
  [Fintype I] [Fintype Y] [Fintype Z] [∀ i, Fintype (Yp i)]
  [∀ i, Fintype (Zp i)] [∀ i, Fintype (M i)] [∀ i, Nonempty (M i)]
  (μ : ProbDist (Bundle Z Zp))
  (e : Enc M (Bundle Z Zp) (Bundle X Xp) n)

/-- The common charge and private residuals that suffice for the Fano argument. -/
def Charges (a : ℝ × (I → ℝ)) :=
  let P := sampleLaw M μ n
  let C := publicWord φ ψ e
  Hc P C Prod.fst = n * (a.1 + shannonEntropy μ.fst) ∧
  ∀ i, (n:ℝ) * ((base μ proj).2 i - a.2 i) ≤
    Hc P (privateWord φ ψ e i) (fun w ↦ (w.1 i,C w))

theorem charges_fb (hn : 0 < n) (he : Causal true e) :
    ∃ a ∈ auxSet μ, Charges φ ψ μ e a := by
  let Q : ProbDist (Msg M) := ProbDist.uniform
  let C := publicWord φ ψ e
  obtain ⟨a,ha,eq⟩ := average_mem Q μ proj C hn (stateNoise φ ψ he)
  refine ⟨a,ha,?_,?_⟩
  · have h := congrArg Prod.fst eq
    rw [Prod.fst_sum,blockPrice] at h
    change (n:ℝ) * a.1 = Hc (sampleLaw M μ n) C Prod.fst - _ at h
    change Hc (sampleLaw M μ n) C Prod.fst = _
    linarith
  · intro i
    refine le_trans ?_ (private_noise_bound φ ψ μ he i)
    have h := congrArg (fun v : ℝ × (I → ℝ) ↦ v.2 i) eq
    simp only [Prod.smul_snd,Pi.smul_apply,smul_eq_mul,Prod.snd_sum,Finset.sum_apply,
      rateAt,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    change (n:ℝ) * ((base μ proj).2 i - a.2 i) ≤
      ∑ t, Hc (law Q μ n) (fun w ↦ proj i (w.2 t).2) (state C t)
    linarith

theorem charges_nf (he : Causal false e) : Charges φ ψ μ e 0 := by
  let Q : ProbDist (Msg M) := ProbDist.uniform
  let P := law Q μ n
  let C := publicWord φ ψ e
  have hx (v w : Sample M Z Zp n) (hm : v.1 = w.1) (t : Fin n) :
      e v.1 v.2 t = e w.1 w.2 t := by
    rw [hm]; exact he _ _ _ _ (by simp)
  have ce (v w : Sample M Z Zp n) (hm : v.1 = w.1) (t : Fin n) :
      C v t = C w t ↔ (v.2 t).1 = (w.2 t).1 := by
    change φ (e v.1 v.2 t).1 (v.2 t).1 = φ (e w.1 w.2 t).1 (w.2 t).1 ↔ _
    rw [hx v w hm t,Equiv.apply_eq_iff_eq]
  have hC : Hc P C Prod.fst = n * shannonEntropy μ.fst := by
    rw [← Known.Operational.map_fst_eq_fst, ← iid_given μ Q Prod.fst n]
    apply swapCond P (fun _ _ ↦ Iff.rfl)
    intro v w hm
    exact funext_iff.trans ((forall_congr' (ce v w hm)).trans funext_iff.symm)
  constructor
  · simpa only [Prod.fst_zero,zero_add] using hC
  intro i
  let V := privateWord φ ψ e i
  have hv : Hc P (fun w ↦ (V w,C w)) Prod.fst =
      n * shannonEntropy (μ.map fun z ↦ (z.1,z.2 i)) := by
    rw [← iid_given μ Q (fun z ↦ (z.1,z.2 i)) n]
    apply swapCond P (fun _ _ ↦ Iff.rfl)
    intro v w hm
    have pv (t : Fin n) : V v t = V w t ↔ (v.2 t).2 i = (w.2 t).2 i := by
      change ψ i ((e v.1 v.2 t).2 i) ((v.2 t).2 i) =
        ψ i ((e w.1 w.2 t).2 i) ((w.2 t).2 i) ↔ _
      rw [hx v w hm t,Equiv.apply_eq_iff_eq]
    rw [Prod.mk.injEq,funext_iff,funext_iff (f := C v),funext_iff,
      forall_congr' pv,forall_congr' (ce v w hm)]
    simp only [Prod.mk.injEq,forall_and,and_comm]
  rw [Hc_chain,hC] at hv
  have hb := baseline_eq μ i
  unfold baseline at hb
  change (n:ℝ) * ((base μ proj).2 i - 0) ≤ Hc P V (fun w ↦ (w.1 i,C w))
  refine le_trans ?_ (drop P (g := fun w ↦ (C w,w.1)) ?_)
  · nlinarith
  · intro v w h
    exact Prod.ext (congrFun (Prod.mk.inj h).2 i) (Prod.mk.inj h).1

end
end InfoTheory.PaperProofs.Dmbc
