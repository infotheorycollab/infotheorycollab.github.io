import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Fibers
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardInfo
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardTopology

/-! Single-letterization by averaging the conditional-entropy coordinates.
The auxiliary at time t consists of past noise, messages, and the full common word. -/
namespace InfoTheory.PaperProofs.Dmbc
open Solutions.WiretapWithFeedbackCapacitySupport Finset Bridge
open scoped Classical
noncomputable section

abbrev Path (M Z : Type) (n : ℕ) := M × (Fin n → Z)

variable {M Z X I : Type} [Fintype M] [Fintype Z] [Fintype X] [Fintype I]
    {Y : I → Type} [∀ i, Fintype (Y i)] {n : ℕ}
    (Q : ProbDist M) (μ : ProbDist (Z × X)) (f : ∀ i, X → Y i)

abbrev law (n : ℕ) := Q.prod (iid μ n)

def state {W : Type} (C : Path M (Z × X) n → W) (t : Fin n) (w : Path M (Z × X) n) :=
  (history t w.2,w.1,C w)

def rateAt {W : Type} [Fintype W] (C : Path M (Z × X) n → W) (t : Fin n) :
    ℝ × (I → ℝ) :=
  let P := law Q μ n
  ((base μ f).1 - Hc P (fun w ↦ w.2 t) (state C t),
    fun i ↦ (base μ f).2 i - Hc P (fun w ↦ f i (w.2 t).2) (state C t))

variable {W : Type} [Fintype W] (C : Path M (Z × X) n → W)

theorem coord_path (t : Fin n) : (law Q μ n).map (fun w ↦ w.2 t) = μ := by
  change (law Q μ n).map ((fun z ↦ z t) ∘ Prod.snd) = _
  rw [← map_comp_eq,Known.Operational.map_snd_eq_snd,law,prod_snd',iid_coord]

theorem rateAt_mem (t : Fin n)
    (hz : ∀ v w, state C t v = state C t w → (v.2 t).1 = (w.2 t).1) :
    rateAt Q μ f C t ∈ tuples μ f := by
  let P := law Q μ n
  let z := fun w : Path M (Z × X) n ↦ (w.2 t).1
  let x := fun w : Path M (Z × X) n ↦ (w.2 t).2
  have hm : P.map (fun w ↦ (z w,x w)) = μ := coord_path Q μ t
  have b := base_eq P z x f
  rw [hm] at b
  have eq (v w) : state C t v = state C t w ↔
      (state C t v,z v) = (state C t w,z w) :=
    ⟨fun h ↦ Prod.ext h (hz v w h), fun h ↦ congrArg Prod.fst h⟩
  have he : rateAt Q μ f C t =
      (Hc P x z - Hc P x (fun w ↦ (state C t w,z w)), fun i ↦
        Hc P (fun w ↦ f i (x w)) z - Hc P (fun w ↦ f i (x w))
          (fun w ↦ (state C t w,z w))) := by
    unfold rateAt
    rw [b]
    refine Prod.ext (congrArg (_ - ·) (swapCond P eq ?_)) (funext fun i ↦ ?_)
    · intro v w h
      exact ⟨fun e ↦ congrArg Prod.snd e, fun e ↦ Prod.ext (hz v w h) e⟩
    · exact congrArg (_ - ·) (swapCond P eq fun _ _ _ ↦ Iff.rfl)
  rw [he]
  exact hc_mem_tuples P z x μ hm (state C t) f

theorem blockPrice :
    (∑ t, (rateAt Q μ f C t).1) = Hc (law Q μ n) C Prod.fst - n * shannonEntropy μ.fst := by
  let P := law Q μ n
  have hb : (base μ f).1 = shannonEntropy μ - shannonEntropy μ.fst := by
    have b := base_eq μ Prod.fst Prod.snd f
    change base (μ.map id) f = _ at b
    rw [map_id'] at b
    rw [b]
    change Hc μ Prod.snd Prod.fst = _
    rw [Hc_eq,H_swap]
    simp [H,Known.Operational.map_fst_eq_fst]
  have hjoint : Hc P (fun w ↦ (w.2,C w)) Prod.fst =
      Hc P Prod.snd Prod.fst := by
    apply swapCond P (fun _ _ ↦ Iff.rfl)
    intro v w h
    exact ⟨fun e ↦ congrArg Prod.fst e, fun e ↦ Prod.ext e (congrArg C (Prod.ext h e))⟩
  have hword : Hc P Prod.snd Prod.fst = n * shannonEntropy μ := by
    have h := iid_given μ Q id n
    rw [map_id'] at h
    exact h
  rw [hword,Hc_chain,Hc_pi_chain] at hjoint
  have he : (∑ t, Hc P (fun w ↦ w.2 t) (state C t)) + Hc P C Prod.fst =
      n * shannonEntropy μ := by
    rw [←hjoint]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    apply swapCond P _ (fun _ _ _ ↦ Iff.rfl)
    intro v w
    simp only [state,Prod.mk.injEq,and_comm]
  change (∑ t, ((base μ f).1 - Hc P (fun w ↦ w.2 t) (state C t))) = Hc P C Prod.fst - _
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hb]
  linarith

theorem average_mem (hn : 0 < n)
    (hz : ∀ t v w, state C t v = state C t w → (v.2 t).1 = (w.2 t).1) :
    ∃ a ∈ tuples μ f, (n:ℝ) • a = ∑ t, rateAt Q μ f C t := by
  have h : (n:ℝ) ≠ 0 := by positivity
  refine ⟨_,(convex_tuples μ f).sum_mem (t := univ) (w := fun _ ↦ (n:ℝ)⁻¹)
    (fun _ _ ↦ by positivity) (by simp [h]) (fun t _ ↦ rateAt_mem Q μ f C t (hz t)),?_⟩
  rw [←smul_sum,smul_smul,mul_inv_cancel₀ h,one_smul]

end
end InfoTheory.PaperProofs.Dmbc
