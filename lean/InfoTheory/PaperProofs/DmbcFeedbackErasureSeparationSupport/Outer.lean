import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.FiniteBlock
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Geometry

namespace InfoTheory.PaperProofs.Dmbc
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {Xp Yp Zp : I → Type}
  (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
  [Fintype I] [Fintype Y] [Fintype Z] [∀ i, Fintype (Yp i)]
  [∀ i, Fintype (Zp i)] (μ : ProbDist (Bundle Z Zp))
  [Nonempty X] [Nonempty Y] [∀ i, Nonempty (Xp i)] [∀ i, Nonempty (Yp i)]

def feasible (fb : Bool) := {a ∈ auxSet μ | fb = true ∨ a = 0}

lemma feasible_false : feasible μ false = {0} := by
  ext a
  simp [feasible]
  exact fun h ↦ h.symm ▸ tuples_zero μ proj

lemma feasible_true : feasible μ true = auxSet μ := by
  ext; simp [feasible]

lemma backoff {fb : Bool} {R : I → ℝ} (h : achievable φ ψ μ fb R)
    {δ : ℝ} (hp : 0 < δ) (hl : δ < 1) :
    (fun i ↦ max 0 ((1-δ)*R i - δ)) ∈ region (baseline μ) (common μ) (feasible μ fb) := by
  obtain ⟨N,hN⟩ := h.2 δ hp
  obtain ⟨n,hn⟩ := exists_nat_gt (max (N:ℝ) (2/δ))
  obtain ⟨hn1,hn2⟩ := max_lt_iff.mp hn
  have hn0 : 0 < n := by exact_mod_cast lt_of_le_of_lt (Nat.cast_nonneg N) hn1
  have hn' : (0:ℝ) < n := by positivity
  have hnδ := (div_lt_iff₀ hp).mp hn2
  obtain ⟨e,d,he,herr⟩ := hN n (by exact_mod_cast hn1.le)
  let M := fun i ↦ Fin (count n (R i))
  have inst : ∀ i, Nonempty (M i) := fun i ↦
    ⟨⟨0,lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)⟩⟩
  have ha : ∃ a ∈ feasible μ fb, Charges φ ψ μ e a := by
    cases fb
    · exact ⟨0,⟨tuples_zero μ proj,Or.inr rfl⟩,charges_nf φ ψ μ e he⟩
    · obtain ⟨a,ha,hh⟩ := charges_fb φ ψ μ e hn0 he
      exact ⟨a,⟨ha,Or.inl rfl⟩,hh⟩
  obtain ⟨a,ha,hh⟩ := ha
  obtain ⟨hc,s,hs,hsum,hr⟩ := finite_block φ ψ μ e d hn0 hh herr
  refine ⟨a,ha,hc,(Dmbc.split (sub_nonneg.mpr hc) (fun _ ↦ le_max_left _ _)).mpr
    ⟨fun i ↦ s i / n, fun i ↦ div_nonneg (hs i) hn'.le,?_,fun i ↦ ?_⟩⟩
  · rw [← sum_div,div_le_iff₀ hn',mul_comm]
    exact hsum
  rw [Pi.add_apply]
  refine max_le (add_nonneg (add_nonneg (baseline_nonneg μ i)
    ((aux_bounds μ ha.1).2 i).1) (div_nonneg (hs i) hn'.le)) ?_
  have hi := hr i
  rw [Fintype.card_fin] at hi
  rw [← sub_le_iff_le_add',le_div_iff₀ hn']
  linarith [mul_le_mul_of_nonneg_left (count_log n (R i)) (sub_nonneg.mpr hl.le)]

theorem outer_bound (fb : Bool) :
    capacity φ ψ μ fb ⊆ region (baseline μ) (common μ) (feasible μ fb) := by
  have hc : IsCompact (feasible μ fb) := by
    cases fb
    · rw [feasible_false]; exact isCompact_singleton
    · rw [feasible_true]; exact isCompact_tuples μ proj
  have hcl := (compact_region (B := baseline μ) (c := common μ) hc).isClosed
  refine closure_minimal (fun R hR ↦ ?_) hcl
  change achievable φ ψ μ fb R at hR
  let F := fun δ : ℝ ↦ fun i ↦ max 0 ((1-δ)*R i - δ)
  have ht : Continuous F := by unfold F; fun_prop
  have h0 : F 0 = R := by funext i; simp [F,max_eq_right (hR.1 i)]
  rw [← h0]
  apply hcl.mem_of_tendsto (ht.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with δ hδ
  exact backoff φ ψ μ hR hδ.1 hδ.2

end
end InfoTheory.PaperProofs.Dmbc
