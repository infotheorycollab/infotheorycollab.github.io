import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Outer
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectStatement

namespace InfoTheory.PaperProofs.Dmbc
open Finset Filter Topology
open scoped Classical
noncomputable section
variable {I X Y Z : Type} {Xp Yp Zp : I → Type}
  (φ : X → Z ≃ Y) (ψ : ∀ i, Xp i → Zp i ≃ Yp i)
  [Fintype I] [Fintype Y] [Fintype Z] [∀ i, Fintype (Yp i)]
  [∀ i, Fintype (Zp i)] (μ : ProbDist (Bundle Z Zp))
  [Nonempty X] [Nonempty Y] [∀ i, Nonempty (Xp i)] [∀ i, Nonempty (Yp i)]

lemma scale_aux {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1) {a : ℝ × (I → ℝ)}
    (ha : a ∈ auxSet μ) : x • a ∈ auxSet μ := by
  simpa using convex_tuples μ proj ha (tuples_zero μ proj) hx
    (sub_nonneg.mpr hl) (by ring : x + (1-x) = 1)

lemma inner_bound (hc : DirectCoding φ ψ μ) (fb : Bool) :
    region (baseline μ) (common μ) (feasible μ fb) ⊆ capacity φ ψ μ fb := by
  rintro R ⟨a,ha,hr,hR⟩
  obtain ⟨s,hs,hsum,hp⟩ := (Dmbc.split (sub_nonneg.mpr hr) hR.1).mp hR
  obtain ⟨ha0,hb⟩ := aux_bounds μ ha.1
  let b := baseline μ + a.2
  have hb0 (i) : 0 ≤ b i := add_nonneg (baseline_nonneg μ i) (hb i).1
  let F := fun x : ℝ ↦ fun i ↦ x^3 * R i
  have ht : Continuous F := by unfold F; fun_prop
  have h1 : F 1 = R := by funext i; simp [F]
  rw [← h1]
  apply isClosed_closure.mem_of_tendsto
    (ht.continuousWithinAt (s := Set.Iio 1) (x := 1)).tendsto
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with x hx
  obtain ⟨hx,hl⟩ := hx
  have h2 : x^2 < x := by nlinarith
  have h3 : x^3 < x^2 := by nlinarith [mul_lt_mul_of_pos_left h2 hx]
  apply subset_closure
  refine hc fb (x • a) (F x) (fun i ↦ x*s i) (fun i ↦ x^2*b i)
    (fun i ↦ mul_nonneg (by positivity) (hR.1 i))
    (fun i ↦ mul_nonneg hx.le (hs i))
    (fun i ↦ mul_nonneg (sq_nonneg _) (hb0 i)) ?_ ?_ ?_
  · intro i
    rcases (hR.1 i).eq_or_lt with he|he
    · left; simp [F,← he]
    right
    have hi : R i ≤ b i + s i := hp i
    unfold F
    linarith [mul_lt_mul_of_pos_right h3 he,
      mul_le_mul_of_nonneg_left hi (sq_nonneg x),mul_le_mul_of_nonneg_right h2.le (hs i)]
  · intro i
    rcases (hb0 i).eq_or_lt with he|he
    · left; rw [← he,mul_zero]
    right
    change x^2 * b i < baseline μ i + x * a.2 i
    refine (mul_lt_mul_of_pos_right h2 he).trans_le ?_
    change x * (baseline μ i + a.2 i) ≤ _
    nlinarith [baseline_nonneg μ i]
  · rcases (common_nonneg μ).eq_or_lt with he|he
    · have hz : a = 0 := Prod.ext (by change a.1 = 0; linarith)
        (funext fun i ↦ show a.2 i = 0 by linarith [(hb i).1,(hb i).2])
      right
      refine ⟨by rw [hz,smul_zero],Or.inr (funext fun i ↦ ?_)⟩
      have hi : s i ≤ ∑ j, s j := single_le_sum (fun j _ ↦ hs j) (mem_univ i)
      have hi' : s i = 0 := by linarith [hs i]
      simp [hi']
    have hcost : x*a.1 + ∑ i, x*s i < common μ := by
      rw [← mul_sum,← mul_add]
      exact (mul_le_mul_of_nonneg_left (by linarith : a.1 + ∑ i, s i ≤ common μ) hx.le).trans_lt
        (by nlinarith)
    rcases ha.2 with hf|hz
    · exact Or.inl ⟨hf,scale_aux μ hx.le hl.le ha.1,hcost⟩
    · exact Or.inr ⟨by rw [hz,smul_zero],Or.inl (by simpa [hz] using hcost)⟩


theorem capacity_eq (hc : DirectCoding φ ψ μ) (fb : Bool) :
    capacity φ ψ μ fb = region (baseline μ) (common μ) (feasible μ fb) :=
  Set.Subset.antisymm (outer_bound φ ψ μ fb) (inner_bound φ ψ μ hc fb)

theorem feedback_eq (hc : DirectCoding φ ψ μ) :
    capacity φ ψ μ true = region (baseline μ) (common μ) (auxSet μ) := by
  rw [capacity_eq φ ψ μ hc,feasible_true]

theorem nofeedback_eq (hc : DirectCoding φ ψ μ) :
    capacity φ ψ μ false = poly (baseline μ) (common μ) := by
  rw [capacity_eq φ ψ μ hc,feasible_false]
  ext R
  simp [region,common_nonneg μ]

end
end InfoTheory.PaperProofs.Dmbc
