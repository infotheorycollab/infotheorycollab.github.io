import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenTilt
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenShift
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PrunedWardenTV

/-! Theorem 1, Step 3, Case A. The projected mean budget via an exponential
tilt in the physical direction g instead of the average marginal. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I A : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  [Fintype A] [Nonempty A] {n : ℕ}

/-- Uniform law on indices, so repeated codewords retain their multiplicity. -/
def multiWardenMixture (P : Option I → ProbDist Z) (X : A → Fin n → Option I) :=
  uniformWardenMixture (fun a => trueWordLaw (P ∘ X a)) univ univ_nonempty

theorem multiWardenMixture_mean (P : Option I → ProbDist Z) (X : A → Fin n → Option I)
    (f : (Fin n → Z) → ℝ) :
    finiteMean (multiWardenMixture P X) f =
      finiteMean ProbDist.uniform (fun a => finiteMean (trueWordLaw (P ∘ X a)) f) := by
  simp only [finiteMean,multiWardenMixture,uniformWardenMixture,ProbDist.uniform,
    card_univ,div_mul_eq_mul_div,one_mul,sum_mul,← sum_div]
  rw [sum_comm]

def multiWardenTiltScore (Q : ProbDist Z) (g : EuclideanSpace ℝ Z) (s : ℝ)
    (n : ℕ) (z : Z) := s * ⟪g,multiWardenEval Q z⟫_ℝ / √(n:ℝ)

theorem multiWardenTiltScore_mgf (Q : ProbDist Z) (g : EuclideanSpace ℝ Z)
    (hg : multiWardenCov Q (multiWardenEval Q) g g = 1) (s : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      n * log (multiWardenMGF Q (multiWardenTiltScore Q g s n)) ≤ s^2/2 + B/√(n:ℝ) := by
  let G := multiWardenEval Q
  let a := fun z => ⟪g,G z⟫_ℝ
  let b := ∑ z, |s * a z|
  have hzero : (∑ z, Q.pmf z • G z) = 0 := by
    unfold G
    rw [multiWardenEval_mean]
    apply PiLp.ext
    intro z
    change (Q.pmf z - Q.pmf z) / √(Q.pmf z) = 0
    simp
  have hμ : ∑ z, Q.pmf z * a z = 0 := by
    simp only [a,← real_inner_smul_right,← inner_sum,hzero,inner_zero_right]
  have hV : ∑ z, Q.pmf z * (a z)^2 = 1 := by
    change multiWardenCov Q G g g = 1 at hg
    simpa only [multiWardenCov,hzero,sub_zero,a,sq] using hg
  have hb : 0 ≤ b := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨b^3,by positivity,?_⟩
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop b)] with n hn hbn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := Real.sqrt_pos.mpr hp
  let f := multiWardenTiltScore Q g s n
  have hf (z) : |f z| ≤ b/√(n:ℝ) := by
    change |s * a z / √(n:ℝ)| ≤ _
    rw [abs_div,abs_of_pos hs]
    exact div_le_div_of_nonneg_right (single_le_sum (f := fun x => |s * a x|)
      (fun _ _ => abs_nonneg _) (mem_univ z)) hs.le
  have hm : finiteMean Q f = 0 := by
    change (∑ z, Q.pmf z * (s * a z / √(n:ℝ))) = 0
    simp only [← mul_div_assoc,mul_left_comm _ s,← sum_div,← mul_sum,hμ,mul_zero,zero_div]
  have hv : finiteMean Q (fun z => (f z)^2) = s^2/(n:ℝ) := by
    change (∑ z, Q.pmf z * (s * a z / √(n:ℝ))^2) = _
    simp only [div_pow,Real.sq_sqrt hp.le,mul_pow,← mul_div_assoc,
      mul_left_comm _ (s^2),← sum_div,← mul_sum,hV,mul_one]
  have h := multiWardenMGF_log Q f hm hf ((div_le_one hs).mpr hbn)
  rw [hv] at h
  refine (mul_le_mul_of_nonneg_left h hp.le).trans_eq ?_
  rw [mul_add,show (n:ℝ) * (s^2/n/2) = s^2/2 by field_simp]
  congr 1
  conv_lhs => lhs; rw [← Real.sq_sqrt hp.le]
  field_simp

theorem multiWardenTiltScore_mean (P : Option I → ProbDist Z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (P none) (P (some i)) = (u i : EuclideanSpace ℝ Z))
    (g : H) (s : ℝ) (hn : 0 < n) (X : A → Fin n → Option I) :
    let f := multiWardenTiltScore (P none) g s n
    finiteMean (multiWardenMixture P X) (fun z => ∑ i, f (z i)) =
      s * finiteMean ProbDist.uniform (fun a => ⟪g,multiWardenShift u (X a)⟫_ℝ) := by
  intro f
  let G := multiWardenEval (P none)
  have he (z : Fin n → Z) : (∑ i, f (z i)) = s * ⟪(g : EuclideanSpace ℝ Z),multiWardenScore G z⟫_ℝ := by
    unfold f multiWardenTiltScore multiWardenScore G
    rw [← sum_div,← mul_sum,real_inner_smul_right,inner_sum]
    ring
  simp_rw [he]
  rw [multiWardenMixture_mean]
  unfold finiteMean
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_left_comm s]
  congr 1
  simp only [mul_left_comm _ s,← mul_sum]
  congr 1
  simp only [← real_inner_smul_right,← inner_sum]
  unfold G
  rw [multiWardenShift_mean P H u hu hn] <;> rfl

/-- With KL budget s²/2, the physical longitudinal mean is at most
s + O(n⁻¹ᐟ²). The simultaneous residual bound forces KL convergence to
the explicitly tilted product whenever the mean also approaches s. -/
theorem multiWarden_kl_budget (P : Option I → ProbDist Z) (hQ : ∀ z, 0 < (P none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (P none) (P (some i)) = (u i : EuclideanSpace ℝ Z))
    (g : H) (hg : multiWardenCov (P none) (multiWardenEval (P none)) g g = 1)
    {s : ℝ} (hs : 0 < s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (A : Type*) [Fintype A] [Nonempty A] (X : A → Fin n → Option I),
        let Q := P none
        let R := multiWardenMixture P X
        let T := iidDist (multiWardenTilt Q (multiWardenTiltScore Q g s n)) n
        let a := finiteMean ProbDist.uniform (fun j => ⟪g,multiWardenShift u (X j)⟫_ℝ)
        klNats R (iidDist Q n) ≤ s^2/2 →
        a ≤ s + (B/s)/√(n:ℝ) ∧ 0 ≤ klNats R T ∧
        klNats R T ≤ s*(s-a) + B/√(n:ℝ) := by
  obtain ⟨B,hB,hmgf⟩ := multiWardenTiltScore_mgf (P none) g hg s
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),hmgf] with n hn hb
  intro A _ _ X Q R T a hkl
  have h := multiWardenTilt_split Q hQ (multiWardenTiltScore Q g s n) R
  have he := h.2
  change klNats R (iidDist Q n) = klNats R T +
    finiteMean (multiWardenMixture P X) (fun z => ∑ i, multiWardenTiltScore (P none) g s n (z i)) -
      n * log (multiWardenMGF (P none) (multiWardenTiltScore (P none) g s n)) at he
  have hμ : finiteMean (multiWardenMixture P X) (fun z =>
      ∑ i, multiWardenTiltScore (P none) g s n (z i)) = s * a :=
    multiWardenTiltScore_mean P H u hu g s hn X
  rw [hμ] at he
  have hnT : 0 ≤ klNats R T := h.1
  have ht : klNats R T ≤ s*(s-a) + B/√(n:ℝ) := by
    linarith only [hkl,he,hb]
  refine ⟨?_,hnT,ht⟩
  rw [show B/s/√(n:ℝ) = B/√(n:ℝ)/s by ring,← sub_le_iff_le_add',le_div_iff₀ hs]
  linarith only [hnT,ht]

end

open Lean in
run_cmd do
  for decl in [``multiWardenMixture_mean, ``multiWardenTiltScore_mgf,
      ``multiWardenTiltScore_mean, ``multiWarden_kl_budget] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
