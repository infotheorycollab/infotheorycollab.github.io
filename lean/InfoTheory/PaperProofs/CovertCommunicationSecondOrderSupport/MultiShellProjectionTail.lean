import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellLongitudinal
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ReferenceMoments

/-! Theorem 1, Steps 2–3. Projection bounds on the original uniform pair
distribution, without discarding any messages or keys. -/

open InfoTheory Finset Real Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe u
variable {Y : Type u} [Fintype Y] {I : Type*} [Fintype I] [DecidableEq I]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K M n : ℕ} [NeZero K] [NeZero M]

theorem multiRetained_exception (enc : Fin K → Fin M → Fin n → Option I) :
    let P : ProbDist (Fin K × Fin M) := ProbDist.uniform
    (∑ p, if p.2 ∈ multiRetained (enc p.1) then 0 else P.pmf p) ≤ 1 / ((n:ℝ)+1)^2 := by
  intro P
  have hk : 0 < (K:ℝ) := by exact_mod_cast NeZero.pos K
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have he (p) : P.pmf p = 1 / ((K:ℝ)*M) := by simp [P,ProbDist.uniform]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Fin K, (M:ℝ) / ((n:ℝ)+1)^2 * (1 / ((K:ℝ)*M)) := by
      refine sum_le_sum fun k _ => ?_
      let J := multiRetained (enc k)
      have hpart : ((univ.filter fun j => j ∉ J).card:ℝ) + J.card = M := by
        have h : (univ.filter fun j => j ∉ J).card + J.card = M := by
          simpa [filter_mem_eq_inter,add_comm] using card_filter_add_card_filter_not
            (s := (univ : Finset (Fin M))) (fun j => j ∈ J)
        exact_mod_cast h
      have hcount : ((univ.filter fun j => j ∉ J).card:ℝ) ≤ (M:ℝ) / ((n:ℝ)+1)^2 := by
        have h := multiRetained_count (enc k)
        unfold J at hpart ⊢
        linarith only [hpart,h]
      have he' (j : Fin M) : (if j ∈ multiRetained (enc k) then 0 else P.pmf (k,j)) =
          if j ∉ J then 1 / ((K:ℝ)*M) else 0 := by simp [J,he]
      simp only [he',← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp

/-- Any nonnegative statistic with a lower bound on retained pairs. -/
theorem multiRetained_abs (enc : Fin K → Fin M → Fin n → Option I)
    (f : Fin K × Fin M → ℝ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hf : ∀ p, 0 ≤ f p) (hl : ∀ k j, j ∈ multiRetained (enc k) → s-r ≤ f (k,j)) :
    let P : ProbDist (Fin K × Fin M) := ProbDist.uniform
    (∑ p, if f p < s-r then P.pmf p else 0) ≤ 1 / ((n:ℝ)+1)^2 ∧
    finiteMean P (fun p => |f p - s|) ≤
      finiteMean P f - s + 2*r + 2*s / ((n:ℝ)+1)^2 := by
  intro P
  have hbad := multiRetained_exception enc
  constructor
  · refine le_trans (sum_le_sum fun p _ => ?_) hbad
    by_cases h : p.2 ∈ multiRetained (enc p.1)
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr (hl p.1 p.2 h))]
    · rw [ite_eq_right h]
      split
      · exact le_rfl
      · exact P.nonneg _
  · let bad := fun p : Fin K × Fin M => if p.2 ∈ multiRetained (enc p.1) then 0 else P.pmf p
    have hsum : (∑ p, bad p) ≤ 1 / ((n:ℝ)+1)^2 := hbad
    have he (p) : P.pmf p * |f p - s| ≤
        P.pmf p * f p - P.pmf p * s + P.pmf p * (2*r) + 2*s * bad p := by
      by_cases h : p.2 ∈ multiRetained (enc p.1)
      · have hp : |f p - s| ≤ f p - s + 2*r :=
          abs_le.mpr ⟨by linarith [hl p.1 p.2 h],by linarith⟩
        simp only [bad,ite_eq_left h,mul_zero,add_zero]
        simpa only [mul_add,mul_sub] using mul_le_mul_of_nonneg_left hp (P.nonneg p)
      · have hp : |f p - s| ≤ f p - s + 2*r + 2*s :=
          abs_le.mpr ⟨by linarith [hf p],by linarith⟩
        simp only [bad,ite_eq_right h]
        rw [mul_comm (2*s)]
        simpa only [mul_add,mul_sub] using mul_le_mul_of_nonneg_left hp (P.nonneg p)
    unfold finiteMean
    refine (sum_le_sum fun p _ => he p).trans ?_
    rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,
      P.sum_one,one_mul,one_mul,← mul_sum]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*s)).trans_eq
      (by ring))

/-- Under the message-count floor, projection shortfalls have only the
small-type probability. A matching upper bound on the mean therefore
controls the full L¹ error, with no restriction on heavy words. -/
theorem multiProjection_tail (P : Option I → ProbDist Y)
    (hQ : ∀ y, 0 < (P none).pmf y) {ε : ℝ} (he : 0 < ε) (he' : ε < 1)
    {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{u} C)
    (u : I → E) (g : E) {c L : ℝ} (hpos : 0 < c) (hL : 0 ≤ L) (D : ℝ)
    (hsup : ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      c * objective (fun i => trueRowMean (P none) (P (some i))) b ≤ ⟪g,mix u b⟫_ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ (M K : ℕ) [NeZero M] [NeZero K] (enc : Fin K → Fin M → Fin n → Option I)
      (dec : Fin K → (Fin n → Y) → Fin M),
      (∀ k j, (∑ y, if dec k y ≠ j then (trueWordLaw (P ∘ enc k j)).pmf y else 0) ≤ ε) →
      L * √(n:ℝ) + D * (n:ℝ)^(1/4:ℝ) ≤ log M →
      let W : ProbDist (Fin K × Fin M) := ProbDist.uniform
      let a := fun p : Fin K × Fin M => ⟪g,multiWardenShift u (enc p.1 p.2)⟫_ℝ
      let r := A / (n:ℝ)^(1/4:ℝ)
      (∑ p, if a p < c*L-r then W.pmf p else 0) ≤ 1 / ((n:ℝ)+1)^2 ∧
      finiteMean W (fun p => |a p - c*L|) ≤
        finiteMean W a - c*L + 2*r + 2*(c*L) / ((n:ℝ)+1)^2 := by
  obtain ⟨A,hA,ha⟩ := multiRetained_longitudinal P hQ he he' hc hBE u g hpos hL D hsup
  refine ⟨c*A,mul_nonneg hpos.le hA,?_⟩
  filter_upwards [ha] with n hn
  intro M K _ _ enc dec herr hM W a r
  refine multiRetained_abs enc a (s := c*L) (r := r) (mul_nonneg hpos.le hL)
    (by unfold r; positivity) (fun p => ?_) (fun k j hj => (hn M K enc dec herr hM k j hj).2)
  let m := fun i => ((multiActiveType (enc p.1 p.2) i).val:ℝ)
  have hm (i) : 0 ≤ m i := Nat.cast_nonneg _
  have hd (i : I) : 0 ≤ trueRowMean (P none) (P (some i)) := by
    rw [trueRowMean_kl]
    exact mul_nonneg (Real.log_nonneg (by norm_num))
      (InfoTheory.Bridge.klDivergence_nonneg _ _ fun y hy => ((hQ y).ne' hy).elim)
  have hμ : 0 ≤ ∑ i, m i * trueRowMean (P none) (P (some i)) :=
    sum_nonneg fun i _ => mul_nonneg (hm i) (hd i)
  change 0 ≤ ⟪g,(√(n:ℝ))⁻¹ • mix u m⟫_ℝ
  rw [real_inner_smul_right]
  exact mul_nonneg (by positivity) ((mul_nonneg hpos.le hμ).trans (hsup m hm))

end

open Lean in
run_cmd do
  for decl in [``multiRetained_exception, ``multiRetained_abs, ``multiProjection_tail] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
