import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.Region
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Ring

open Finset
namespace InfoTheory.PaperProofs.Dmbc
noncomputable section

variable {I : Type*} [Fintype I] {B : I → ℝ} {c : ℝ} {A : Set (ℝ × (I → ℝ))}

theorem isClosed_poly : IsClosed (poly B c) := by
  unfold poly
  simp only [Set.setOf_and, Set.setOf_forall]
  exact IsClosed.inter (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
    (isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) continuous_const)

theorem compact_region (ha : IsCompact A) : IsCompact (region B c A) := by
  classical
  have ub (i : I) : ∃ t, ∀ v ∈ A, c - v.1 + (B i + v.2 i) ≤ t := by
    obtain ⟨t,ht⟩ := (ha.image (show Continuous (fun v : ℝ × (I → ℝ) ↦
      c - v.1 + (B i + v.2 i)) by fun_prop)).bddAbove
    exact ⟨t, fun v hv ↦ ht ⟨v,hv,rfl⟩⟩
  choose t ht using ub
  let E := {p : (ℝ × (I → ℝ)) × (I → ℝ) | p.1.1 ≤ c ∧
    ∀ S : Finset I, S.Nonempty → ∑ i ∈ S, p.2 i ≤ c - p.1.1 + ∑ i ∈ S, (B i + p.1.2 i)}
  have closed : IsClosed E := by
    unfold E
    simp only [Set.setOf_and, Set.setOf_forall]
    exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop))
  have eq : region B c A = Prod.snd '' ((A ×ˢ Set.Icc (0 : I → ℝ) t) ∩ E) := by
    ext R
    constructor
    · rintro ⟨a,ha',hca,hR,hS⟩
      refine ⟨(a,R), ⟨⟨ha',hR,?_⟩,hca,hS⟩,rfl⟩
      intro i
      exact le_trans (by simpa using hS {i} (singleton_nonempty _)) (ht i a ha')
    · rintro ⟨⟨a,R⟩,⟨⟨ha',hR,_⟩,hca,hS⟩,rfl⟩
      exact ⟨a,ha',hca,hR,hS⟩
  rw [eq]
  exact ((ha.prod isCompact_Icc).inter_right closed).image continuous_snd

theorem convex_region (ha : Convex ℝ A) : Convex ℝ (region B c A) := by
  rintro R ⟨a,h₁,u,r,s⟩ Q ⟨b,h₂,v,q,t⟩ x y hx hy he
  refine ⟨x • a + y • b,ha h₁ h₂ hx hy he,?_,?_,?_⟩
  · change x * a.1 + y * b.1 ≤ c
    nlinarith [mul_le_mul_of_nonneg_left u hx,mul_le_mul_of_nonneg_left v hy,
      congrArg (fun z ↦ z * c) he]
  · exact fun i ↦ add_nonneg (mul_nonneg hx (r i)) (mul_nonneg hy (q i))
  · intro S hS
    have h := add_le_add (mul_le_mul_of_nonneg_left (s S hS) hx)
      (mul_le_mul_of_nonneg_left (t S hS) hy)
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,Prod.fst_add,Prod.snd_add,
      Prod.smul_fst,Prod.smul_snd,sum_add_distrib,←mul_sum] at h ⊢
    linear_combination h + (c + ∑ i ∈ S, B i) * he

theorem poly_peak [Nonempty I] (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c) :
    IsGreatest ((fun R ↦ ∑ i, R i) '' poly B c) ((∑ i, B i) + c) := by
  classical
  obtain ⟨j⟩ := ‹Nonempty I›
  let s : I → ℝ := fun i ↦ if i = j then c else 0
  have hs : (∑ i, s i) = c := by simp [s]
  have h : ∀ i, 0 ≤ s i := fun i ↦ by unfold s; split <;> simp [hc]
  constructor
  · refine ⟨B + s, (split hc (fun i ↦ add_nonneg (hB i) (h i))).mpr
      ⟨s,h,hs.le,fun _ ↦ le_rfl⟩, ?_⟩
    simp only [Pi.add_apply,sum_add_distrib,hs]
  · rintro _ ⟨R,hR,rfl⟩
    simpa [add_comm] using hR.2 univ univ_nonempty

theorem sumCap_region [Nonempty I] (hB : ∀ i, 0 ≤ B i) (hc : 0 ≤ c)
    (ha : IsCompact A) (h0 : 0 ∈ A) (hg : ∀ a ∈ A, ∀ i, 0 ≤ a.2 i) :
    ∃ a ∈ A, a.1 ≤ c ∧ IsGreatest ((fun v : ℝ × (I → ℝ) ↦ (∑ i, v.2 i) - v.1) ''
      {v ∈ A | v.1 ≤ c}) ((∑ i, a.2 i) - a.1) ∧
      sumCap (region B c A) = (∑ i, B i) + c + ((∑ i, a.2 i) - a.1) := by
  let g := fun v : ℝ × (I → ℝ) ↦ (∑ i, v.2 i) - v.1
  have h := ha.inter_right (isClosed_le continuous_fst (continuous_const (y := c)))
  obtain ⟨a,⟨hA,hr⟩,hm⟩ := h.exists_isMaxOn ⟨0,h0,hc⟩ (show Continuous g by unfold g; fun_prop).continuousOn
  refine ⟨a,hA,hr,⟨⟨a,⟨hA,hr⟩,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact hm hb
  · apply IsGreatest.csSup_eq
    constructor
    · obtain ⟨R,hR,eq⟩ := (poly_peak (B := B + a.2) (fun i ↦
        add_nonneg (hB i) (hg a hA i)) (sub_nonneg.mpr hr)).1
      refine ⟨R,⟨a,hA,hr,hR⟩,?_⟩
      rw [eq]
      simp only [Pi.add_apply,sum_add_distrib]
      ring
    · rintro _ ⟨R,⟨b,hb,hbc,hR⟩,rfl⟩
      have u := hR.2 univ univ_nonempty
      simp only [Pi.add_apply,sum_add_distrib] at u
      have w : g b ≤ g a := hm ⟨hb,hbc⟩
      unfold g at w
      linarith

end
end InfoTheory.PaperProofs.Dmbc
