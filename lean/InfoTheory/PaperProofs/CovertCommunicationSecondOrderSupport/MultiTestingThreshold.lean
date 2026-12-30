import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingMargin

/-! A common deterministic acceptance set with an order n^(-1/4)
gap for every word exceeding the target longitudinal shift. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

universe v
open scoped InnerProductSpace
variable {I : Type*} {Z : Type v} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  (Q : Option I → ProbDist Z) (H : Submodule ℝ (EuclideanSpace ℝ Z))
  (hG : ∀ z, multiWardenEval (Q none) z ∈ H)
  (u : I → H) (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
  (hI : ∀ t : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2)
  (d : I → ℝ) (hgeom : ProjectionGeometry u d)
  (g : H) (hg : ‖g‖ = 1)

include hG hu hI hgeom hg in
theorem multiTesting_threshold {C : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{v} C)
    (s t : ℝ) {A e : ℝ} (ha : 0 ≤ A) (he : 0 < e) :
    ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ T : Set (Fin n → Z),
      stdNormalCDF t ≤ multiChance (iidDist (Q none) n) T ∧
      ∀ x : Fin n → Option I,
        let q := (n:ℝ)^(1/4:ℝ)
        let m := ⟪g,multiWardenShift u x⟫_ℝ
        let F := multiChance (trueWordLaw (Q ∘ x)) T
        (s-A/q ≤ m → F ≤ stdNormalCDF (t-s) + (A+e+ε)/q) ∧
        (s+e/q ≤ m → F ≤ stdNormalCDF (t-s) - ε/q) := by
  obtain ⟨ε,hε,hmargin⟩ := multiTesting_margin s t ha he
  obtain ⟨r,hr,hproj⟩ := multiTesting_projection Q H hG u hu hI d hgeom g hg hc hBE hε
  obtain ⟨B,hB,hcap⟩ := multiTesting_cap Q H hG u hu
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_gt_atTop 0,hproj,ht.eventually hmargin,
    ht.eventually (eventually_ge_atTop (B/(ε*r^2)))] with n hn hn' hmargin' hlarge
  let q := (n:ℝ)^(1/4:ℝ)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < q := by unfold q; positivity
  have hcut : B/(r*q)^2 ≤ ε/q := by
    rw [div_le_div_iff₀ (by positivity) hq]
    have h' : B ≤ q*(ε*r^2) := (div_le_iff₀ (by positivity : 0 < ε*r^2)).mp hlarge
    exact (mul_le_mul_of_nonneg_right h' hq.le).trans_eq (by ring)
  obtain ⟨l,a,b,c,h₁,h₂,h₃,hwidth⟩ := hmargin'
  let E := {z : Fin n → Z | ⟪g,multiTestingScore Q H hG z⟫_ℝ ≤ l}
  let L := {z : Fin n → Z | ‖multiTestingScore Q H hG z‖ ≤ r*q}
  obtain ⟨hnul,hfar⟩ := hcap n hn (r*q) (by positivity) E
  refine ⟨E ∩ L,?_,?_⟩
  · let x : Fin n → Option I := fun _ => none
    have hx : multiWardenShift u x = 0 := by simp [multiWardenShift,x,mix]
    obtain ⟨σ,hσ,ht⟩ := hn' x (by rw [hx,norm_zero]; positivity)
    have hu' := (abs_le.mp (ht a)).1
    rw [hx,inner_zero_right,zero_add] at hu'
    have hsub : {z : Fin n → Z | ⟪g,multiTestingScore Q H hG z⟫_ℝ ≤ σ*a} ⊆ E :=
      fun _ hz => le_trans hz (hwidth σ hσ).1
    have hh := multiChance_mono (iidDist (Q none) n) hsub
    change -(ε/q) ≤ multiChance (iidDist (Q none) n) _ - stdNormalCDF a at hu'
    refine le_trans ?_ hnul
    linarith only [hu',h₁,hcut,hh]
  intro x _ m F
  by_cases hf : 2*(r*q) ≤ ‖multiWardenShift u x‖
  · have hlow : F ≤ ε/q := (hfar x hf).trans hcut
    have hhi : F ≤ stdNormalCDF (t-s) - ε/q := by
      linarith only [hlow,h₃,(multiTesting_range c).1]
    refine ⟨fun _ => hhi.trans ?_,fun _ => hhi⟩
    exact (sub_le_self _ (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨σ,hσ,ht⟩ := hn' x (le_of_not_ge hf)
  have hh (a : ℝ) (h : l ≤ m + σ*a) : F ≤ stdNormalCDF a + ε/q := by
    have hsub : E ∩ L ⊆
        {z : Fin n → Z | ⟪g,multiTestingScore Q H hG z⟫_ℝ ≤ m + σ*a} :=
      fun _ hz => le_trans hz.1 h
    refine (multiChance_mono (trueWordLaw (Q ∘ x)) hsub).trans ?_
    exact sub_le_iff_le_add'.mp (abs_le.mp (ht a)).2
  constructor
  · intro hx
    have h := hh b ((hwidth σ hσ).2.1.trans (add_le_add_left hx _))
    rw [add_div (A+e) ε]
    linarith only [h,h₂]
  intro hx
  have h := hh c ((hwidth σ hσ).2.2.trans (add_le_add_left hx _))
  linarith only [h,h₃]

end
open Lean in
run_cmd do
  for decl in [``multiTesting_threshold] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

