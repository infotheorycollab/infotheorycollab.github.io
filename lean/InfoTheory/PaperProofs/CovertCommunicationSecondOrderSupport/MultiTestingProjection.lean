import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiTestingBerry

/-! Uniform quantitative approximation on a small multiple of the
quarter-power ball. Only affine separation is needed for weight control. -/
open InfoTheory InfoTheory.Bridge Real MeasureTheory Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

open Finset
universe v
open scoped InnerProductSpace
variable {I : Type*} {Z : Type v} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  (Q : Option I → ProbDist Z) (H : Submodule ℝ (EuclideanSpace ℝ Z))
  (hG : ∀ z, multiWardenEval (Q none) z ∈ H)
  (u : I → H) (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
  (hI : ∀ t : H, multiWardenCov (Q none) (multiWardenEval (Q none)) t t = ‖t‖^2)
  (d : I → ℝ) (hgeom : ProjectionGeometry u d)
  (g : H) (hg : ‖g‖ = 1)

include hu hI hgeom hg in
theorem multiTesting_projection {C ε : ℝ} (hc : 0 < C) (hBE : PetrovIndependentRows.{v} C)
    (he : 0 < ε) :
    ∃ r > 0, ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → Option I,
      let q := (n:ℝ)^(1/4:ℝ)
      ‖multiWardenShift u x‖ ≤ 2*(r*q) → ∃ σ : ℝ, |σ-1| ≤ ε/q ∧
        ∀ t : ℝ, |multiChance (trueWordLaw (Q ∘ x))
          {z | ⟪g,multiTestingScore Q H hG z⟫_ℝ ≤ ⟪g,multiWardenShift u x⟫_ℝ + σ*t} -
          stdNormalCDF t| ≤ ε/q := by
  obtain ⟨h,a,ha,_,hw⟩ := multiWardenShift_weight u d hgeom
  obtain ⟨D,hD,hcov⟩ := multiWarden_covariance Q
  let g' : EuclideanSpace ℝ Z := g
  let G := multiWardenEval (Q none)
  let f := fun i z => |⟪g',G z - ∑ b, (Q i).pmf b • G b⟫_ℝ|
  let B := ∑ i, ∑ z, f i z
  have hf (i z) : 0 ≤ f i z := abs_nonneg _
  have hB : 0 ≤ B := sum_nonneg fun i _ => sum_nonneg fun z _ => hf i z
  have hb (i z) : f i z ≤ B :=
    (single_le_sum (f := f i) (fun b _ => hf i b) (mem_univ z)).trans
      (single_le_sum (f := fun j => ∑ b, f j b)
        (fun j _ => sum_nonneg fun b _ => hf j b) (mem_univ i))
  let L := 2*D*(‖h‖/a)
  have hL : 0 ≤ L := by unfold L; positivity
  let r := ε/(L+1)
  have hr : 0 < r := by unfold r; positivity
  have hl : L*r ≤ ε := by
    unfold r
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [he]
  refine ⟨r,hr,?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop (2*ε)),
    ht.eventually (eventually_ge_atTop (2*C*B/ε))] with n hn hq' hq'' x q hx
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < q := by unfold q; positivity
  have hsq : q^2 = √(n:ℝ) := by
    unfold q
    rw [← Real.rpow_mul_natCast hp.le,Real.sqrt_eq_rpow]
    norm_num
  have h4 : q^4 = (n:ℝ) := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,hsq,Real.sq_sqrt hp.le]
  let V := multiWardenCov (trueWordLaw (Q ∘ x)) (multiWardenScore G) g' g'
  have hv : |V-1| ≤ ε/q := by
    have h' : multiWardenCov (Q none) G g' g' = 1 := (hI g).trans (by rw [hg,one_pow])
    have h0 : ‖g'‖ ≤ 1 := hg.le
    have h1 := hcov n hn x g' g' h0 h0
    rw [h'] at h1
    refine h1.trans ?_
    have h2 := (hw n hn x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ‖h‖/a)) (sqrt_nonneg _))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hD) hp.le).trans ?_
    rw [← hsq,← h4]
    refine le_trans ?_ (div_le_div_of_nonneg_right hl hq.le)
    unfold L
    field_simp
    <;> ring_nf <;> exact le_rfl
  have hs : ε/q ≤ 1/2 := (div_le_iff₀ hq).mpr (by change 2*ε ≤ q at hq'; linarith only [hq'])
  have hV : 0 < V := by linarith only [(abs_le.mp hv).1,hs]
  have hσ : |√V-1| ≤ ε/q := by
    refine le_trans ?_ hv
    calc
      _ ≤ |√V-1| * |√V+1| := le_mul_of_one_le_right (abs_nonneg _)
        ((by linarith only [sqrt_nonneg V] : 1 ≤ √V+1).trans (le_abs_self _))
      _ = _ := by rw [← abs_mul,show (√V-1)*(√V+1) = V-1 by nlinarith [Real.sq_sqrt hV.le]]
  refine ⟨√V,hσ,?_⟩
  intro t
  have h := multiTesting_berry hc hBE hn (Q ∘ x) G g' (fun i => hb (x i)) hV t
  dsimp only [G] at h
  rw [multiWardenShift_mean Q H u hu hn x] at h
  refine h.trans ?_
  change C * B / (√(n:ℝ)*√V) ≤ ε/q
  have hlow : 1/2 ≤ √V := by linarith only [(abs_le.mp hσ).1,hs]
  have hbound : 2*C*B ≤ q*ε := (div_le_iff₀ he).mp hq''
  rw [← hsq,div_le_div_iff₀ (by positivity) hq]
  linarith only [mul_le_mul_of_nonneg_right hbound hq.le,
    mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ ε*q^2)]

end
open Lean in
run_cmd do
  for decl in [``multiTesting_projection] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder

