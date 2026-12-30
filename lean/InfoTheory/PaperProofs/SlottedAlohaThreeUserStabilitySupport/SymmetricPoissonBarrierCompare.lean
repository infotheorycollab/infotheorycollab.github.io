import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonBarrierPoly
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonBarrierLead
import InfoTheory.PaperProofs.SlottedAlohaThreeUserStabilitySupport.SymmetricPoissonCoordinates
import Lean.Util.CollectAxioms

/-! The Poisson contour ratio is bounded by the endpoint-fitted
barrier, with all denominator signs supplied explicitly. -/

namespace InfoTheory.PaperProofs.SlottedAlohaThreeUserStability

theorem symmetric_poisson_barrier_ratio_le {p r s lam y u : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) (hr : 0 < r) (hrp : r ≤ p)
    (hs : s = r*(1-p)) (hl : 0 < lam) (hls : lam < s) (hl₁ : lam < 1)
    (hy : 1 < y) (hu : u ∈ Set.Ioo 0 (poissonArcEndpoint lam s))
    (hroot : (lam/(s*(1-lam)))*y^2+
      (2*p-1)*(lam/(s*(1-lam)))*(lam/(s-lam))*y-lam/(s-lam)=0) :
    let X := poissonArcX lam s u
    let K := lam/(s*(1-lam))
    let w := 1+u
    let gamma := 1-1/y
    let alpha := w-(2*p-1)*u*(w-gamma)/w
    let beta := 2*gamma-gamma^2/w
    0 < 1-alpha*X ∧
      (1-p)/(1-gamma)*u*((1-beta*X)/(1-alpha*X)) ≤ (1-p)*K*y := by
  let X := poissonArcX lam s u
  let a := s*(1-lam)
  let K := lam/a
  let w := 1+u
  let c := 2*p-1
  let g := 1-1/y
  let α := w-c*u*(w-g)/w
  let β := 2*g-g^2/w
  let Z := lam*(1+s*u)
  let B := (lam-a*u)/Z
  let D := poissonBarrierDenominator p lam s g u
  let N := poissonBarrierNumerator lam s g u
  have hs0 := hl.trans hls
  have hl0 := sub_pos.mpr hl₁
  have ha : 0 < a := mul_pos hs0 hl0
  have hsGap := sub_pos.mpr hls
  have huw : 0 < w := by dsimp [w]; linarith only [hu.1]
  have hy0 : 0 < y := zero_lt_one.trans hy
  have hg0 : 0 ≤ g := sub_nonneg.mpr ((div_le_one hy0).2 hy.le)
  have hg1 : g < 1 := sub_lt_self _ (one_div_pos.mpr hy0)
  have hgsmall : 0 < 1-g := sub_pos.mpr hg1
  have hsp : s ≤ p := by rw [hs]; nlinarith only [hrp,mul_nonneg hr.le hp.le]
  have hZ : 0 < Z := by dsimp [Z]; have h := hu.1; positivity
  have hK : K*s*(1-lam)=lam := by dsimp [K,a]; field_simp [hs0.ne',hl0.ne']
  have hmatch : s*(1-lam)*(1-g)^2 = (s-lam)+(2*p-1)*(1-g)*lam := by
    dsimp [g]
    field_simp [hy0.ne']
    field_simp [hs0.ne',hl0.ne',hsGap.ne'] at hroot
    apply mul_left_cancel₀ hl.ne'
    linear_combination -hroot
  have hD : 0 < D := poisson_barrier_denominator_pos hp hp₁ hl hls hsp hl₁ hg0 hg1 hu.1.le hmatch
  have hN : 0 < lam*s+2*g*s*(1-lam)-K*2*(1-p)*s*(1-lam) :=
    poisson_barrier_leading_gap_pos hp hp₁ hr hrp hs hl hls hl₁ rfl rfl hy hroot
  obtain ⟨_,_,_,hc⟩ := symmetric_poisson_arc_coordinates hl hls hl₁.le
  obtain ⟨hX,hXB,_⟩ := hc u hu
  change 0 < X at hX
  change X ≤ B at hXB
  have hUK : u ≤ K := by
    have hB := hX.trans_le hXB
    have hnum : 0 < lam-a*u := (div_pos_iff_of_pos_right hZ).mp hB
    exact (le_div_iff₀ ha).2 (by linarith only [hnum])
  have hdiff : 0 ≤ K*D-N := by
    rw [show K*D-N=(lam*s+2*g*s*(1-lam)-K*2*(1-p)*s*(1-lam))*u*(K-u) from
      poisson_barrier_polynomial_difference hl.ne' hK hmatch]
    exact mul_nonneg (mul_nonneg hN.le hu.1.le) (sub_nonneg.mpr hUK)
  have hprop : c*u*(w-g) ≤ u*w := by
    have hT : c*(w-g) ≤ w-g := by
      have hc1 : c ≤ 1 := by dsimp [c]; linarith only [hp₁]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1
        (show 0 ≤ w-g by dsimp only [w]; linarith only [hg1,hu.1])
    nlinarith only [mul_le_mul_of_nonneg_left hT hu.1.le, mul_nonneg hu.1.le hg0]
  have hα : 0 ≤ α := by
    have hb := (div_le_iff₀ huw).2 hprop
    dsimp only [α,w]
    linarith only [hb]
  have hαβ : 0 ≤ α-β := by
    have he : α-β = (w-g)*((1-g)+2*(1-p)*u)/w := by
      dsimp [α,β,c,w]
      field_simp [show 1+u ≠ 0 from huw.ne']
      ring
    rw [he]
    have hwu : 0 < w-g := by dsimp [w]; linarith only [hg1,hu.1]
    have hpu : 0 < 1-p := sub_pos.mpr hp₁
    have hu0 := hu.1
    positivity
  have hBZ : B * Z = lam - a * u := div_mul_cancel₀ _ hZ.ne'
  have hαw : α * w = w^2 - c*u*(w-g) := by
    dsimp only [α]
    rw [sub_mul, div_mul_cancel₀ _ huw.ne', sq]
  have hβw : β * w = 2*g*w-g^2 := by
    dsimp only [β]
    rw [sub_mul, div_mul_cancel₀ _ huw.ne']
  have hde : (1-α*B)*(Z*w) = u*D := by
    calc
      _ = Z*w - (α*w)*(B*Z) := by ring
      _ = _ := by rw [hαw, hBZ]; dsimp only [D,poissonBarrierDenominator,Z,a,c,w]; ring
  have hnu : (1-β*B)*(Z*w) = N := by
    calc
      _ = Z*w - (β*w)*(B*Z) := by ring
      _ = _ := by rw [hβw, hBZ]; rfl
  have hdb : 0 < 1-α*B := by
    exact pos_of_mul_pos_left (show 0 < (1-α*B)*(Z*w) by rw [hde]; exact mul_pos hu.1 hD)
      (mul_nonneg hZ.le huw.le)
  have hdX : 0 < 1-α*X := hdb.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hXB hα) _)
  have hmono : (1-β*X)/(1-α*X) ≤ (1-β*B)/(1-α*B) := by
    apply (div_le_div_iff₀ hdX hdb).2
    nlinarith only [mul_nonneg hαβ (sub_nonneg.mpr hXB)]
  have hration : u*((1-β*B)/(1-α*B)) = N/D := by
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hdb.ne' hD.ne').2
    apply mul_right_cancel₀ (mul_pos hZ huw).ne'
    calc
      _ = ((1-β*B)*(Z*w)) * ((1-α*B)*(Z*w)) := by rw [hde]; ring
      _ = _ := by rw [hnu]; ring
  have hratio : u*((1-β*X)/(1-α*X)) ≤ K := by
    calc
      _ ≤ u*((1-β*B)/(1-α*B)) := mul_le_mul_of_nonneg_left hmono hu.1.le
      _ = N/D := hration
      _ ≤ K := (div_le_iff₀ hD).2 (sub_nonneg.mp hdiff)
  refine ⟨hdX,?_⟩
  change (1-p)/(1-g)*u*((1-β*X)/(1-α*X)) ≤ (1-p)*K*y
  have hcoeff : (1-p)/(1-g) = (1-p)*y := by
    dsimp only [g]
    field_simp [hy0.ne'] <;> ring
  rw [hcoeff,mul_assoc]
  have hmul := mul_le_mul_of_nonneg_left hratio (mul_nonneg (sub_pos.mpr hp₁).le hy0.le)
  nlinarith only [hmul]

open Lean Elab Command in
run_cmd do
  let n := ``symmetric_poisson_barrier_ratio_le
  let axioms := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
  unless axioms.isEmpty do
    throwError "{n} depends on disallowed axioms {axioms}"

end InfoTheory.PaperProofs.SlottedAlohaThreeUserStability
