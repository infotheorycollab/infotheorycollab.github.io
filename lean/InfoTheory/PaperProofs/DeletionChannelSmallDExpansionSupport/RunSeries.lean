import InfoTheory.PaperProofs.DeletionChannelSmallDExpansionSupport.RunLaw

/-! The odd-gap probability and the transform of a geometric sum of strictly positive shortened runs. -/
noncomputable section
open Finset Real
open scoped Classical
namespace InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal

variable {n : ℕ}

variable {u t : ℝ}

theorem odd_gap (hu : 0 ≤ u) (hv : u < 1) :
    HasSum (fun k : ℕ => (1-u)*u^(2*k)) (1/(1+u)) := by
  have hh := (hasSum_geometric_of_lt_one (sq_nonneg u) (by nlinarith : u^2 < 1)).mul_left (1-u)
  have he : (1-u)*(1-u^2)⁻¹ = 1/(1+u) := by
    have hp : 0 < 1-u^2 := by nlinarith
    field_simp
    ring
  rw [he] at hh
  simpa only [pow_mul] using hh

theorem compound (hu : 0 ≤ u) (hv : u < 1) (ht : u ≤ t) (hw : t ≤ 1) :
    HasSum (fun k : ℕ => 1/(1+u) * (u/(1+u))^k * ((t-u)/(1-u))^(k+1))
      ((t-u)/(1-u*t)) := by
  let r := (t-u)/(1-u)
  have hd : 0 < 1-u := sub_pos.mpr hv
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr ht) hd.le
  have hs : r ≤ 1 := (div_le_one hd).mpr (by linarith)
  have hg : u/(1+u)*r < 1 := (mul_le_of_le_one_right (by positivity) hs).trans_lt
    ((div_lt_one (by positivity)).mpr (by linarith))
  have hh := (hasSum_geometric_of_lt_one (by positivity) hg).mul_left (1/(1+u)*r)
  have he : 1/(1+u)*r*(1-u/(1+u)*r)⁻¹ = (t-u)/(1-u*t) := by
    have hp : 0 < 1-u*t := by nlinarith
    have hz := sub_pos.mpr hg
    rw [← div_eq_mul_inv]
    apply (div_eq_div_iff hz.ne' hp.ne').mpr
    unfold r at *
    field_simp
    ring
  rw [he] at hh
  convert hh using 1
  funext k
  change 1/(1+u) * (u/(1+u))^k * r^(k+1) = _
  rw [pow_succ,mul_pow]
  ring

theorem run_transform (p : RunLaw) {d s : ℝ} (hd : 0 ≤ d) (hu : d < 1)
    (hs : 0 ≤ s) (hv : s ≤ 1) :
    let u := p.pgf d
    let t := p.pgf (d+(1-d)*s)
    HasSum (fun k : ℕ => 1/(1+u) * (u/(1+u))^k * ((t-u)/(1-u))^(k+1))
      ((t-u)/(1-u*t)) := by
  have he : d ≤ d+(1-d)*s := by nlinarith
  have hw : d+(1-d)*s ≤ 1 := by nlinarith
  obtain ⟨h₁,h₂⟩ := p.pgf_bound hd hu.le
  exact compound h₁ (h₂.trans_lt hu) (p.pgf_mono hd he hw)
    ((p.pgf_bound (hd.trans he) hw).2.trans hw)

open Lean in
run_cmd do
  for nm in #[``odd_gap,``compound,``run_transform] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.DeletionChannelSmallDExpansion.Renewal
end
