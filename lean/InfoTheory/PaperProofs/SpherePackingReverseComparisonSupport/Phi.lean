import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Infeasible

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Real Filter Topology

def radialCosts (m : ℕ) (d a : ℝ) :=
  (fun r => d*r / ((1-(2*d)^(m+1)*lune m a r)^(((m:ℝ)+1)⁻¹:ℝ))) ''
    {r | 0 < r ∧ (2*d)^(m+1)*lune m a r < 1}

def Phi (m : ℕ) (d a : ℝ) := sInf (radialCosts m d a)

variable {m : ℕ} {d a R : ℝ} {K : ℝ → ℝ}

theorem radial_lower (hd : 1/2 ≤ d) (hr : 0 ≤ R)
    (h : ∀ r, 0 < r → (2*d)^(m+1)*lune m a r < 1 → R ≤ r) :
    d*R ∈ lowerBounds (radialCosts m d a) := by
  have hp : 0 < d := by linarith
  rintro _ ⟨r,⟨h₁,h₂⟩,rfl⟩
  have hb : 0 < 1-(2*d)^(m+1)*lune m a r := by linarith
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h r h₁ h₂) hp.le)
  exact mul_le_of_le_one_right (by positivity)
    (rpow_le_one hb.le (sub_le_self _ (mul_nonneg (by positivity) (lune_nonneg _ _ _)))
      (by positivity))

def admissibleCap (m : ℕ) (a : ℝ) (K : ℝ → ℝ) :=
  ∀ t, 0 ≤ t → t < 1 → lune m a (radius a t) ≤ K t ∧ K t ≤ half (m+1) t

set_option maxHeartbeats 500000 in
theorem radial_compare (ha : 0 < a) (hd : 1/2 ≤ d) (hk : admissibleCap m a K) :
    (radialCosts m d a).Nonempty ∧
    Phi m d a ≤ sInf (costs (m+1) d a K) ∧
    sInf (costs (m+1) d a K) ≤ (2:ℝ)^(((m:ℝ)+1)⁻¹:ℝ) * F d a := by
  have hp : 0 < d := by linarith
  have hu := fun t h₁ h₂ => (hk t h₁ h₂).2
  have hr (t : ℝ) (ht : 0 ≤ t) : 0 < radius a t := by unfold radius; positivity
  have hx (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1) :=
    mul_le_mul_of_nonneg_left (hk t ht ht').1 (by positivity : 0 ≤ (2*d)^(m+1))
  obtain ⟨h₁,h₂⟩ := cutoff_range hd
  have hb : (2*d)^(m+1) * K (cutoff d) < 1 :=
    (admissible hd hu).trans_lt (by norm_num)
  refine ⟨⟨_, cutoff d |> radius a, ⟨hr _ h₁,(hx _ h₁ h₂).trans_lt hb⟩, rfl⟩,
    le_csInf ⟨_, cutoff d, ⟨h₁,h₂,hb⟩,rfl⟩ ?_, ?_⟩
  · rintro _ ⟨t,⟨ht,ht',hc⟩,rfl⟩
    have hl := (hx t ht ht').trans_lt hc
    have hm := Set.mem_image_of_mem (fun r => d*r /
        ((1-(2*d)^(m+1)*lune m a r)^(((m:ℝ)+1)⁻¹:ℝ)))
        (show radius a t ∈ {r | 0 < r ∧ (2*d)^(m+1)*lune m a r < 1} from ⟨hr t ht,hl⟩)
    apply (csInf_le (s:=radialCosts m d a)
      ⟨_,radial_lower hd (R:=0) le_rfl (fun _ h _ => h.le)⟩ hm).trans
    have hc' := sub_pos.mpr hc
    push_cast
    exact div_le_div_of_nonneg_left (mul_pos hp (hr t ht)).le (by positivity)
      (rpow_le_rpow hc'.le (sub_le_sub_left (hx t ht ht') _) (by positivity))
  · have hh := cost_chain (Nat.succ_ne_zero m) hd (a:=a) hu (b:=0)
      (fun t ht _ _ => by
        rw [zero_pow (Nat.succ_ne_zero m), mul_zero]
        exact pow_nonneg (mul_pos hp (hr t ht)).le _)
    rw [← Nat.cast_add_one]
    exact hh.2

open Lean in
run_cmd do
  for result in [``radial_lower, ``radial_compare] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
