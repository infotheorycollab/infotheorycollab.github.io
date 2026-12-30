import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Lengths
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Boundary

def sample (c : ℝ) (m : ℕ) := ⌈c*m⌉₊

theorem sample_infty {c : ℝ} (hc : 0 < c) : Tendsto (sample c) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)

theorem sample_limit {c a : ℝ} {f : ℕ → ℝ} (hc : 0 < c)
    (hf : Tendsto (fun n : ℕ => f n/n) atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => f (sample c m)/m) atTop (𝓝 (a*c)) := by
  refine ((hf.comp (sample_infty hc)).mul (ceil_limit hc.le)).congr' ?_
  filter_upwards [(sample_infty hc).eventually (eventually_gt_atTop 0)] with m hm
  have h : (0:ℝ) < sample c m := by exact_mod_cast hm
  change f (sample c m)/(sample c m) * ((sample c m:ℝ)/m) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ h.ne']

theorem transfer_rate {a b c p R : ℝ} {k : ℕ → ℕ} {f L : ℕ → ℝ}
    (ht : ∀ n, OneShot (k n) p (f n) (((2:ℝ)^(L n))⁻¹))
    (hf : Tendsto f atTop (𝓝 1))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 a))
    (hl : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 b))
    (hc : 0 < c) (ha : a*c < 1) (hr : 0 ≤ R) (hb : R < b*c) :
    Achievable p R := by
  have h₁ := sample_limit (f := fun n => (k n:ℝ)) hc hk
  have h₂ := sample_limit hc hl
  have h₃ : Tendsto (fun m : ℕ => R+1/(m:ℝ)) atTop (𝓝 R) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add R
  refine eventual_capacity hr (hf.comp (sample_infty hc)) ?_
  filter_upwards [h₁.eventually (Iio_mem_nhds ha),h₃.eventually_lt h₂ hb,
    eventually_gt_atTop 0] with m hm hu hp
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hp
  have hkm : k (sample c m) ≤ m := by
    exact_mod_cast ((div_lt_one hm').mp hm).le
  have hL : m*R+1 ≤ L (sample c m) := by
    rw [lt_div_iff₀ hm',add_mul,div_mul_cancel₀ _ hm'.ne'] at hu
    linarith
  exact enlarge (unused (ht _) hkm) (rank_fit hr hL)

theorem transfer_capacity {a b p : ℝ} {k : ℕ → ℕ} {f L : ℕ → ℝ}
    (ht : ∀ n, OneShot (k n) p (f n) (((2:ℝ)^(L n))⁻¹))
    (hf : Tendsto f atTop (𝓝 1))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 a))
    (hl : Tendsto (fun n : ℕ => L n/n) atTop (𝓝 b)) (ha : 0 < a)
    (hp : p ∈ Set.Icc (0:ℝ) 1) : b ≤ a*D p := by
  by_contra! hh
  have hb := lt_of_le_of_lt (mul_nonneg ha.le (capacity_nonneg p)) hh
  have h : D p/b < 1/a := by
    rw [div_lt_div_iff₀ hb ha]
    linarith
  obtain ⟨c,hc₁,hc₂⟩ := exists_between h
  have hc := lt_of_le_of_lt (div_nonneg (capacity_nonneg p) hb.le) hc₁
  have he : a*c < 1 := by linarith [(lt_div_iff₀ ha).mp hc₂]
  have hg : D p < b*c := by linarith [(div_lt_iff₀ hb).mp hc₁]
  obtain ⟨R,hR,hR'⟩ := exists_between hg
  have hr := transfer_rate ht hf hk hl hc he ((capacity_nonneg p).trans hR.le) hR'
  have hu : BddAbove {x | Achievable p x} := by
    refine ⟨1,?_⟩
    intro x hx
    obtain ⟨_,g,hg,hu⟩ := (show Achievable p x from hx)
    by_contra! hgt
    have hv := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) hgt
    rw [Real.rpow_one] at hv
    have hp' : 0 < (2:ℝ)^x := by positivity
    have hz := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (2:ℝ)/2^x by positivity) ((div_lt_one hp').mpr hv)
    obtain ⟨n,hn⟩ := (hz.eventually_lt hg zero_lt_one).exists
    obtain ⟨c',v,h,_,hw,he'⟩ := hu n
    have hm : ((2:ℝ)^x)^n ≤ target n x := Nat.le_ceil _
    have hh' := (le_abs_self _).trans (fidelity_bound h hw hp.1 hp.2)
    rw [he',one_div,inv_mul_eq_div] at hh'
    rw [div_pow] at hn
    exact hn.not_ge (hh'.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hm))
  exact hR.not_ge (le_csSup hu hr)

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.sample_infty, ``PPT.sample_limit, ``PPT.transfer_rate, ``PPT.transfer_capacity] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
