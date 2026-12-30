import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Peak
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Rounding
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Cauchy
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Capacity
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Boundary

/-- Homogeneous version of max-expectation achievability. Normalizing by
expect n c q gives the unit-peak formulation. -/
def MaxExpectation : Prop :=
  ∀ {n : ℕ} {c v : ℕ → ℝ} {q M : ℝ}, 0 < n → Paired n c v →
    (∀ j ≤ n, 0 ≤ c j) → 0 < q → q < 1 → 0 < expect n c q →
    (∀ x ∈ Set.Icc (0:ℝ) 1, expect n c x ≤ expect n c q) →
    0 < M → (∀ j ≤ n, |v j| ≤ M) →
    ((log (expect n c q) - log M)/n)/log 2 ≤ D q

def MonotoneNoise : Prop := ∀ {p q : ℝ}, 0 < p → p ≤ q → q < 1 → D q ≤ D p

theorem shape_spectrum {m s n : ℕ} {c v : ℕ → ℝ}
    (h : Paired n c v) (he : ∀ x y, sector n c x y = shape m s x y)
    (hn : n = 3*m+s) (ht : 9*m ≤ 2*n) (j : ℕ) (hj : j ≤ n) :
    |v j| ≤ (n:ℝ)+1 := by
  have hh := uniform_bound (n := n) (fun i => (v i : ℂ)) (by norm_num : (0:ℝ) ≤ 1)
    (fun z => by
      rw [shape_gf h he,one_mul,hn]
      exact shape_bound z (by omega : 3*m ≤ 2*s)) hj
  simpa using hh

theorem lower_finite (ha : MaxExpectation) (hb : MonotoneNoise)
    {p : ℝ} (hp : 0 < p) (hu : p < 1/2)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hl : θ p ≤ m/n) (ht : (m:ℝ)/n < 2/9) :
    (curve p (m/n) - log (n+1)/n)/log 2 ≤ D p := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : 9*m < 2*n := by
    have he : (9:ℝ)*m < 2*n := by field_simp at ht; linarith
    exact_mod_cast he
  let s := n-3*m
  have hs : 0 < s := by unfold s; omega
  have hns : n = 3*m+s := by unfold s; omega
  obtain ⟨q,hpq,hq,he⟩ := stationary_point hp hu hl ht
  have hq0 := hp.trans_le hpq
  have hq1 : q < 1 := by linarith
  obtain ⟨c,v,h,hc,hf⟩ := (show Realizable n (shape m s) by rw [hns]; exact realize_shape m s)
  have hg := shape_expect hf
  have hv := value_max hq0 hq hns hm hs he
  have hw := ha hn h (fun j _ => hc j) hq0 hq1
    (by rw [hg]; exact value_pos hq0 hq1 _ _)
    (fun x hx => by rw [hg,hg]; exact hv x hx)
    (by positivity : (0:ℝ) < n+1) (shape_spectrum h hf hns hm'.le)
  rw [hg] at hw
  apply le_trans _ (hw.trans (hb hp hpq hq1))
  have hh := Real.log_le_log (value_pos hp (by linarith) m s)
    (hv p ⟨hp.le,by linarith⟩)
  rw [value_log hp (by linarith) hns hn] at hh
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  rw [sub_div]
  exact sub_le_sub ((le_div_iff₀ hn').mpr (by rwa [mul_comm])) le_rfl

theorem global_lower (ha : MaxExpectation) (hb : MonotoneNoise)
    {p : ℝ} (hp : 0 < p) (hu : p < 1/2) : globalBound p ≤ D p := by
  refine le_of_tendsto (curve_limit hp hu) ?_
  have ht := theta_pos hp hu
  filter_upwards [eventually_gt_atTop 0,
    (ceil_limit ht.le).eventually (Iio_mem_nhds (theta_lt hp hu))] with n hn hh
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  exact lower_finite ha hb hp hu hn (Nat.ceil_pos.mpr (by positivity))
    (ceil_bounds ht.le hn).1 hh

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.shape_spectrum, ``PPT.lower_finite, ``PPT.global_lower] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
