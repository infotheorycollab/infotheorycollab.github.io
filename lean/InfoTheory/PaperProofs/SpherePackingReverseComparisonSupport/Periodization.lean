import InfoTheory.PaperProofs.SpherePackingReverseComparisonSupport.Periodic

noncomputable section
namespace InfoTheory.PaperProofs.SpherePackingReverseComparison
open Metric MeasureTheory Filter Topology

variable {n : ℕ} [NeZero n] {C : Set (E n)} {L r : ℝ}

theorem periodic_hits (hL : 0 < L) (hr : 0 < r) (S : Finset (E n))
    (hs : Sep r (S : Set (E n))) (x : E n) :
    countAt S (cube n L) x ≤ periodicDelta n * (L+2*r)^n / (r^n*v n) := by
  classical
  let T := hits S (cube n L) x
  let f := fun y => y-x
  have hu : (↑(T.image f) : Set (E n)) ⊆ cube n L := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hz).2
  have ht : Sep r (T.image f : Set (E n)) := by
    intro y hy z hz hn
    obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    unfold f
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hs (Finset.mem_filter.mp hu').1 (Finset.mem_filter.mp hw).1
      (fun h => hn (congrArg f h))
  have hh := tile_density hL hr hu ht
  rw [Finset.card_image_of_injective T (show Function.Injective f from
    fun _ _ h => by simpa [f] using h), div_le_iff₀ (by positivity)] at hh
  exact (le_div_iff₀ (mul_pos (pow_pos hr _) (v_pos n))).2 hh

theorem periodic_upper (hr : 0 < r) (hs : Sep r C) :
    density C r ≤ periodicDelta n := by
  have hh : ∀ᶠ L : ℝ in atTop, density C r * (L/(L+2*r))^n ≤ periodicDelta n := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    have hp := v_pos n
    have hb := density_upper hr hs (cube_compact n L).measurableSet
      (cube_compact n L).measure_lt_top.ne (by rw [cube_volume n hL.le]; positivity)
      (by positivity : 0 < √n*|L|+1) (fun z hz => (cube_bound hz).trans (by linarith))
      (periodic_hits hL hr)
    rw [cube_volume n hL.le] at hb
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    apply (le_div_iff₀ (by positivity : 0 < L^n)).mp
    exact hb.trans_eq (by field_simp)
  have ht := ((tendsto_natCast_div_add_atTop (2*r)).pow n).const_mul (density C r)
  rw [one_pow,mul_one] at ht
  exact le_of_tendsto ht (tendsto_natCast_atTop_atTop.eventually hh)

theorem periodic_eq (n : ℕ) [NeZero n] : periodicDelta n = Delta n := by
  have h : (densities n Periodic).Nonempty :=
    ⟨_, repeatSet (∅:Finset (E n)) (1+2*1),1,one_pos,
      repeat_sep one_pos one_pos (by simp) (by simp [Sep]),
      repeat_periodic _ (by norm_num), rfl⟩
  have hs : densities n Periodic ⊆ densities n (fun _ => True) := by
    rintro _ ⟨A,r,hr,ha,_,rfl⟩
    exact ⟨A,r,hr,ha,trivial,rfl⟩
  apply le_antisymm (csSup_le_csSup (densities_bdd _) h hs)
  apply csSup_le (h.mono hs)
  rintro _ ⟨A,r,hr,ha,_,rfl⟩
  exact periodic_upper hr ha

open Lean in
run_cmd do
  for result in [``periodic_hits, ``periodic_upper, ``periodic_eq] do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "{result} depends on {ax}"

end InfoTheory.PaperProofs.SpherePackingReverseComparison
