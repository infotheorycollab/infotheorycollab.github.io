import InfoTheory.PaperProofs.MutualFInformationSubadditivitySupport.Boundary

noncomputable section
namespace InfoTheory.PaperProofs.MutualFInformationSubadditivity
open Real Set Filter Topology
open scoped Classical BigOperators



variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : Law X} {q : Law Y} {r : Law Z} {A B v : X → ℝ} {f : ℝ → ℝ}


theorem tendsto_I {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) (p : Law X)
    (W : Chan X Y) (V : ℝ → Chan X Y)
    (hv : ∀ y x, Tendsto (fun t => (V t).W y x) (𝓝[>] 0) (𝓝 (W.W y x))) :
    Tendsto (fun t => I g p (V t)) (𝓝[>] 0) (𝓝 (I g p W)) := by
  have hq (y : Y) : Tendsto (fun t => ((V t).out p).w y) (𝓝[>] 0)
      (𝓝 ((W.out p).w y)) :=
    tendsto_finsetSum _ fun x _ => (hv y x).const_mul (p.w x)
  have e (B : Chan X Y) : I g p B = ∑ y, ∑ x, p.w x *
      ((B.out p).w y*g (B.W y x/(B.out p).w y)) := by
    simp only [I,Law.E,Finset.mul_sum,mul_left_comm]
  simp_rw [e]
  exact tendsto_finsetSum _ fun y _ => tendsto_finsetSum _ fun x _ =>
    tendsto_weighted hg W V y x (hv y x) (hq y)

def Chan.smooth (W : Chan X Y) (p : Law X) (t : ℝ) : Chan X Y :=
  if h : 0 < t ∧ t < 1 then {
    W := fun y x => (1-t)*W.W y x + t*(W.out p).w y
    nn := fun y x => add_nonneg (mul_nonneg (sub_nonneg.mpr h.2.le) (W.nn y x))
      (mul_nonneg h.1.le ((W.out p).nn y))
    total := fun x => by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, W.total,
        Law.total]
      ring } else W

theorem smooth_range : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 :=
  eventually_mem_nhdsWithin.and (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)
    |>.filter_mono nhdsWithin_le_nhds)

theorem Chan.tendsto_smooth (W : Chan X Y) (p : Law X) (y : Y) (x : X) :
    Tendsto (fun t => (W.smooth p t).W y x) (𝓝[>] 0) (𝓝 (W.W y x)) := by
  have et : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have e : Tendsto (fun t : ℝ => (1-t)*W.W y x + t*(W.out p).w y) (𝓝[>] 0)
      (𝓝 (W.W y x)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub et
      |>.mul_const (W.W y x)).add (et.mul_const ((W.out p).w y)) :
      Tendsto _ (𝓝[>] (0:ℝ)) _)
  exact e.congr' (smooth_range.mono fun t ht => by simp [smooth,ht])

theorem Chan.regular_smooth (W : Chan X Y) (p : Law X) {t : ℝ} (ht : 0 < t ∧ t < 1) :
    (W.smooth p t).Regular p := by
  intro y hy x _
  have he : ((W.smooth p t).out p).w y = (W.out p).w y := by
    simp only [out,smooth,dite_eq_left ht,Law.add,Law.mul,Law.const]
    ring
  rw [he] at hy
  simp only [smooth,dite_eq_left ht]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (W.nn y x))
    (mul_pos ht.1 hy)

open Lean in
run_cmd do
  for n in #[``tendsto_I, ``Chan.smooth, ``smooth_range, ``Chan.tendsto_smooth, ``Chan.regular_smooth] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.MutualFInformationSubadditivity
end
