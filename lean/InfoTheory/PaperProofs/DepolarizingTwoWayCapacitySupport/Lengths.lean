import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Padding
import InfoTheory.PaperProofs.DepolarizingTwoWayCapacitySupport.Rounding
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
open Real


namespace PPT
open Filter Topology Boundary
variable {m n : ℕ} {p f M L R : ℝ}

theorem enlarge (h : OneShot n p f M) (hm : M ≤ L) : OneShot n p f L := by
  obtain ⟨c,v,hv,hc,hw,he⟩ := h
  exact ⟨c,v,hv,hc,fun j hj => (hw j hj).trans hm,he⟩

theorem unused (h : OneShot n p f M) (hn : n ≤ m) : OneShot m p f M := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨c,v,hv,hc,hw,he⟩ := h
  refine ⟨_,_,mix_paired hv (identity_paired k),fun j hj => ?_,fun j hj => ?_,?_⟩
  · refine ⟨mix_pos (fun i hi => (hc _ hi).1) (fun _ _ => zero_le_one) j,?_⟩
    have ht := mix_mono (n := n) (m := k) (c := c) (d := fun _ => 1)
      (f := fun _ => 1) (g := fun _ => 1) (fun i hi _ _ => by simpa using (hc _ hi).2) j
    simpa only [mix_constant hj,one_mul] using ht
  · simpa using mix_norm (d := fun _ => 1) hw (show ∀ i ≤ k, |(1:ℝ)| ≤ 1 from fun _ _ => by simp) hj
  rw [mix_expect,he,identity_expect,mul_one]

theorem target_pos (n : ℕ) (R : ℝ) : 0 < target n R :=
  lt_of_lt_of_le (by positivity : 0 < ((2:ℝ)^R)^n) (Nat.le_ceil _)

theorem zero_test (n : ℕ) (p R : ℝ) : OneShot n p 0 (1/target n R) := by
  refine ⟨fun _ => 0,fun _ => 0,?_,fun _ _ => by simp,fun _ _ => ?_,?_⟩
  · intro x y
    simp [sector]
  · simpa using (one_div_pos.mpr (target_pos n R)).le
  simp [expect]

theorem eventual_capacity {g : ℕ → ℝ} (hr : 0 ≤ R) (hg : Tendsto g atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, OneShot n p (g n) (1/target n R)) : Achievable p R := by
  classical
  refine ⟨hr,fun n => if OneShot n p (g n) (1/target n R) then g n else 0,?_,?_⟩
  · exact hg.congr' (h.mono (fun n hn => by simp only [if_pos hn]))
  intro n
  dsimp only
  split_ifs with hn
  · exact hn
  exact zero_test n p R

theorem target_upper (n : ℕ) (hr : 0 ≤ R) : target n R ≤ (2:ℝ)^(n*R+1) := by
  have he : 1 ≤ ((2:ℝ)^R)^n := one_le_pow₀
    (Real.one_le_rpow (by norm_num) hr)
  have hh := Nat.ceil_lt_add_one (show 0 ≤ ((2:ℝ)^R)^n by positivity)
  rw [Real.rpow_add (by norm_num),Real.rpow_one,mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]
  unfold target
  linarith

theorem rank_fit (hr : 0 ≤ R) (h : n*R+1 ≤ L) :
    ((2:ℝ)^L)⁻¹ ≤ 1/target n R := by
  rw [one_div]
  exact inv_anti₀ (target_pos _ _) ((target_upper n hr).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) h))

end PPT

open Lean in
run_cmd do
  for n in #[``PPT.enlarge, ``PPT.unused, ``PPT.target_pos, ``PPT.zero_test, ``PPT.eventual_capacity, ``PPT.target_upper, ``PPT.rank_fit] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.DepolarizingTwoWayCapacity
end
