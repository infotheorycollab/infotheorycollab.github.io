import InfoTheory.PaperProofs.CovertBroadcastSquareRootRegionSupport.SuperpositionCoding

/-!
# Profile Achievability: Single-Letter Expansions and Theorem 2

Constructs the single-letter auxiliary `(P_U, K)` for any strict finite profile `π̃`,
proves the exact MI and second-order KL expansions (eqs. (16)–(18)), establishes uniform
Bernstein `(M_0, C_1)` bounds on the information densities, and proves:
- `theorem2_superposition_coding` (Theorem 2, all three branches: interior, `B_2 = 0`, `A = B_1`)
- `theorem2_superposition_L2_zero` (Theorem 2, `L_2 = 0` single-layer branch)
- `single_layer_prefix_achievable` (memoryless channel-prefix achievability for Theorem 3)
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Filter Topology

namespace InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion

/-- Local alias for `Active X x0` with implicit `X`. -/
abbrev ActiveX {X : Type*} (x0 : X) := Active X x0

/-! ## Elementary Analytic Inequalities -/

section ElementaryLog

/-- For `|u| ≤ 1/2`, `(1 + u) log (1 + u) - u ≤ u^2 / 2 + |u|^3`. -/
lemma one_add_mul_log_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    (1 + u) * Real.log (1 + u) - u ≤ u ^ 2 / 2 + |u| ^ 3 := by
  by_cases h0 : 0 ≤ u
  · -- For `u ≥ 0`, `(1 + u) log(1 + u) - u ≤ u^2 / 2 ≤ u^2 / 2 + |u|^3`
    let g : ℝ → ℝ := fun x => x ^ 2 / 2 - ((1 + x) * Real.log (1 + x) - x)
    have hg_deriv : ∀ x ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (x - Real.log (1 + x)) x := by
      intro x hx
      have hpos : (0 : ℝ) < 1 + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun t => t ^ 2 / 2) x x := by
        simpa using ((hasDerivAt_pow 2 x).div_const 2)
      have h2 : HasDerivAt (fun t => (1 + t) * Real.log (1 + t)) (Real.log (1 + x) + 1) x := by
        have hlin : HasDerivAt (fun t => 1 + t) 1 x := by simpa using (hasDerivAt_id x).const_add 1
        have hlog : HasDerivAt (fun t => Real.log (1 + t)) (1 / (1 + x)) x := by
          simpa using hlin.log hpos.ne'
        convert hlin.mul hlog using 1
        field_simp [hpos.ne']
      have h3 : HasDerivAt (fun t => (1 + t) * Real.log (1 + t) - t) (Real.log (1 + x)) x := by
        have h := h2.sub (hasDerivAt_id x)
        rw [add_sub_cancel_right] at h; exact h
      exact h1.sub h3
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
      · exact fun x hx => by rw [interior_Icc] at hx; exact (hg_deriv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hg_deriv x ⟨hx.1.le, hx.2.le⟩).deriv]
        have hpos : (0 : ℝ) < 1 + x := by linarith [hx.1]
        have hle := Real.log_le_sub_one_of_pos hpos
        linarith
    have hgu := hmono ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩ h0
    have hg0 : g 0 = 0 := by simp [g]
    have habs : 0 ≤ |u| ^ 3 := by positivity
    rw [hg0] at hgu; dsimp only [g] at hgu
    linarith
  · -- For `-1/2 ≤ u < 0`, let `x = -u ∈ (0, 1/2]`
    push Not at h0
    set x := -u
    have hx0 : 0 < x := by linarith
    have hx1 : x ≤ 1 / 2 := by rw [abs_of_neg h0] at hu; linarith
    let k : ℝ → ℝ := fun t => t + 3 * t ^ 2 + Real.log (1 - t)
    have hk_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt k (1 + 6 * t - 1 / (1 - t)) t := by
      intro t ht
      have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2, hx1]
      have h1 : HasDerivAt (fun s => s + 3 * s ^ 2) (1 + 6 * t) t := by
        have hp : HasDerivAt (fun s => 3 * s ^ 2) (6 * t) t := by
          have h := (hasDerivAt_pow 2 t).const_mul 3
          have heq : 3 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) = 6 * t := by norm_num; ring
          rwa [heq] at h
        exact (hasDerivAt_id t).add hp
      have hlin : HasDerivAt (fun s => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      have hlog : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using hlin.log hpos.ne'
      have hsum := h1.add hlog
      have heq : 1 + 6 * t + -1 / (1 - t) = 1 + 6 * t - 1 / (1 - t) := by ring
      rwa [heq] at hsum
    have hk_mono : MonotoneOn k (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => (hk_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => by rw [interior_Icc] at ht; exact (hk_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hk_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2, hx1]
        rw [sub_nonneg, div_le_iff₀ hpos]
        nlinarith [ht.1, ht.2, hx1]
    have hk_nn : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ k t := fun t ht => by
      have h0' : k 0 = 0 := by simp [k]
      linarith [hk_mono ⟨le_rfl, hx0.le⟩ ht ht.1]
    let h : ℝ → ℝ := fun t => t ^ 2 / 2 + t ^ 3 - (1 - t) * Real.log (1 - t) - t
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt h (k t) t := by
      intro t ht
      have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2, hx1]
      have h1 : HasDerivAt (fun s => s ^ 2 / 2 + s ^ 3) (t + 3 * t ^ 2) t := by
        have hp2 : HasDerivAt (fun s => s ^ 2 / 2) t t := by simpa using (hasDerivAt_pow 2 t).div_const 2
        have hp3 : HasDerivAt (fun s => s ^ 3) (3 * t ^ 2) t := by simpa using hasDerivAt_pow 3 t
        exact hp2.add hp3
      have hlin : HasDerivAt (fun s => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
      have hlog : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa using hlin.log hpos.ne'
      have hmul : HasDerivAt (fun s => (1 - s) * Real.log (1 - s)) (-Real.log (1 - t) - 1) t := by
        have := hlin.mul hlog
        have heq : -1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t)) = -Real.log (1 - t) - 1 := by
          field_simp [hpos.ne']; ring
        rwa [heq] at this
      have htot := (h1.sub hmul).sub (hasDerivAt_id t)
      have heq : t + 3 * t ^ 2 - (-Real.log (1 - t) - 1) - 1 = k t := by dsimp only [k]; ring
      rwa [heq] at htot
    have hh_mono : MonotoneOn h (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => by rw [interior_Icc] at ht; exact (hh_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hh_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact hk_nn t ⟨ht.1.le, ht.2.le⟩
    have hhx := hh_mono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    have hh0 : h 0 = 0 := by simp [h]
    have habs : |u| = x := abs_of_neg h0
    have hu_eq : 1 + u = 1 - x := by linarith
    have hsq : u ^ 2 = x ^ 2 := by dsimp [x]; ring
    rw [hh0] at hhx; dsimp only [h] at hhx
    rw [habs, hu_eq, hsq]; linarith

/-- For `|u| ≤ 1/2`, `|Real.log (1 + u)| ≤ 2 * |u|`. -/
lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  by_cases h0 : 0 ≤ u
  · rw [abs_of_nonneg h0, abs_of_nonneg (Real.log_nonneg (by linarith))]
    have hle := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
    linarith
  · push Not at h0
    have hpos : (0 : ℝ) < 1 + u := by rw [abs_of_neg h0] at hu; linarith
    have hle0 : Real.log (1 + u) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
    rw [abs_of_nonpos hle0, abs_of_neg h0]
    have hinv : -Real.log (1 + u) = Real.log (1 / (1 + u)) := by
      rw [one_div, Real.log_inv]
    rw [hinv]
    have hle := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    have hhalf : (1 / 2 : ℝ) ≤ 1 + u := by rw [abs_of_neg h0] at hu; linarith
    have hbound : 1 / (1 + u) - 1 ≤ 2 * (-u) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hpos]
      nlinarith
    linarith

/-- Elementary polynomial lower bound on `Real.exp`: for `x ≥ 0`, `x^4 / 24 ≤ Real.exp x`. -/
lemma pow_four_div_24_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 / 24 ≤ Real.exp x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ≤ Real.exp t := fun t _ => by linarith [Real.add_one_le_exp t]
  have h2 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
    intro t ht
    let f : ℝ → ℝ := fun s => Real.exp s - (1 + s + s ^ 2 / 2)
    have hf : ∀ s : ℝ, HasDerivAt f (Real.exp s - (1 + s)) s := fun s => by
      have hp : HasDerivAt (fun u => 1 + u + u ^ 2 / 2) (1 + s) s := by
        have hq : HasDerivAt (fun u => u ^ 2 / 2) s s := by simpa using (hasDerivAt_pow 2 s).div_const 2
        exact ((hasDerivAt_id s).const_add 1).add hq
      exact (Real.hasDerivAt_exp s).sub hp
    have hmono : MonotoneOn f (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; rw [(hf s).deriv]; linarith [h1 s hs.1.le])
    have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at this; dsimp only [f] at this; linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 + t + t ^ 2 / 2 + t ^ 3 / 6 ≤ Real.exp t := by
    intro t ht
    let f : ℝ → ℝ := fun s => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)
    have hf : ∀ s : ℝ, HasDerivAt f (Real.exp s - (1 + s + s ^ 2 / 2)) s := fun s => by
      have hp : HasDerivAt (fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6) (1 + s + s ^ 2 / 2) s := by
        have hq2 : HasDerivAt (fun u => u ^ 2 / 2) s s := by simpa using (hasDerivAt_pow 2 s).div_const 2
        have hq3 : HasDerivAt (fun u => u ^ 3 / 6) (s ^ 2 / 2) s := by
          have := (hasDerivAt_pow 3 s).div_const 6
          simpa [show (3 : ℝ) * s ^ (3 - 1) / 6 = s ^ 2 / 2 by ring] using this
        exact (((hasDerivAt_id s).const_add 1).add hq2).add hq3
      exact (Real.hasDerivAt_exp s).sub hp
    have hmono : MonotoneOn f (Set.Icc 0 t) := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; rw [(hf s).deriv]; linarith [h2 s hs.1.le])
    have := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at this; dsimp only [f] at this; linarith
  have h4 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
    let f : ℝ → ℝ := fun s => Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24)
    have hf : ∀ s : ℝ, HasDerivAt f (Real.exp s - (1 + s + s ^ 2 / 2 + s ^ 3 / 6)) s := fun s => by
      have hp : HasDerivAt (fun u => 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) (1 + s + s ^ 2 / 2 + s ^ 3 / 6) s := by
        have hq2 : HasDerivAt (fun u => u ^ 2 / 2) s s := by simpa using (hasDerivAt_pow 2 s).div_const 2
        have hq3 : HasDerivAt (fun u => u ^ 3 / 6) (s ^ 2 / 2) s := by
          have := (hasDerivAt_pow 3 s).div_const 6
          simpa [show (3 : ℝ) * s ^ (3 - 1) / 6 = s ^ 2 / 2 by ring] using this
        have hq4 : HasDerivAt (fun u => u ^ 4 / 24) (s ^ 3 / 6) s := by
          have := (hasDerivAt_pow 4 s).div_const 24
          simpa [show (4 : ℝ) * s ^ (4 - 1) / 24 = s ^ 3 / 6 by ring] using this
        exact ((((hasDerivAt_id s).const_add 1).add hq2).add hq3).add hq4
      exact (Real.hasDerivAt_exp s).sub hp
    have hmono : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      (fun s _ => (hf s).continuousAt.continuousWithinAt)
      (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
      (fun s hs => by rw [interior_Icc] at hs; rw [(hf s).deriv]; linarith [h3 s hs.1.le])
    have := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0] at this; dsimp only [f] at this; linarith
  have hnn : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  linarith

end ElementaryLog

/-! ## Single-Letter Auxiliary `(P_U, K)` for Strict Finite Profiles -/

section ProfileAux

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- A finite profile is strict if every entry has strictly positive weight `w > 0`
    and strictly positive activity `t > 0`. -/
def StrictProfile {x0 : X} (π : Profile X x0) : Prop :=
  ∀ e ∈ π, 0 < e.w ∧ 0 < e.t

/-- Total normalized auxiliary weight `∑_u w_u / t_u`. -/
noncomputable def profileWeightSum {x0 : X} (π : Profile X x0) : ℝ :=
  ∑ u : Fin π.length, (π.get u).w / (π.get u).t

lemma profileWeightSum_nonneg {x0 : X} (π : Profile X x0) :
    0 ≤ profileWeightSum π := by
  refine Finset.sum_nonneg fun u _ => ?_
  have hw := (π.get u).w_nonneg
  have ht := (π.get u).t_nonneg
  exact div_nonneg hw ht

/-- Auxiliary input distribution `P_U` on `Option (Fin π.length)`:
    `P_U(some u) = α * (w_u / t_u)`, `P_U(none) = 1 - α * ∑_u (w_u / t_u)`. -/
noncomputable def profilePU {x0 : X} (π : Profile X x0) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1) :
    ProbDist (Option (Fin π.length)) where
  pmf := fun
    | none => 1 - α * profileWeightSum π
    | some u => α * ((π.get u).w / (π.get u).t)
  nonneg := by
    intro o; cases o with
    | none => linarith
    | some u => exact mul_nonneg hα0 (div_nonneg (π.get u).w_nonneg (π.get u).t_nonneg)
  sum_one := by
    rw [Fintype.sum_option]
    dsimp only [profileWeightSum]
    rw [← Finset.mul_sum]; ring

/-- Prefix channel `K : DMC (Option (Fin π.length)) X`:
    `K(· | some u) = p_u = (1 - t_u) δ_{x0} + t_u r_u`, `K(· | none) = δ_{x0}`. -/
noncomputable def profileK {x0 : X} (π : Profile X x0) :
    DMC (Option (Fin π.length)) X where
  trans := fun
    | none, x => if x = x0 then 1 else 0
    | some u, x => ((π.get u).inputDist).pmf x
  nonneg := fun o x => by
    cases o with
    | none => dsimp only; split_ifs <;> linarith
    | some u => exact ((π.get u).inputDist).nonneg x
  sum_one := fun o => by
    cases o with
    | none => simp
    | some u => exact ((π.get u).inputDist).sum_one

lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℝ) :
    (l.map f).sum = ∑ i : Fin l.length, f (l.get i) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp [Fin.sum_univ_succ]

/-- Active-symbol marginal of `outDist (profileK π) (profilePU π α)`: `P_X(x) = α * b(π)_x` for `x ≠ x0`. -/
lemma profilePX_pmf_active {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1) (x : ActiveX x0) :
    (outDist (profileK π) (profilePU π hα0 hα1)).pmf x.1 = α * bVec π x := by
  simp only [outDist_pmf, Fintype.sum_option, profilePU, profileK, if_neg x.2, mul_zero, zero_add]
  have hget : ∀ u : Fin π.length,
      α * ((π.get u).w / (π.get u).t) * ((π.get u).inputDist).pmf x.1 =
      α * ((π.get u).w * (π.get u).r.pmf x) := by
    intro u
    have ht : 0 < (π.get u).t := (hπ (π.get u) (List.get_mem π u)).2
    have hpmf : ((π.get u).inputDist).pmf x.1 = (π.get u).t * (π.get u).r.pmf x := by
      dsimp only [ProfileEntry.inputDist, activeMix, mixDist, pointMass, embedActive]
      simp [x.2]
    rw [hpmf]
    field_simp [ht.ne']
  simp_rw [hget, ← Finset.mul_sum]
  congr 1
  dsimp only [bVec]
  exact (list_map_sum_eq_fin_sum π (fun e : ProfileEntry X x0 => e.w * e.r.pmf x)).symm

/-- Inactive-symbol marginal `P_X(x0) = 1 - α * ∑_{x ≠ x0} b(π)_x`. -/
lemma profilePX_pmf_x0 {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1) :
    (outDist (profileK π) (profilePU π hα0 hα1)).pmf x0 =
      1 - α * ∑ x : ActiveX x0, bVec π x := by
  have hsum := (outDist (profileK π) (profilePU π hα0 hα1)).sum_one
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)] at hsum
  have herase : (∑ x ∈ Finset.univ.erase x0, (outDist (profileK π) (profilePU π hα0 hα1)).pmf x) =
      α * ∑ x : ActiveX x0, bVec π x := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
      (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun x1 _ x2 _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => (profilePX_pmf_active π hπ hα0 hα1 x).symm)
  linarith

/-- Output distribution expansion:
    `P_Y(y) = W(y|x0) + α * ∑_{x ≠ x0} b(π)_x (W(y|x) - W(y|x0))`. -/
lemma profilePY_pmf {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (W : DMC X Y) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1) (y : Y) :
    (outDist W (outDist (profileK π) (profilePU π hα0 hα1))).pmf y =
      W.trans x0 y + α * ∑ x : ActiveX x0, bVec π x * (W.trans x.1 y - W.trans x0 y) := by
  rw [outDist_pmf]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
  rw [profilePX_pmf_x0 π hπ hα0 hα1]
  have herase : (∑ x ∈ Finset.univ.erase x0, (outDist (profileK π) (profilePU π hα0 hα1)).pmf x * W.trans x y) =
      α * ∑ x : ActiveX x0, bVec π x * W.trans x.1 y := by
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
      (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun x1 _ x2 _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by rw [profilePX_pmf_active π hπ hα0 hα1 x]; ring)
  rw [herase]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Second-order KL upper bound (eq. (18)):
    `D(P_Y ‖ W_0) ≤ (α^2 / 2) G_W(b(π)) + α^3 C` for all sufficiently small `α > 0`. -/
lemma profile_kl_upper {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (W : DMC X Y) (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) :
    ∃ C > 0, ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1),
      α * C ≤ 1 / 2 →
      klNats (outDist W (outDist (profileK π) (profilePU π hα0 hα1))) (dmcRow W x0) ≤
        α ^ 2 / 2 * GForm W x0 (bVec π) + α ^ 3 * C := by
  let Δ : Y → ℝ := fun y => ∑ x : ActiveX x0, bVec π x * (W.trans x.1 y - W.trans x0 y)
  let g : Y → ℝ := fun y => if W.trans x0 y ≤ 0 then 0 else Δ y / W.trans x0 y
  let M : ℝ := 1 + ∑ y : Y, |g y| + ∑ y : Y, W.trans x0 y * |g y| ^ 3
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ∑ y : Y, |g y| := Finset.sum_nonneg fun y _ => abs_nonneg _
    have h2 : 0 ≤ ∑ y : Y, W.trans x0 y * |g y| ^ 3 :=
      Finset.sum_nonneg fun y _ => mul_nonneg (W.nonneg _ _) (by positivity)
    dsimp only [M]; linarith
  refine ⟨M, hM_pos, fun α hα0 hα1 hαM => ?_⟩
  have hsum_Δ : (∑ y : Y, Δ y) = 0 := by
    dsimp only [Δ]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, W.sum_one, W.sum_one, sub_self, mul_zero]
  have hsum_qg : (∑ y : Y, W.trans x0 y * g y) = 0 := by
    rw [← hsum_Δ]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : W.trans x0 y ≤ 0
    · have hy0 : W.trans x0 y = 0 := le_antisymm hy (W.nonneg x0 y)
      simp only [g, if_pos hy, mul_zero]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      have hxy : W.trans x.1 y = 0 := hac x.1 y hy0
      rw [hxy, hy0, sub_self, mul_zero]
    · push Not at hy
      simp only [g, if_neg (not_le.mpr hy)]
      field_simp [hy.ne']
  have hsum_qg2 : (∑ y : Y, W.trans x0 y * (g y) ^ 2) = GForm W x0 (bVec π) := by
    unfold GForm
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : W.trans x0 y ≤ 0
    · simp [g, hy]
    · push Not at hy
      simp only [g, if_neg (not_le.mpr hy)]
      dsimp only [Δ]
      field_simp [hy.ne']
  set PY := outDist W (outDist (profileK π) (profilePU π hα0 hα1))
  rw [klNats_eq_sum]
  have hterm : ∀ y : Y,
      (if PY.pmf y ≤ 0 then 0 else PY.pmf y * Real.log (PY.pmf y / (dmcRow W x0).pmf y)) ≤
      W.trans x0 y * (α * g y + (α * g y) ^ 2 / 2 + |α * g y| ^ 3) := by
    intro y
    by_cases hy : W.trans x0 y ≤ 0
    · have hy0 : W.trans x0 y = 0 := le_antisymm hy (W.nonneg x0 y)
      have hpy0 : PY.pmf y = 0 := by
        rw [profilePY_pmf π hπ W hα0 hα1 y, hy0, zero_add]
        have : (∑ x : ActiveX x0, bVec π x * (W.trans x.1 y - 0)) = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [show W.trans x.1 y = 0 from hac x.1 y hy0]; ring
        rw [this, mul_zero]
      simp [hpy0, hy0]
    · push Not at hy
      have hpy_eq : PY.pmf y = W.trans x0 y * (1 + α * g y) := by
        rw [profilePY_pmf π hπ W hα0 hα1 y]
        simp only [g, if_neg (not_le.mpr hy)]
        dsimp only [Δ]
        field_simp [hy.ne']
      have hgy_le : |g y| ≤ M := by
        have h1 : |g y| ≤ ∑ y' : Y, |g y'| :=
          Finset.single_le_sum (fun y' _ => abs_nonneg (g y')) (Finset.mem_univ y)
        have h2 : 0 ≤ ∑ y' : Y, W.trans x0 y' * |g y'| ^ 3 :=
          Finset.sum_nonneg fun y' _ => mul_nonneg (W.nonneg _ _) (by positivity)
        dsimp only [M]; linarith
      have hu_le : |α * g y| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hα0]
        calc α * |g y| ≤ α * M := mul_le_mul_of_nonneg_left hgy_le hα0
          _ ≤ 1 / 2 := hαM
      have h1u_pos : 0 < 1 + α * g y := by
        have := (abs_le.mp hu_le).1; linarith
      have hpy_pos : 0 < PY.pmf y := by rw [hpy_eq]; exact mul_pos hy h1u_pos
      rw [if_neg (not_le.mpr hpy_pos), hpy_eq, dmcRow]
      have hdiv : W.trans x0 y * (1 + α * g y) / W.trans x0 y = 1 + α * g y := by
        field_simp [hy.ne']
      rw [hdiv, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hy.le
      have hlog := one_add_mul_log_sub_le hu_le
      linarith
  calc (∑ y : Y, if PY.pmf y ≤ 0 then 0 else PY.pmf y * Real.log (PY.pmf y / (dmcRow W x0).pmf y))
      ≤ ∑ y : Y, W.trans x0 y * (α * g y + (α * g y) ^ 2 / 2 + |α * g y| ^ 3) :=
        Finset.sum_le_sum fun y _ => hterm y
    _ = α * (∑ y : Y, W.trans x0 y * g y) +
        (α ^ 2 / 2) * (∑ y : Y, W.trans x0 y * (g y) ^ 2) +
        α ^ 3 * (∑ y : Y, W.trans x0 y * |g y| ^ 3) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul, abs_of_nonneg hα0]; ring
    _ ≤ α ^ 2 / 2 * GForm W x0 (bVec π) + α ^ 3 * M := by
        rw [hsum_qg, mul_zero, zero_add, hsum_qg2]
        have hM_ge : ∑ y : Y, W.trans x0 y * |g y| ^ 3 ≤ M := by
          have h1 : 0 ≤ ∑ y : Y, |g y| := Finset.sum_nonneg fun y _ => abs_nonneg _
          dsimp only [M]; linarith
        nlinarith [pow_nonneg hα0 3]

/-- Exact mutual information identity (eq. (16)):
    `I(U; Y) = α * B_W(π) - D(P_Y ‖ W_0)`. -/
lemma profile_mi_u {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (W : DMC X Y) (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1) :
    miNats ((dmcComp (profileK π) W).joint (profilePU π hα0 hα1)) =
      α * BFunc W x0 π -
        klNats (outDist W (outDist (profileK π) (profilePU π hα0 hα1))) (dmcRow W x0) := by
  rw [miNats_markov_eq_exp_divFunc_sub W x0 hac (profilePU π hα0 hα1) (profileK π)]
  congr 1
  rw [Fintype.sum_option]
  have hnone : divFunc W x0 (dmcRow (profileK π) none) = 0 := by
    have hrow : outDist W (dmcRow (profileK π) none) = dmcRow W x0 := by
      apply probDist_ext; intro y
      simp only [outDist_pmf, dmcRow, profileK]
      rw [Finset.sum_eq_single x0]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [divFunc, hrow, klNats_self]
  rw [hnone, mul_zero, zero_add]
  have hsome : ∀ u : Fin π.length,
      (profilePU π hα0 hα1).pmf (some u) * divFunc W x0 (dmcRow (profileK π) (some u)) =
      α * ((π.get u).w * divRatio W x0 (π.get u).t (π.get u).t_nonneg (π.get u).t_le_one (π.get u).r) := by
    intro u
    have ht : 0 < (π.get u).t := (hπ (π.get u) (List.get_mem π u)).2
    have hrow : dmcRow (profileK π) (some u) = (π.get u).inputDist := by
      apply probDist_ext; intro x; rfl
    rw [hrow]
    simp only [profilePU, divRatio, if_neg ht.ne', ProfileEntry.inputDist]
    field_simp [ht.ne']
  simp_rw [hsome, ← Finset.mul_sum]
  congr 1
  dsimp only [BFunc]
  exact (list_map_sum_eq_fin_sum π (fun e : ProfileEntry X x0 => e.w * divRatio W x0 e.t e.t_nonneg e.t_le_one e.r)).symm

/-- Exact mutual information identity (eq. (17b)):
    `I(X; Y) = α * (∑_{x ≠ x0} b(π)_x d_W(x)) - D(P_Y ‖ W_0)`. -/
lemma profile_mi_x {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (W : DMC X Y) (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1) :
    miNats (W.joint (outDist (profileK π) (profilePU π hα0 hα1))) =
      α * (∑ x : ActiveX x0, bVec π x * klNats (dmcRow W x.1) (dmcRow W x0)) -
        klNats (outDist W (outDist (profileK π) (profilePU π hα0 hα1))) (dmcRow W x0) := by
  rw [miNats_eq_dot_sub_divFunc W x0 hac]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
  have hd0 : dFunc W x0 x0 = 0 := klNats_self (dmcRow W x0)
  rw [hd0, mul_zero, zero_add]
  rw [Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
    (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
    (fun x1 _ x2 _ h => Subtype.ext h)
    (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
    (fun x _ => by unfold dFunc; rw [profilePX_pmf_active π hπ hα0 hα1 x]; ring)

/-- Exact conditional mutual information identity (eq. (17a)):
    `E[condInfoDens K W1 u x y] = α * (A(π) - B_1(π))`. -/
lemma profile_cond_mi {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (W1 : DMC X Y1) (hac : ∀ x, AbsCont (dmcRow W1 x) (dmcRow W1 x0))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1) :
    (∑ u : Option (Fin π.length), ∑ x : X, ∑ y : Y1,
      (profilePU π hα0 hα1).pmf u * (profileK π).trans u x * W1.trans x y *
        condInfoDens (profileK π) W1 u x y) =
    α * (AFunc W1 x0 π - BFunc W1 x0 π) := by
  have hsum_eq : (∑ u : Option (Fin π.length), ∑ x : X, ∑ y : Y1,
      (profilePU π hα0 hα1).pmf u * (profileK π).trans u x * W1.trans x y *
        condInfoDens (profileK π) W1 u x y) =
      ∑ p : Option (Fin π.length) × X × Y1,
        (tripleJoint (profilePU π hα0 hα1) (profileK π) W1).pmf p *
          condInfoDens (profileK π) W1 p.1 p.2.1 p.2.2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsum_eq, mean_condInfoDens_eq (profilePU π hα0 hα1) (profileK π) W1]
  have hterm : ∀ u : Option (Fin π.length),
      (profilePU π hα0 hα1).pmf u * miNats (W1.joint (dmcRow (profileK π) u)) =
      (profilePU π hα0 hα1).pmf u * (∑ x : X, (profileK π).trans u x * dFunc W1 x0 x) -
      (profilePU π hα0 hα1).pmf u * divFunc W1 x0 (dmcRow (profileK π) u) := fun u => by
    rw [miNats_eq_dot_sub_divFunc W1 x0 hac (dmcRow (profileK π) u), mul_sub]
    rfl
  simp_rw [hterm, Finset.sum_sub_distrib]
  have h1 : (∑ u : Option (Fin π.length), (profilePU π hα0 hα1).pmf u * ∑ x : X, (profileK π).trans u x * dFunc W1 x0 x) =
      α * AFunc W1 x0 π := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ x : X, (∑ u : Option (Fin π.length), (profilePU π hα0 hα1).pmf u * ((profileK π).trans u x * dFunc W1 x0 x)) =
        (outDist (profileK π) (profilePU π hα0 hα1)).pmf x * dFunc W1 x0 x := fun x => by
      simp only [outDist_pmf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by ring
    simp_rw [h2]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
    have hd0 : dFunc W1 x0 x0 = 0 := klNats_self (dmcRow W1 x0)
    rw [hd0, mul_zero, zero_add]
    unfold AFunc
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
      (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
      (fun x1 _ x2 _ h => Subtype.ext h)
      (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by unfold dFunc; rw [profilePX_pmf_active π hπ hα0 hα1 x]; ring)
  have h2 : (∑ u : Option (Fin π.length), (profilePU π hα0 hα1).pmf u * divFunc W1 x0 (dmcRow (profileK π) u)) =
      α * BFunc W1 x0 π := by
    have hmi := profile_mi_u π hπ W1 hac hα0 hα1
    rw [miNats_markov_eq_exp_divFunc_sub W1 x0 hac (profilePU π hα0 hα1) (profileK π)] at hmi
    unfold divFunc at hmi ⊢
    linarith
  rw [h1, h2]; ring

/-! ## Uniform Bernstein `(M_0, C_1)` Bounds for Information Densities -/

/-- Uniform bound and `O(α)` variance bound for `infoDens (profilePU π α) (dmcComp (profileK π) W)`. -/
lemma profile_infoDens_u_bounds {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (W : DMC X Y) (hac : ∀ x, AbsCont (dmcRow W x) (dmcRow W x0)) :
    ∃ M0 > 0, ∃ C1 > 0, ∃ α0 > 0,
      ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1), α ≤ α0 →
        let PU := profilePU π hα0 hα1
        let V := dmcComp (profileK π) W
        let Pjoint := V.joint PU
        (∀ p : Option (Fin π.length) × Y, 0 < Pjoint.pmf p → |infoDens PU V p.1 p.2| ≤ M0) ∧
        (∑ p : Option (Fin π.length) × Y, Pjoint.pmf p *
          (infoDens PU V p.1 p.2 - ∑ q, Pjoint.pmf q * infoDens PU V q.1 q.2) ^ 2) ≤ C1 * α := by
  let V := dmcComp (profileK π) W
  let Δ : Y → ℝ := fun y => ∑ x : ActiveX x0, bVec π x * (W.trans x.1 y - W.trans x0 y)
  let g : Y → ℝ := fun y => if W.trans x0 y ≤ 0 then 0 else Δ y / W.trans x0 y
  let Gmax : ℝ := 1 + ∑ y : Y, |g y|
  have hGmax_pos : 0 < Gmax := by
    have : 0 ≤ ∑ y : Y, |g y| := Finset.sum_nonneg fun y _ => abs_nonneg _
    dsimp only [Gmax]; linarith
  -- Uniform bound on `|log (V(y | some u) / W(y | x0))|` over positive entries
  let Mbase : ℝ := 1 + Real.log 2 +
    ∑ u : Fin π.length, ∑ y : Y,
      if 0 < V.trans (some u) y ∧ 0 < W.trans x0 y then
        |Real.log (V.trans (some u) y / W.trans x0 y)|
      else 0
  have hMbase_pos : 0 < Mbase := by
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ ∑ u : Fin π.length, ∑ y : Y,
        if 0 < V.trans (some u) y ∧ 0 < W.trans x0 y then
          |Real.log (V.trans (some u) y / W.trans x0 y)|
        else 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    dsimp only [Mbase]; linarith
  let M0 : ℝ := Mbase + 1
  have hM0_pos : 0 < M0 := by linarith
  let C1 : ℝ := 4 * Gmax ^ 2 + M0 ^ 2 * profileWeightSum π + 1
  have hC1_pos : 0 < C1 := by
    have h1 : 0 ≤ M0 ^ 2 * profileWeightSum π := mul_nonneg (sq_nonneg _) (profileWeightSum_nonneg π)
    dsimp only [C1]; positivity
  let α0 : ℝ := 1 / (2 * Gmax)
  have hα0_pos : 0 < α0 := by positivity
  refine ⟨M0, hM0_pos, C1, hC1_pos, α0, hα0_pos, fun α hα0 hα1 hαle => ?_⟩
  intro PU V' Pjoint
  have hVeq : V' = V := rfl
  have hPY_eq : ∀ y : Y, (outDist V PU).pmf y = (outDist W (outDist (profileK π) PU)).pmf y := fun y => by
    simp only [outDist_pmf, V, dmcComp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hratio : ∀ y : Y, 0 < W.trans x0 y →
      (outDist V PU).pmf y = W.trans x0 y * (1 + α * g y) ∧ |α * g y| ≤ 1 / 2 := by
    intro y hy
    have h1 : (outDist V PU).pmf y = W.trans x0 y * (1 + α * g y) := by
      rw [hPY_eq y, profilePY_pmf π hπ W hα0 hα1 y]
      simp only [g, if_neg (not_le.mpr hy)]
      dsimp only [Δ]
      field_simp [hy.ne']
    have h2 : |α * g y| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hα0]
      have hgy : |g y| ≤ Gmax := by
        have := Finset.single_le_sum (fun y' _ => abs_nonneg (g y')) (Finset.mem_univ y)
        dsimp only [Gmax]; linarith
      calc α * |g y| ≤ α0 * Gmax := mul_le_mul hαle hgy (abs_nonneg _) hα0_pos.le
        _ = 1 / 2 := by dsimp only [α0]; field_simp [hGmax_pos.ne']
    exact ⟨h1, h2⟩
  -- Pointwise bound on `|infoDens PU V u y|`
  have hnone_bound : ∀ y : Y, 0 < V.trans none y → |infoDens PU V none y| ≤ 2 * Gmax * α := by
    intro y hy
    have hVnone : V.trans none y = W.trans x0 y := by
      simp only [V, dmcComp, profileK]
      rw [Finset.sum_eq_single x0]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hVnone] at hy
    obtain ⟨hpy, hu⟩ := hratio y hy
    have h1u_pos : 0 < 1 + α * g y := by have := (abs_le.mp hu).1; linarith
    have hpy_pos : 0 < (outDist V PU).pmf y := by rw [hpy]; exact mul_pos hy h1u_pos
    unfold infoDens
    rw [hVnone, if_neg (not_or.mpr ⟨not_le.mpr hy, not_le.mpr hpy_pos⟩), hpy]
    have hdiv : W.trans x0 y / (W.trans x0 y * (1 + α * g y)) = (1 + α * g y)⁻¹ := by
      field_simp [hy.ne', h1u_pos.ne']
    rw [hdiv, Real.log_inv, abs_neg]
    have hlog := abs_log_one_add_le hu
    rw [abs_mul, abs_of_nonneg hα0] at hlog
    have hgy : |g y| ≤ Gmax := by
      have := Finset.single_le_sum (fun y' _ => abs_nonneg (g y')) (Finset.mem_univ y)
      dsimp only [Gmax]; linarith
    nlinarith
  have hsome_bound : ∀ (u : Fin π.length) (y : Y), 0 < V.trans (some u) y → |infoDens PU V (some u) y| ≤ M0 := by
    intro u y hy
    have hW0_pos : 0 < W.trans x0 y := by
      by_contra h; push Not at h
      have h0 : W.trans x0 y = 0 := le_antisymm h (W.nonneg x0 y)
      have hV0 : V.trans (some u) y = 0 := by
        simp only [V, dmcComp]
        exact Finset.sum_eq_zero fun x _ => by rw [show W.trans x y = 0 from hac x y h0, mul_zero]
      linarith
    obtain ⟨hpy, hu⟩ := hratio y hW0_pos
    have h1u_pos : 0 < 1 + α * g y := by have := (abs_le.mp hu).1; linarith
    have hpy_pos : 0 < (outDist V PU).pmf y := by rw [hpy]; exact mul_pos hW0_pos h1u_pos
    unfold infoDens
    rw [if_neg (not_or.mpr ⟨not_le.mpr hy, not_le.mpr hpy_pos⟩), hpy]
    have hsplit : Real.log (V.trans (some u) y / (W.trans x0 y * (1 + α * g y))) =
        Real.log (V.trans (some u) y / W.trans x0 y) - Real.log (1 + α * g y) := by
      rw [← Real.log_div (div_pos hy hW0_pos).ne' h1u_pos.ne']
      congr 1; field_simp [hW0_pos.ne', h1u_pos.ne']
    rw [hsplit]
    have h1 : |Real.log (V.trans (some u) y / W.trans x0 y)| ≤ Mbase := by
      have hinner : |Real.log (V.trans (some u) y / W.trans x0 y)| ≤
          ∑ u' : Fin π.length, ∑ y' : Y,
            if 0 < V.trans (some u') y' ∧ 0 < W.trans x0 y' then
              |Real.log (V.trans (some u') y' / W.trans x0 y')|
            else 0 := by
        calc |Real.log (V.trans (some u) y / W.trans x0 y)|
            = (if 0 < V.trans (some u) y ∧ 0 < W.trans x0 y then
                |Real.log (V.trans (some u) y / W.trans x0 y)| else 0) := by rw [if_pos ⟨hy, hW0_pos⟩]
          _ ≤ ∑ y' : Y, if 0 < V.trans (some u) y' ∧ 0 < W.trans x0 y' then
                |Real.log (V.trans (some u) y' / W.trans x0 y')| else 0 :=
              Finset.single_le_sum (f := fun y' : Y => if 0 < V.trans (some u) y' ∧ 0 < W.trans x0 y' then
                |Real.log (V.trans (some u) y' / W.trans x0 y')| else 0)
                (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ y)
          _ ≤ _ := Finset.single_le_sum (f := fun u' : Fin π.length => ∑ y' : Y,
                if 0 < V.trans (some u') y' ∧ 0 < W.trans x0 y' then
                  |Real.log (V.trans (some u') y' / W.trans x0 y')| else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ u)
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      dsimp only [Mbase]; linarith
    have h2 : |Real.log (1 + α * g y)| ≤ 1 := by
      have := abs_log_one_add_le hu; linarith
    calc |Real.log (V.trans (some u) y / W.trans x0 y) - Real.log (1 + α * g y)|
        ≤ |Real.log (V.trans (some u) y / W.trans x0 y)| + |Real.log (1 + α * g y)| := abs_sub _ _
      _ ≤ Mbase + 1 := by linarith
  constructor
  · rintro ⟨o, y⟩ hp
    have hVy : 0 < V.trans o y := by
      by_contra h; push Not at h
      have h0 : V.trans o y = 0 := le_antisymm h (V.nonneg o y)
      simp [Pjoint, DMC.joint, hVeq, h0] at hp
    cases o with
    | none =>
      have h1 := hnone_bound y hVy
      have h2 : 2 * Gmax * α ≤ 1 := by
        calc 2 * Gmax * α ≤ 2 * Gmax * α0 := by nlinarith [hGmax_pos]
          _ = 1 := by dsimp only [α0]; field_simp [hGmax_pos.ne']
      linarith [hMbase_pos]
    | some u => exact hsome_bound u y hVy
  · -- Variance ≤ second moment ≤ (2 Gmax α)^2 + M0^2 * α * profileWeightSum π ≤ C1 * α
    set μ := ∑ q : Option (Fin π.length) × Y, Pjoint.pmf q * infoDens PU V q.1 q.2
    have hvar_le : (∑ p : Option (Fin π.length) × Y, Pjoint.pmf p * (infoDens PU V p.1 p.2 - μ) ^ 2) ≤
        ∑ p : Option (Fin π.length) × Y, Pjoint.pmf p * (infoDens PU V p.1 p.2) ^ 2 := by
      have hexp : (∑ p : Option (Fin π.length) × Y, Pjoint.pmf p * (infoDens PU V p.1 p.2 - μ) ^ 2) =
          (∑ p : Option (Fin π.length) × Y, Pjoint.pmf p * (infoDens PU V p.1 p.2) ^ 2) - μ ^ 2 := by
        have h1 : ∀ p : Option (Fin π.length) × Y,
            Pjoint.pmf p * (infoDens PU V p.1 p.2 - μ) ^ 2 =
            Pjoint.pmf p * (infoDens PU V p.1 p.2) ^ 2 - 2 * μ * (Pjoint.pmf p * infoDens PU V p.1 p.2) +
              Pjoint.pmf p * μ ^ 2 := fun p => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Pjoint.sum_one]
        dsimp only [μ]; ring
      rw [hexp]; nlinarith [sq_nonneg μ]
    refine hvar_le.trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    have hnone_sq : (∑ y : Y, Pjoint.pmf (none, y) * (infoDens PU V none y) ^ 2) ≤ 4 * Gmax ^ 2 * α ^ 2 := by
      calc (∑ y : Y, Pjoint.pmf (none, y) * (infoDens PU V none y) ^ 2)
          ≤ ∑ y : Y, Pjoint.pmf (none, y) * (2 * Gmax * α) ^ 2 := by
            refine Finset.sum_le_sum fun y _ => ?_
            by_cases hy : V.trans none y ≤ 0
            · have h0 : V.trans none y = 0 := le_antisymm hy (V.nonneg _ _)
              simp [Pjoint, DMC.joint, hVeq, h0]
            · push Not at hy
              apply mul_le_mul_of_nonneg_left _ (Pjoint.nonneg _)
              have hb := hnone_bound y hy
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (infoDens PU V none y)]) hb
        _ = (∑ y : Y, PU.pmf none * V.trans none y) * (2 * Gmax * α) ^ 2 := by
            rw [← Finset.sum_mul]; rfl
        _ ≤ 1 * (2 * Gmax * α) ^ 2 := by
            rw [← Finset.mul_sum, V.sum_one, mul_one]
            have hle1 : PU.pmf none ≤ 1 := by
              have := profileWeightSum_nonneg π
              simp only [PU, profilePU]; nlinarith
            nlinarith [sq_nonneg (2 * Gmax * α)]
        _ = 4 * Gmax ^ 2 * α ^ 2 := by ring
    have hsome_sq : (∑ u : Fin π.length, ∑ y : Y, Pjoint.pmf (some u, y) * (infoDens PU V (some u) y) ^ 2) ≤
        M0 ^ 2 * profileWeightSum π * α := by
      calc (∑ u : Fin π.length, ∑ y : Y, Pjoint.pmf (some u, y) * (infoDens PU V (some u) y) ^ 2)
          ≤ ∑ u : Fin π.length, ∑ y : Y, Pjoint.pmf (some u, y) * M0 ^ 2 := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => ?_
            by_cases hy : V.trans (some u) y ≤ 0
            · have h0 : V.trans (some u) y = 0 := le_antisymm hy (V.nonneg _ _)
              simp [Pjoint, DMC.joint, hVeq, h0]
            · push Not at hy
              apply mul_le_mul_of_nonneg_left _ (Pjoint.nonneg _)
              have hb := hsome_bound u y hy
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (infoDens PU V (some u) y)]) hb
        _ = (∑ u : Fin π.length, PU.pmf (some u)) * M0 ^ 2 := by
            simp_rw [← Finset.sum_mul]
            have h1 : ∀ u : Fin π.length, (∑ y : Y, Pjoint.pmf (some u, y)) = PU.pmf (some u) := fun u => by
              change (∑ y : Y, PU.pmf (some u) * V.trans (some u) y) = PU.pmf (some u)
              rw [← Finset.mul_sum, V.sum_one, mul_one]
            simp_rw [h1]
        _ = M0 ^ 2 * profileWeightSum π * α := by
            simp only [PU, profilePU, profileWeightSum, ← Finset.mul_sum]; ring
    have hα_le1 : α ≤ 1 := by
      have : α0 ≤ 1 := by
        dsimp only [α0]; rw [div_le_one (by positivity)]
        have hG1 : 1 ≤ Gmax := by dsimp only [Gmax]; linarith [Finset.sum_nonneg (s := Finset.univ) fun y' (_ : y' ∈ Finset.univ) => abs_nonneg (g y')]
        linarith
      linarith
    have hα_sq : α ^ 2 ≤ α := by nlinarith
    have hα_sq : α ^ 2 ≤ α := by nlinarith
    have hG_sq : 4 * Gmax ^ 2 * α ^ 2 ≤ 4 * Gmax ^ 2 * α := by nlinarith [sq_nonneg Gmax]
    dsimp only [C1]
    nlinarith

/-- Uniform bound and `O(α)` variance bound for `infoDens PX WZ` (at the warden). -/
lemma profile_infoDens_x_bounds {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (WZ : DMC X Z) (hac : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0)) :
    ∃ M0 > 0, ∃ C1 > 0, ∃ α0 > 0,
      ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1), α ≤ α0 →
        let PX := outDist (profileK π) (profilePU π hα0 hα1)
        let Pjoint := WZ.joint PX
        (∀ p : X × Z, 0 < Pjoint.pmf p → |infoDens PX WZ p.1 p.2| ≤ M0) ∧
        (∑ p : X × Z, Pjoint.pmf p *
          (infoDens PX WZ p.1 p.2 - ∑ q, Pjoint.pmf q * infoDens PX WZ q.1 q.2) ^ 2) ≤ C1 * α := by
  let Δ : Z → ℝ := fun z => ∑ x : ActiveX x0, bVec π x * (WZ.trans x.1 z - WZ.trans x0 z)
  let g : Z → ℝ := fun z => if WZ.trans x0 z ≤ 0 then 0 else Δ z / WZ.trans x0 z
  let Gmax : ℝ := 1 + ∑ z : Z, |g z|
  have hGmax_pos : 0 < Gmax := by
    have : 0 ≤ ∑ z : Z, |g z| := Finset.sum_nonneg fun z _ => abs_nonneg _
    dsimp only [Gmax]; linarith
  let Mbase : ℝ := 1 + Real.log 2 +
    ∑ x : X, ∑ z : Z,
      if 0 < WZ.trans x z ∧ 0 < WZ.trans x0 z then
        |Real.log (WZ.trans x z / WZ.trans x0 z)|
      else 0
  have hMbase_pos : 0 < Mbase := by
    have h1 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h2 : 0 ≤ ∑ x : X, ∑ z : Z,
        if 0 < WZ.trans x z ∧ 0 < WZ.trans x0 z then
          |Real.log (WZ.trans x z / WZ.trans x0 z)|
        else 0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    dsimp only [Mbase]; linarith
  let M0 : ℝ := Mbase + 1
  have hM0_pos : 0 < M0 := by linarith
  let Bsum : ℝ := ∑ x : ActiveX x0, bVec π x
  have hBsum_nn : 0 ≤ Bsum := Finset.sum_nonneg fun x _ => bVec_nonneg π x
  let C1 : ℝ := 4 * Gmax ^ 2 + M0 ^ 2 * Bsum + 1
  have hC1_pos : 0 < C1 := by dsimp only [C1]; positivity
  let α0 : ℝ := 1 / (2 * Gmax)
  have hα0_pos : 0 < α0 := by positivity
  refine ⟨M0, hM0_pos, C1, hC1_pos, α0, hα0_pos, fun α hα0 hα1 hαle => ?_⟩
  intro PX Pjoint
  have hratio : ∀ z : Z, 0 < WZ.trans x0 z →
      (outDist WZ PX).pmf z = WZ.trans x0 z * (1 + α * g z) ∧ |α * g z| ≤ 1 / 2 := by
    intro z hz
    have h1 : (outDist WZ PX).pmf z = WZ.trans x0 z * (1 + α * g z) := by
      rw [profilePY_pmf π hπ WZ hα0 hα1 z]
      simp only [g, if_neg (not_le.mpr hz)]
      dsimp only [Δ]
      field_simp [hz.ne']
    have h2 : |α * g z| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hα0]
      have hgz : |g z| ≤ Gmax := by
        have := Finset.single_le_sum (fun z' _ => abs_nonneg (g z')) (Finset.mem_univ z)
        dsimp only [Gmax]; linarith
      calc α * |g z| ≤ α0 * Gmax := mul_le_mul hαle hgz (abs_nonneg _) hα0_pos.le
        _ = 1 / 2 := by dsimp only [α0]; field_simp [hGmax_pos.ne']
    exact ⟨h1, h2⟩
  have hx0_bound : ∀ z : Z, 0 < WZ.trans x0 z → |infoDens PX WZ x0 z| ≤ 2 * Gmax * α := by
    intro z hz
    obtain ⟨hpz, hu⟩ := hratio z hz
    have h1u_pos : 0 < 1 + α * g z := by have := (abs_le.mp hu).1; linarith
    have hpz_pos : 0 < (outDist WZ PX).pmf z := by rw [hpz]; exact mul_pos hz h1u_pos
    unfold infoDens
    rw [if_neg (not_or.mpr ⟨not_le.mpr hz, not_le.mpr hpz_pos⟩), hpz]
    have hdiv : WZ.trans x0 z / (WZ.trans x0 z * (1 + α * g z)) = (1 + α * g z)⁻¹ := by
      field_simp [hz.ne', h1u_pos.ne']
    rw [hdiv, Real.log_inv, abs_neg]
    have hlog := abs_log_one_add_le hu
    rw [abs_mul, abs_of_nonneg hα0] at hlog
    have hgz : |g z| ≤ Gmax := by
      have := Finset.single_le_sum (fun z' _ => abs_nonneg (g z')) (Finset.mem_univ z)
      dsimp only [Gmax]; linarith
    nlinarith
  have hx_bound : ∀ (x : X) (z : Z), 0 < WZ.trans x z → |infoDens PX WZ x z| ≤ M0 := by
    intro x z hz
    have hW0_pos : 0 < WZ.trans x0 z := by
      by_contra h; push Not at h
      have h0 : WZ.trans x0 z = 0 := le_antisymm h (WZ.nonneg x0 z)
      have hxz0 : WZ.trans x z = 0 := hac x z h0
      linarith
    obtain ⟨hpz, hu⟩ := hratio z hW0_pos
    have h1u_pos : 0 < 1 + α * g z := by have := (abs_le.mp hu).1; linarith
    have hpz_pos : 0 < (outDist WZ PX).pmf z := by rw [hpz]; exact mul_pos hW0_pos h1u_pos
    unfold infoDens
    rw [if_neg (not_or.mpr ⟨not_le.mpr hz, not_le.mpr hpz_pos⟩), hpz]
    have hsplit : Real.log (WZ.trans x z / (WZ.trans x0 z * (1 + α * g z))) =
        Real.log (WZ.trans x z / WZ.trans x0 z) - Real.log (1 + α * g z) := by
      rw [← Real.log_div (div_pos hz hW0_pos).ne' h1u_pos.ne']
      congr 1; field_simp [hW0_pos.ne', h1u_pos.ne']
    rw [hsplit]
    have h1 : |Real.log (WZ.trans x z / WZ.trans x0 z)| ≤ Mbase := by
      have hinner : |Real.log (WZ.trans x z / WZ.trans x0 z)| ≤
          ∑ x' : X, ∑ z' : Z,
            if 0 < WZ.trans x' z' ∧ 0 < WZ.trans x0 z' then
              |Real.log (WZ.trans x' z' / WZ.trans x0 z')|
            else 0 := by
        calc |Real.log (WZ.trans x z / WZ.trans x0 z)|
            = (if 0 < WZ.trans x z ∧ 0 < WZ.trans x0 z then
                |Real.log (WZ.trans x z / WZ.trans x0 z)| else 0) := by rw [if_pos ⟨hz, hW0_pos⟩]
          _ ≤ ∑ z' : Z, if 0 < WZ.trans x z' ∧ 0 < WZ.trans x0 z' then
                |Real.log (WZ.trans x z' / WZ.trans x0 z')| else 0 :=
              Finset.single_le_sum (f := fun z' : Z => if 0 < WZ.trans x z' ∧ 0 < WZ.trans x0 z' then
                |Real.log (WZ.trans x z' / WZ.trans x0 z')| else 0)
                (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ z)
          _ ≤ _ := Finset.single_le_sum (f := fun x' : X => ∑ z' : Z,
                if 0 < WZ.trans x' z' ∧ 0 < WZ.trans x0 z' then
                  |Real.log (WZ.trans x' z' / WZ.trans x0 z')| else 0)
                (fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ x)
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      dsimp only [Mbase]; linarith
    have h2 : |Real.log (1 + α * g z)| ≤ 1 := by have := abs_log_one_add_le hu; linarith
    calc |Real.log (WZ.trans x z / WZ.trans x0 z) - Real.log (1 + α * g z)|
        ≤ |Real.log (WZ.trans x z / WZ.trans x0 z)| + |Real.log (1 + α * g z)| := abs_sub _ _
      _ ≤ Mbase + 1 := by linarith
  constructor
  · rintro ⟨x, z⟩ hp
    have hWz : 0 < WZ.trans x z := by
      by_contra h; push Not at h
      have h0 : WZ.trans x z = 0 := le_antisymm h (WZ.nonneg x z)
      simp [Pjoint, DMC.joint, h0] at hp
    exact hx_bound x z hWz
  · set μ := ∑ q : X × Z, Pjoint.pmf q * infoDens PX WZ q.1 q.2
    have hvar_le : (∑ p : X × Z, Pjoint.pmf p * (infoDens PX WZ p.1 p.2 - μ) ^ 2) ≤
        ∑ p : X × Z, Pjoint.pmf p * (infoDens PX WZ p.1 p.2) ^ 2 := by
      have hexp : (∑ p : X × Z, Pjoint.pmf p * (infoDens PX WZ p.1 p.2 - μ) ^ 2) =
          (∑ p : X × Z, Pjoint.pmf p * (infoDens PX WZ p.1 p.2) ^ 2) - μ ^ 2 := by
        have h1 : ∀ p : X × Z, Pjoint.pmf p * (infoDens PX WZ p.1 p.2 - μ) ^ 2 =
            Pjoint.pmf p * (infoDens PX WZ p.1 p.2) ^ 2 - 2 * μ * (Pjoint.pmf p * infoDens PX WZ p.1 p.2) +
              Pjoint.pmf p * μ ^ 2 := fun p => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Pjoint.sum_one]
        dsimp only [μ]; ring
      rw [hexp]; nlinarith [sq_nonneg μ]
    refine hvar_le.trans ?_
    rw [Fintype.sum_prod_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x0)]
    have hx0_sq : (∑ z : Z, Pjoint.pmf (x0, z) * (infoDens PX WZ x0 z) ^ 2) ≤ 4 * Gmax ^ 2 * α ^ 2 := by
      calc (∑ z : Z, Pjoint.pmf (x0, z) * (infoDens PX WZ x0 z) ^ 2)
          ≤ ∑ z : Z, Pjoint.pmf (x0, z) * (2 * Gmax * α) ^ 2 := by
            refine Finset.sum_le_sum fun z _ => ?_
            by_cases hz : WZ.trans x0 z ≤ 0
            · have h0 : WZ.trans x0 z = 0 := le_antisymm hz (WZ.nonneg _ _)
              simp [Pjoint, DMC.joint, h0]
            · push Not at hz
              apply mul_le_mul_of_nonneg_left _ (Pjoint.nonneg _)
              have hb := hx0_bound z hz
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (infoDens PX WZ x0 z)]) hb
        _ = (∑ z : Z, PX.pmf x0 * WZ.trans x0 z) * (2 * Gmax * α) ^ 2 := by rw [← Finset.sum_mul]; rfl
        _ ≤ 1 * (2 * Gmax * α) ^ 2 := by
            rw [← Finset.mul_sum, WZ.sum_one, mul_one]
            have hle1 : PX.pmf x0 ≤ 1 := by
              rw [profilePX_pmf_x0 π hπ hα0 hα1]; nlinarith
            nlinarith [sq_nonneg (2 * Gmax * α)]
        _ = 4 * Gmax ^ 2 * α ^ 2 := by ring
    have hact_sq : (∑ x ∈ Finset.univ.erase x0, ∑ z : Z, Pjoint.pmf (x, z) * (infoDens PX WZ x z) ^ 2) ≤
        M0 ^ 2 * Bsum * α := by
      calc (∑ x ∈ Finset.univ.erase x0, ∑ z : Z, Pjoint.pmf (x, z) * (infoDens PX WZ x z) ^ 2)
          ≤ ∑ x ∈ Finset.univ.erase x0, ∑ z : Z, Pjoint.pmf (x, z) * M0 ^ 2 := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => ?_
            by_cases hz : WZ.trans x z ≤ 0
            · have h0 : WZ.trans x z = 0 := le_antisymm hz (WZ.nonneg _ _)
              simp [Pjoint, DMC.joint, h0]
            · push Not at hz
              apply mul_le_mul_of_nonneg_left _ (Pjoint.nonneg _)
              have hb := hx_bound x z hz
              rw [← sq_abs]
              exact sq_le_sq' (by linarith [abs_nonneg (infoDens PX WZ x z)]) hb
        _ = (∑ x ∈ Finset.univ.erase x0, PX.pmf x) * M0 ^ 2 := by
            simp_rw [← Finset.sum_mul]
            have h1 : ∀ x : X, (∑ z : Z, Pjoint.pmf (x, z)) = PX.pmf x := fun x => by
              change (∑ z : Z, PX.pmf x * WZ.trans x z) = PX.pmf x
              rw [← Finset.mul_sum, WZ.sum_one, mul_one]
            simp_rw [h1]
        _ = M0 ^ 2 * Bsum * α := by
            have hsum : (∑ x ∈ Finset.univ.erase x0, PX.pmf x) = α * Bsum := by
              dsimp only [Bsum]; rw [Finset.mul_sum]; symm
              refine Finset.sum_bij (fun (x : ActiveX x0) _ => x.1)
                (fun x _ => Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩)
                (fun x1 _ x2 _ h => Subtype.ext h)
                (fun x hx => ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
                (fun x _ => (profilePX_pmf_active π hπ hα0 hα1 x).symm)
            rw [hsum]; ring
    have hα_le1 : α ≤ 1 := by
      have : α0 ≤ 1 := by
        dsimp only [α0]; rw [div_le_one (by positivity)]
        have hG1 : 1 ≤ Gmax := by dsimp only [Gmax]; linarith [Finset.sum_nonneg (s := Finset.univ) fun y' (_ : y' ∈ Finset.univ) => abs_nonneg (g y')]
        linarith
      linarith
    have hα_sq : α ^ 2 ≤ α := by nlinarith
    have hG_sq : 4 * Gmax ^ 2 * α ^ 2 ≤ 4 * Gmax ^ 2 * α := by nlinarith [sq_nonneg Gmax]
    dsimp only [C1]
    nlinarith

set_option maxHeartbeats 400000 in
/-- Uniform bound and `O(α)` variance bound for `condInfoDens (profileK π) W1`. -/
lemma profile_condInfoDens_bounds {x0 : X} (π : Profile X x0) (W1 : DMC X Y1) :
    ∃ M0 > 0, ∃ C1 > 0,
      ∀ (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α * profileWeightSum π ≤ 1),
        let PU := profilePU π hα0 hα1
        let K := profileK π
        let Ptriple : ProbDist (Option (Fin π.length) × X × Y1) :=
          { pmf := fun p => PU.pmf p.1 * K.trans p.1 p.2.1 * W1.trans p.2.1 p.2.2
            nonneg := fun p => mul_nonneg (mul_nonneg (PU.nonneg _) (K.nonneg _ _)) (W1.nonneg _ _)
            sum_one := by
              rw [Fintype.sum_prod_type]
              simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, W1.sum_one, mul_one,
                K.sum_one, mul_one, PU.sum_one] }
        (∀ p : Option (Fin π.length) × X × Y1, 0 < Ptriple.pmf p →
          |condInfoDens K W1 p.1 p.2.1 p.2.2| ≤ M0) ∧
        (∑ p : Option (Fin π.length) × X × Y1, Ptriple.pmf p *
          (condInfoDens K W1 p.1 p.2.1 p.2.2 -
            ∑ q, Ptriple.pmf q * condInfoDens K W1 q.1 q.2.1 q.2.2) ^ 2) ≤ C1 * α := by
  let K := profileK π
  let M0 : ℝ := 1 + ∑ o : Option (Fin π.length), ∑ x : X, ∑ y : Y1, |condInfoDens K W1 o x y|
  have hM0_pos : 0 < M0 := by
    have : 0 ≤ ∑ o : Option (Fin π.length), ∑ x : X, ∑ y : Y1, |condInfoDens K W1 o x y| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [M0]; linarith
  let C1 : ℝ := M0 ^ 2 * profileWeightSum π + 1
  have hC1_pos : 0 < C1 := by
    have := profileWeightSum_nonneg π
    dsimp only [C1]; positivity
  refine ⟨M0, hM0_pos, C1, hC1_pos, fun α hα0 hα1 => ?_⟩
  intro PU K' Ptriple
  have hKeq : K' = K := rfl
  have hbound : ∀ o x y, |condInfoDens K W1 o x y| ≤ M0 := fun o x y => by
    have h1 : |condInfoDens K W1 o x y| ≤ ∑ y' : Y1, |condInfoDens K W1 o x y'| :=
      Finset.single_le_sum (f := fun y' : Y1 => |condInfoDens K W1 o x y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ y)
    have h2 : (∑ y' : Y1, |condInfoDens K W1 o x y'|) ≤ ∑ x' : X, ∑ y' : Y1, |condInfoDens K W1 o x' y'| :=
      Finset.single_le_sum (f := fun x' : X => ∑ y' : Y1, |condInfoDens K W1 o x' y'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    have h3 : (∑ x' : X, ∑ y' : Y1, |condInfoDens K W1 o x' y'|) ≤
        ∑ o' : Option (Fin π.length), ∑ x' : X, ∑ y' : Y1, |condInfoDens K W1 o' x' y'| :=
      Finset.single_le_sum (f := fun o' : Option (Fin π.length) => ∑ x' : X, ∑ y' : Y1, |condInfoDens K W1 o' x' y'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ o)
    dsimp only [M0]; linarith
  constructor
  · intro p _; exact hbound p.1 p.2.1 p.2.2
  · set μ := ∑ q : Option (Fin π.length) × X × Y1, Ptriple.pmf q * condInfoDens K W1 q.1 q.2.1 q.2.2
    have hvar_le : (∑ p : Option (Fin π.length) × X × Y1, Ptriple.pmf p * (condInfoDens K W1 p.1 p.2.1 p.2.2 - μ) ^ 2) ≤
        ∑ p : Option (Fin π.length) × X × Y1, Ptriple.pmf p * (condInfoDens K W1 p.1 p.2.1 p.2.2) ^ 2 := by
      have hexp : (∑ p : Option (Fin π.length) × X × Y1, Ptriple.pmf p * (condInfoDens K W1 p.1 p.2.1 p.2.2 - μ) ^ 2) =
          (∑ p : Option (Fin π.length) × X × Y1, Ptriple.pmf p * (condInfoDens K W1 p.1 p.2.1 p.2.2) ^ 2) - μ ^ 2 := by
        have h1 : ∀ p : Option (Fin π.length) × X × Y1,
            Ptriple.pmf p * (condInfoDens K W1 p.1 p.2.1 p.2.2 - μ) ^ 2 =
            Ptriple.pmf p * (condInfoDens K W1 p.1 p.2.1 p.2.2) ^ 2 -
              2 * μ * (Ptriple.pmf p * condInfoDens K W1 p.1 p.2.1 p.2.2) + Ptriple.pmf p * μ ^ 2 := fun p => by ring
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, Ptriple.sum_one]
        dsimp only [μ]; ring
      rw [hexp]; nlinarith [sq_nonneg μ]
    refine hvar_le.trans ?_
    rw [Fintype.sum_prod_type, Fintype.sum_option]
    -- At `o = none`, `K(x|none) = δ_{x0}(x)`, so `condInfoDens K W1 none x0 y = 0`!
    have hnone0 : (∑ xy : X × Y1, Ptriple.pmf (none, xy) * (condInfoDens K W1 none xy.1 xy.2) ^ 2) = 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hx : x = x0
      · rw [hx]
        have hV : (dmcComp K W1).trans none y = W1.trans x0 y := by
          simp only [dmcComp, K, profileK]
          rw [Finset.sum_eq_single x0]
          · simp
          · intro x' _ hx'; simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        have hc0 : condInfoDens K W1 none x0 y = 0 := by
          unfold condInfoDens
          rw [hV]
          by_cases hw : W1.trans x0 y ≤ 0
          · simp [hw]
          · push Not at hw; simp [not_le.mpr hw, div_self hw.ne']
        simp [hc0]
      · have hk0 : K.trans none x = 0 := by simp [K, profileK, hx]
        simp [Ptriple, hKeq, hk0]
    rw [hnone0, zero_add]
    calc (∑ u : Fin π.length, ∑ xy : X × Y1, Ptriple.pmf (some u, xy) * (condInfoDens K W1 (some u) xy.1 xy.2) ^ 2)
        ≤ ∑ u : Fin π.length, ∑ xy : X × Y1, Ptriple.pmf (some u, xy) * M0 ^ 2 := by
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun xy _ => ?_
          apply mul_le_mul_of_nonneg_left _ (Ptriple.nonneg _)
          have hb := hbound (some u) xy.1 xy.2
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (condInfoDens K W1 (some u) xy.1 xy.2)]) hb
      _ = (∑ u : Fin π.length, PU.pmf (some u)) * M0 ^ 2 := by
          simp_rw [← Finset.sum_mul]
          have h1 : ∀ u : Fin π.length, (∑ xy : X × Y1, Ptriple.pmf (some u, xy)) = PU.pmf (some u) := fun u => by
            rw [Fintype.sum_prod_type]
            change (∑ x : X, ∑ y : Y1, PU.pmf (some u) * K.trans (some u) x * W1.trans x y) = PU.pmf (some u)
            simp_rw [mul_assoc, ← Finset.mul_sum, W1.sum_one, mul_one, K.sum_one, mul_one]
          simp_rw [h1]
      _ = M0 ^ 2 * profileWeightSum π * α := by
          simp only [PU, profilePU, profileWeightSum, ← Finset.mul_sum]; ring
      _ ≤ C1 * α := by dsimp only [C1]; nlinarith

end ProfileAux

/-! ## Asymptotic Bernstein Concentration & Single-Layer / Two-Layer Achievability -/

section AchievabilityEngine

variable {X Y Y1 Y2 Z : Type*} [Fintype X] [DecidableEq X]
  [Fintype Y] [Fintype Y1] [Fintype Y2] [Fintype Z]

/-- Asymptotic Bernstein exponent bound: for `M0, C1, η, δ > 0`, with `s_n = √((n+1)δ)` and
    `α_n = s_n / (n+1)`, there exists `c > 0` and `N0` such that for all `n ≥ N0`,
    `exp (- min (η s_n / (4 M0)) ((η s_n)^2 / (4 ((n+1) (C1 α_n) + 1)))) ≤ exp (-c s_n)`. -/
lemma bernstein_sqrt_exp_le {M0 C1 η δ : ℝ} (hM0 : 0 < M0) (hC1 : 0 < C1) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      let s := Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
      let α := s / ((n + 1 : ℕ) : ℝ)
      Real.exp (- min (η * s / (4 * M0)) ((η * s) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (C1 * α) + 1)))) ≤
        Real.exp (- c * s) := by
  let c : ℝ := min (η / (4 * M0)) (η ^ 2 / (4 * (C1 + 1)))
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := by
    have hnat : ∀ᶠ n : ℕ in atTop, (1 / δ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (1 / δ))] with n hn
      have hceil : (1 / δ : ℝ) ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (1 / δ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; linarith
    filter_upwards [hnat] with n hn
    have hprod : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * δ := by
      have := mul_le_mul_of_nonneg_right hn hδ.le
      rwa [one_div_mul_cancel hδ.ne'] at this
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.sqrt_le_sqrt hprod
  filter_upwards [h1] with n hs1
  intro s α
  have hs_pos : 0 < s := by linarith
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hnα : ((n + 1 : ℕ) : ℝ) * (C1 * α) = C1 * s := by
    dsimp only [α]; field_simp [hn_pos.ne']
  apply Real.exp_le_exp.mpr
  rw [neg_mul, neg_le_neg_iff]
  refine le_min ?_ ?_
  · calc c * s ≤ (η / (4 * M0)) * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs_pos.le
      _ = η * s / (4 * M0) := by ring
  · rw [hnα]
    have hden_le : 4 * (C1 * s + 1) ≤ 4 * ((C1 + 1) * s) := by nlinarith
    have hden_pos : 0 < 4 * (C1 * s + 1) := by positivity
    calc c * s ≤ (η ^ 2 / (4 * (C1 + 1))) * s := mul_le_mul_of_nonneg_right (min_le_right _ _) hs_pos.le
      _ = (η * s) ^ 2 / (4 * ((C1 + 1) * s)) := by field_simp [hs_pos.ne', (show (0 : ℝ) < C1 + 1 by linarith).ne']
      _ ≤ (η * s) ^ 2 / (4 * (C1 * s + 1)) := div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le

/-- `((n + 1) * M0 + 1) * exp (-c * √((n + 1) * δ)) → 0` as `n → ∞`. -/
lemma poly_mul_exp_neg_sqrt_tendsto {M0 c δ : ℝ} (hM0 : 0 ≤ M0) (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * M0 + 1) * Real.exp (- c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)))
      atTop (𝓝 0) := by
  have hle : ∀ n : ℕ, 0 ≤ (((n + 1 : ℕ) : ℝ) * M0 + 1) * Real.exp (- c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ∧
      (((n + 1 : ℕ) : ℝ) * M0 + 1) * Real.exp (- c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ≤
        (24 * (M0 + 1) / (c ^ 4 * δ ^ 2)) / ((n + 1 : ℕ) : ℝ) := by
    intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hn_ge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hs_pos : 0 < Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.sqrt_pos.mpr (mul_pos hn_pos hδ)
    have hcs_pos : 0 < c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := mul_pos hc hs_pos
    constructor
    · positivity
    · have hexp : (c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ^ 4 / 24 ≤
          Real.exp (c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) := pow_four_div_24_le_exp hcs_pos.le
      have hsq : (Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ^ 4 = (((n + 1 : ℕ) : ℝ) * δ) ^ 2 := by
        have h2 : (Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ^ 2 = ((n + 1 : ℕ) : ℝ) * δ :=
          Real.sq_sqrt (mul_pos hn_pos hδ).le
        calc (Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ^ 4
            = ((Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ^ 2) ^ 2 := by ring
          _ = (((n + 1 : ℕ) : ℝ) * δ) ^ 2 := by rw [h2]
      have hinv : Real.exp (- c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ≤
          24 / (c ^ 4 * δ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [neg_mul, Real.exp_neg, inv_eq_one_div]
        have hden : 0 < (c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ^ 4 / 24 := by positivity
        have h1 : 1 / Real.exp (c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ≤
            1 / ((c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) ^ 4 / 24) :=
          one_div_le_one_div_of_le hden hexp
        refine h1.trans (le_of_eq ?_)
        rw [mul_pow, hsq]
        field_simp [hc.ne', hδ.ne', hn_pos.ne']
      have hlin : ((n + 1 : ℕ) : ℝ) * M0 + 1 ≤ ((n + 1 : ℕ) : ℝ) * (M0 + 1) := by nlinarith
      calc (((n + 1 : ℕ) : ℝ) * M0 + 1) * Real.exp (- c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ))
          ≤ (((n + 1 : ℕ) : ℝ) * (M0 + 1)) * (24 / (c ^ 4 * δ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul hlin hinv (Real.exp_pos _).le (by positivity)
        _ = (24 * (M0 + 1) / (c ^ 4 * δ ^ 2)) / ((n + 1 : ℕ) : ℝ) := by
            field_simp [hc.ne', hδ.ne', hn_pos.ne']
  have htop : Tendsto (fun n : ℕ => (24 * (M0 + 1) / (c ^ 4 * δ ^ 2)) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop hnat
  exact squeeze_zero (fun n => (hle n).1) (fun n => (hle n).2) htop

/-- `Real.exp (- c * √((n + 1) * δ)) → 0` as `n → ∞`. -/
lemma exp_neg_sqrt_tendsto {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Real.exp (- c * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ))) atTop (𝓝 0) := by
  have h := poly_mul_exp_neg_sqrt_tendsto (M0 := 0) le_rfl hc hδ
  simpa using h

/-- `√((n + 1) * δ) / (n + 1) → 0` as `n → ∞`. -/
lemma sqrt_div_n_tendsto {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
  have h1 : Tendsto (fun n : ℕ => Real.sqrt δ / Real.sqrt (((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnat
  refine h1.congr fun n => ?_
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [Real.sqrt_mul hn_pos.le]
  have hsq : Real.sqrt (((n + 1 : ℕ) : ℝ)) * Real.sqrt (((n + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt hn_pos.le
  have hsr_ne : Real.sqrt (((n + 1 : ℕ) : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  field_simp [hsr_ne, hn_pos.ne']
  rw [Real.sq_sqrt hn_pos.le]

set_option maxHeartbeats 1200000 in
/-- Single-layer profile achievability via `SingleLayerCoding` (used for both Theorem 3
    memoryless channel prefixing and Theorem 2 `L_2 = 0` deterministic coding). -/
lemma profile_single_layer_exists {x0 : X} (π : Profile X x0) (hπ : StrictProfile π)
    (WY : DMC X Y) (WZ : DMC X Z)
    (hacY : ∀ x, AbsCont (dmcRow WY x) (dmcRow WY x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {δ k ε : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (hG : GForm WZ x0 (bVec π) < 2)
    (hBY_pos : 0 < BFunc WY x0 π)
    (hres : BFunc WZ x0 π < BFunc WY x0 π + k)
    (hε0 : 0 < ε) (hε1 : ε < BFunc WY x0 π / 4)
    (hε2 : ε < (BFunc WY x0 π + k - BFunc WZ x0 π) / 4) :
    let VY := dmcComp (profileK π) WY
    let VZ := dmcComp (profileK π) WZ
    ∃ N0 : ℕ, ∃ (M KS : ℕ → ℕ) (hM : ∀ n, 0 < M n) (hKS : ∀ n, 0 < KS n)
      (cb : ∀ n, SingleCB (Option (Fin π.length)) (n + 1) (M n) (KS n))
      (τ : ℕ → ℝ) (PU_seq : ∀ n, ProbDist (Option (Fin π.length))),
      (k = 0 → ∀ n, KS n = 1) ∧
      (∀ n ≥ N0, ((M n : ℝ) ≤ Real.exp ((BFunc WY x0 π - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ))) ∧
        (Real.exp ((BFunc WY x0 π - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) - 1 < (M n : ℝ))) ∧
      (∀ n ≥ N0, (KS n : ℝ) ≤ Real.exp (k * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ))) ∧
      Tendsto (fun n => singleCBErr (PU_seq n) VY (hM n) (τ n) (cb n)) atTop (𝓝 0) ∧
      (∀ n ≥ N0, klNats (singleCBOut VZ (hM n) (hKS n) (cb n)) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) := by
  intro VY VZ
  -- Obtain uniform KL and Bernstein constants
  obtain ⟨CKL, hCKL_pos, hKL_ub⟩ := profile_kl_upper π hπ WZ hacZ
  obtain ⟨CKLY, hCKLY_pos, hKLY_ub⟩ := profile_kl_upper π hπ WY hacY
  obtain ⟨MY, hMY_pos, CY, hCY_pos, αY0, hαY0_pos, hBY_bds⟩ := profile_infoDens_u_bounds π hπ WY hacY
  obtain ⟨MZ, hMZ_pos, CZ, hCZ_pos, αZ0, hαZ0_pos, hBZ_bds⟩ := profile_infoDens_u_bounds π hπ WZ hacZ
  obtain ⟨cY, hcY_pos, hbernY⟩ := bernstein_sqrt_exp_le hMY_pos hCY_pos (show 0 < ε / 4 by linarith) hδ
  obtain ⟨cZ, hcZ_pos, hbernZ⟩ := bernstein_sqrt_exp_le hMZ_pos hCZ_pos (show 0 < ε / 4 by linarith) hδ
  -- Asymptotic parameters
  let s : ℕ → ℝ := fun n => Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
  let α : ℕ → ℝ := fun n => s n / ((n + 1 : ℕ) : ℝ)
  have hs_top : Tendsto s atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hδ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
  have hα_zero : Tendsto α atTop (𝓝 0) := sqrt_div_n_tendsto hδ
  have hα_nn : ∀ n, 0 ≤ α n := fun n => div_nonneg (Real.sqrt_nonneg _) (by positivity)
  -- Eventually `α n` is small enough for `profilePU`, `hKL_ub`, `hKLY_ub`, `hBY_bds`, `hBZ_bds`
  let αmax : ℝ := min (min αY0 αZ0) (min (1 / (2 * max 1 (profileWeightSum π)))
    (min (1 / (2 * CKL)) (1 / (2 * CKLY))))
  have hαmax_pos : 0 < αmax := by
    have h1 : 0 < max 1 (profileWeightSum π) := lt_max_of_lt_left one_pos
    exact lt_min (lt_min hαY0_pos hαZ0_pos) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hev_α : ∀ᶠ n : ℕ in atTop, α n ≤ αmax :=
    (hα_zero.eventually (gt_mem_nhds hαmax_pos)).mono fun n hn => hn.le
  -- Eventually `s n` is large enough so integer rounding `⌊exp(...)⌋ ≥ 1`, `KL` gaps, etc. hold
  have hev_s : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ≤ Real.exp ((BFunc WY x0 π - ε) * s n) ∧
      (k = 0 ∨ (2 : ℝ) ≤ Real.exp (k * s n)) ∧
      (Real.log 2 ≤ (ε / 4) * s n) ∧
      ((δ / 2) * GForm WZ x0 (bVec π) + s n * (α n) ^ 2 * CKL ≤ (δ / 2) * (GForm WZ x0 (bVec π) + (2 - GForm WZ x0 (bVec π)) / 4)) ∧
      ((δ / 2) * GForm WY x0 (bVec π) + s n * (α n) ^ 2 * CKLY ≤ (ε / 4) * s n) := by
    have h1 : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.exp ((BFunc WY x0 π - ε) * s n) := by
      have htop : Tendsto (fun n => Real.exp ((BFunc WY x0 π - ε) * s n)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (hs_top.const_mul_atTop (by linarith))
      exact htop.eventually (Filter.eventually_ge_atTop 2)
    have h2 : ∀ᶠ n : ℕ in atTop, k = 0 ∨ (2 : ℝ) ≤ Real.exp (k * s n) := by
      by_cases hk0 : k = 0
      · exact Filter.Eventually.of_forall fun _ => Or.inl hk0
      · have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
        have htop : Tendsto (fun n => Real.exp (k * s n)) atTop atTop :=
          Real.tendsto_exp_atTop.comp (hs_top.const_mul_atTop hkpos)
        exact (htop.eventually (Filter.eventually_ge_atTop 2)).mono fun _ h => Or.inr h
    have h3 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ (ε / 4) * s n :=
      (hs_top.const_mul_atTop (by linarith)).eventually (Filter.eventually_ge_atTop (Real.log 2))
    have h4 : ∀ᶠ n : ℕ in atTop, s n * (α n) ^ 2 * CKL ≤ (δ / 2) * ((2 - GForm WZ x0 (bVec π)) / 4) := by
      have hzero : Tendsto (fun n => s n * (α n) ^ 2 * CKL) atTop (𝓝 0) := by
        have hrew : ∀ n, s n * (α n) ^ 2 * CKL = (δ * CKL) * α n := fun n => by
          have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hsq : (s n) ^ 2 = ((n + 1 : ℕ) : ℝ) * δ := Real.sq_sqrt (mul_pos hn_pos hδ).le
          dsimp only [α]
          calc s n * (s n / ((n + 1 : ℕ) : ℝ)) ^ 2 * CKL
              = (s n) ^ 2 * (s n / ((n + 1 : ℕ) : ℝ)) * CKL / ((n + 1 : ℕ) : ℝ) := by ring
            _ = (((n + 1 : ℕ) : ℝ) * δ) * (s n / ((n + 1 : ℕ) : ℝ)) * CKL / ((n + 1 : ℕ) : ℝ) := by rw [hsq]
            _ = (δ * CKL) * (s n / ((n + 1 : ℕ) : ℝ)) := by field_simp [hn_pos.ne']
        simp_rw [hrew]
        simpa using hα_zero.const_mul (δ * CKL)
      exact (hzero.eventually (gt_mem_nhds (by linarith [mul_pos hδ (show 0 < (2 - GForm WZ x0 (bVec π)) / 4 by linarith)]))).mono fun _ h => h.le
    have h5 : ∀ᶠ n : ℕ in atTop, (δ / 2) * GForm WY x0 (bVec π) + s n * (α n) ^ 2 * CKLY ≤ (ε / 4) * s n := by
      have hzero : Tendsto (fun n => s n * (α n) ^ 2 * CKLY) atTop (𝓝 0) := by
        have hrew : ∀ n, s n * (α n) ^ 2 * CKLY = (δ * CKLY) * α n := fun n => by
          have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hsq : (s n) ^ 2 = ((n + 1 : ℕ) : ℝ) * δ := Real.sq_sqrt (mul_pos hn_pos hδ).le
          dsimp only [α]
          calc s n * (s n / ((n + 1 : ℕ) : ℝ)) ^ 2 * CKLY
              = (s n) ^ 2 * (s n / ((n + 1 : ℕ) : ℝ)) * CKLY / ((n + 1 : ℕ) : ℝ) := by ring
            _ = (((n + 1 : ℕ) : ℝ) * δ) * (s n / ((n + 1 : ℕ) : ℝ)) * CKLY / ((n + 1 : ℕ) : ℝ) := by rw [hsq]
            _ = (δ * CKLY) * (s n / ((n + 1 : ℕ) : ℝ)) := by field_simp [hn_pos.ne']
        simp_rw [hrew]
        simpa using hα_zero.const_mul (δ * CKLY)
      have hle1 : ∀ᶠ n : ℕ in atTop, s n * (α n) ^ 2 * CKLY ≤ 1 :=
        (hzero.eventually (gt_mem_nhds one_pos)).mono fun _ h => h.le
      have hbig : ∀ᶠ n : ℕ in atTop, (δ / 2) * GForm WY x0 (bVec π) + 1 ≤ (ε / 4) * s n :=
        (hs_top.const_mul_atTop (by linarith)).eventually (Filter.eventually_ge_atTop _)
      filter_upwards [hle1, hbig] with n h1' h2'
      linarith
    filter_upwards [h1, h2, h3, h4, h5] with n h1' h2' h3' h4' h5'
    exact ⟨h1', h2', h3', by linarith, h5'⟩
  -- Define the error and resolvability upper-bound sequences (which both tend to 0!)
  let errUB : ℕ → ℝ := fun n =>
    Real.exp (- cY * s n) + Real.exp (- (ε / 2) * s n)
  let resUB : ℕ → ℝ := fun n =>
    Real.log (1 + Real.exp (- (ε / 4) * s n)) +
      (((n + 1 : ℕ) : ℝ) * MZ + 1) * Real.exp (- cZ * s n)
  have herrUB_zero : Tendsto errUB atTop (𝓝 0) := by
    have h1 := exp_neg_sqrt_tendsto hcY_pos hδ
    have h2 := exp_neg_sqrt_tendsto (show 0 < ε / 2 by linarith) hδ
    simpa [errUB, s] using h1.add h2
  have hresUB_zero : Tendsto resUB atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Real.log (1 + Real.exp (- (ε / 4) * s n))) atTop (𝓝 0) := by
      have hexp := exp_neg_sqrt_tendsto (show 0 < ε / 4 by linarith) hδ
      have hadd : Tendsto (fun n => 1 + Real.exp (- (ε / 4) * s n)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hexp
      rw [add_zero] at hadd
      have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hadd
      rw [Real.log_one] at hcomp
      exact hcomp
    have h2 := poly_mul_exp_neg_sqrt_tendsto hMZ_pos.le hcZ_pos hδ
    simpa [resUB, s] using h1.add h2
  -- Eventually `resUB n` is small enough for Markov selection with margin `γ = 1 - (G + (2 - G)/2)/2`
  let gapG : ℝ := (2 - GForm WZ x0 (bVec π)) / 4
  have hgapG_pos : 0 < gapG := by dsimp only [gapG]; linarith
  have hev_res : ∀ᶠ n : ℕ in atTop, resUB n ≤ (δ / 2) * gapG :=
    (hresUB_zero.eventually (gt_mem_nhds (mul_pos (by linarith) hgapG_pos))).mono fun _ h => h.le
  -- Combine all eventually conditions into a single threshold `N0`
  have hall_ev : ∀ᶠ n : ℕ in atTop,
      α n ≤ αmax ∧
      (2 : ℝ) ≤ Real.exp ((BFunc WY x0 π - ε) * s n) ∧
      (k = 0 ∨ (2 : ℝ) ≤ Real.exp (k * s n)) ∧
      Real.log 2 ≤ (ε / 4) * s n ∧
      (δ / 2) * GForm WZ x0 (bVec π) + s n * (α n) ^ 2 * CKL ≤ (δ / 2) * (GForm WZ x0 (bVec π) + gapG) ∧
      (δ / 2) * GForm WY x0 (bVec π) + s n * (α n) ^ 2 * CKLY ≤ (ε / 4) * s n ∧
      Real.exp (- min ((ε / 4) * s n / (4 * MY)) (((ε / 4) * s n) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (CY * α n) + 1)))) ≤
        Real.exp (- cY * s n) ∧
      Real.exp (- min ((ε / 4) * s n / (4 * MZ)) (((ε / 4) * s n) ^ 2 / (4 * (((n + 1 : ℕ) : ℝ) * (CZ * α n) + 1)))) ≤
        Real.exp (- cZ * s n) ∧
      resUB n ≤ (δ / 2) * gapG := by
    filter_upwards [hev_α, hev_s, hbernY, hbernZ, hev_res] with n hα' hs' hbY hbZ hres'
    exact ⟨hα', hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1, hs'.2.2.2.2, hbY, hbZ, hres'⟩
  rw [Filter.eventually_atTop] at hall_ev
  obtain ⟨N0, hN0⟩ := hall_ev
  -- Define `M n`, `KS n`, `PU_seq n`, `τ n`
  let M : ℕ → ℕ := fun n => if n < N0 then 1 else Nat.floor (Real.exp ((BFunc WY x0 π - ε) * s n))
  let KS : ℕ → ℕ := fun n => if n < N0 ∨ k = 0 then 1 else Nat.floor (Real.exp (k * s n))
  have hM : ∀ n, 0 < M n := fun n => by
    dsimp only [M]; split_ifs with h
    · omega
    · push Not at h
      have h2 := (hN0 n h).2.1
      exact Nat.floor_pos.mpr (by linarith)
  have hKS : ∀ n, 0 < KS n := fun n => by
    dsimp only [KS]; split_ifs with h
    · omega
    · push Not at h
      have h2 := (hN0 n h.1).2.2.1
      rcases h2 with hk0 | h2
      · exact absurd hk0 h.2
      · exact Nat.floor_pos.mpr (by linarith)
  have hα_wt : ∀ n ≥ N0, α n * profileWeightSum π ≤ 1 := fun n hn => by
    have hαle := (hN0 n hn).1
    have hle1 : α n ≤ 1 / (2 * max 1 (profileWeightSum π)) :=
      hαle.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmp : 0 < max 1 (profileWeightSum π) := lt_max_of_lt_left one_pos
    calc α n * profileWeightSum π
        ≤ (1 / (2 * max 1 (profileWeightSum π))) * max 1 (profileWeightSum π) :=
          mul_le_mul hle1 (le_max_right _ _) (profileWeightSum_nonneg π) (by positivity)
      _ = 1 / 2 := by field_simp [hmp.ne']
      _ ≤ 1 := by norm_num
  let PU_seq : ∀ n, ProbDist (Option (Fin π.length)) := fun n =>
    if h : n ≥ N0 then profilePU π (hα_nn n) (hα_wt n h) else pointMass none
  let τ : ℕ → ℝ := fun n => (BFunc WY x0 π - ε / 2) * s n
  -- For each `n ≥ N0`, extract a deterministic codebook `cb n` via `simultaneous_markov`!
  have hexists : ∀ n : ℕ, ∃ cb : SingleCB (Option (Fin π.length)) (n + 1) (M n) (KS n),
      (n ≥ N0 →
        singleCBErr (PU_seq n) VY (hM n) (τ n) cb ≤
          (4 / gapG) * errUB n ∧
        klNats (singleCBOut VZ (hM n) (hKS n) cb) (Bridge.iidDist (dmcRow WZ x0) (n + 1)) ≤ δ) := by
    intro n
    by_cases hn : n ≥ N0
    · obtain ⟨hαle, hM2, hKS2, hlog2, hklZ_bd, hklY_bd, hbY, hbZ, hres_bd⟩ := hN0 n hn
      have hPU_eq : PU_seq n = profilePU π (hα_nn n) (hα_wt n hn) := dif_pos hn
      set PU := profilePU π (hα_nn n) (hα_wt n hn)
      have hM_le : (M n : ℝ) ≤ Real.exp ((BFunc WY x0 π - ε) * s n) := by
        dsimp only [M]; rw [if_neg (not_lt.mpr hn)]
        exact Nat.floor_le (Real.exp_pos _).le
      have hM_gt : Real.exp ((BFunc WY x0 π - ε) * s n) / 2 ≤ (M n : ℝ) := by
        dsimp only [M]; rw [if_neg (not_lt.mpr hn)]
        have hlt := Nat.lt_floor_add_one (Real.exp ((BFunc WY x0 π - ε) * s n))
        linarith
      have hKS_gt : Real.exp (k * s n) / 2 ≤ (KS n : ℝ) := by
        dsimp only [KS]
        by_cases hk0 : k = 0
        · rw [if_pos (Or.inr hk0), hk0]; simp; norm_num
        · rw [if_neg (not_or.mpr ⟨not_lt.mpr hn, hk0⟩)]
          rcases hKS2 with h' | h2
          · exact absurd h' hk0
          · have hlt := Nat.lt_floor_add_one (Real.exp (k * s n))
            linarith
      -- 1) Bound expected error `E[singleCBErr] ≤ errUB n`
      have hE_err : (∑ cb, (singleCBDist PU (n + 1) (M n) (KS n)).pmf cb *
          singleCBErr PU VY (hM n) (τ n) cb) ≤ errUB n := by
        refine (singleCBDist_avg_err PU VY (hM n) (hKS n) (τ n)).trans (add_le_add ?_ ?_)
        · -- Miss probability via `bernstein_iid_lower`
          have hαY : α n ≤ αY0 := hαle.trans ((min_le_left _ _).trans (min_le_left _ _))
          obtain ⟨hbdY, hvarY⟩ := hBY_bds (α n) (hα_nn n) (hα_wt n hn) hαY
          have hαCKLY : α n * CKLY ≤ 1 / 2 := by
            have h1 : α n ≤ 1 / (2 * CKLY) := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
            calc α n * CKLY ≤ (1 / (2 * CKLY)) * CKLY := mul_le_mul_of_nonneg_right h1 hCKLY_pos.le
              _ = 1 / 2 := by field_simp [hCKLY_pos.ne']
          have hklY := hKLY_ub (α n) (hα_nn n) (hα_wt n hn) hαCKLY
          -- Mean of `infoDens PU VY` is `I(U; Y) = α B_Y - D(P_Y ‖ W_{Y,0})`, so `n * μ ≥ (B_Y - ε/4) s`
          have hmeanY : (∑ p : Option (Fin π.length) × Y, (VY.joint PU).pmf p * infoDens PU VY p.1 p.2) =
              miNats (VY.joint PU) := mean_infoDens_eq_miNats PU VY
          have hmean_ge : (BFunc WY x0 π - ε / 4) * s n ≤
              ((n + 1 : ℕ) : ℝ) * (∑ p : Option (Fin π.length) × Y, (VY.joint PU).pmf p * infoDens PU VY p.1 p.2) := by
            rw [hmeanY, profile_mi_u π hπ WY hacY (hα_nn n) (hα_wt n hn), mul_sub]
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hnα : ((n + 1 : ℕ) : ℝ) * α n = s n := by dsimp only [α]; field_simp [hn_pos.ne']
            have hnsq : ((n + 1 : ℕ) : ℝ) * (α n) ^ 2 = δ := by
              have hsq : (s n) ^ 2 = ((n + 1 : ℕ) : ℝ) * δ := Real.sq_sqrt (mul_pos hn_pos hδ).le
              dsimp only [α]; field_simp [hn_pos.ne']; linarith
            have hnkl : ((n + 1 : ℕ) : ℝ) * klNats (outDist WY (outDist (profileK π) PU)) (dmcRow WY x0) ≤
                (ε / 4) * s n := by
              calc ((n + 1 : ℕ) : ℝ) * klNats (outDist WY (outDist (profileK π) PU)) (dmcRow WY x0)
                  ≤ ((n + 1 : ℕ) : ℝ) * ((α n) ^ 2 / 2 * GForm WY x0 (bVec π) + (α n) ^ 3 * CKLY) :=
                    mul_le_mul_of_nonneg_left hklY hn_pos.le
                _ = (δ / 2) * GForm WY x0 (bVec π) + s n * (α n) ^ 2 * CKLY := by
                    have h1 : ((n + 1 : ℕ) : ℝ) * ((α n) ^ 2 / 2) = δ / 2 := by linarith
                    have h2 : ((n + 1 : ℕ) : ℝ) * (α n) ^ 3 = s n * (α n) ^ 2 := by
                      calc ((n + 1 : ℕ) : ℝ) * (α n) ^ 3 = (((n + 1 : ℕ) : ℝ) * α n) * (α n) ^ 2 := by ring
                        _ = s n * (α n) ^ 2 := by rw [hnα]
                    rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
                _ ≤ (ε / 4) * s n := hklY_bd
            rw [← mul_assoc, hnα]
            linarith
          -- Rewrite miss probability as a sum over `Fin (n+1) → Option (Fin π.length) × Y` and apply `bernstein_iid_lower`
          let ePair : (Fin (n + 1) → Option (Fin π.length) × Y) ≃
              (Fin (n + 1) → Option (Fin π.length)) × (Fin (n + 1) → Y) :=
            { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
              invFun := fun p i => (p.1 i, p.2 i)
              left_inv := fun f => by funext i; exact Prod.eta (f i)
              right_inv := fun p => rfl }
          have hmiss_rew : (∑ u : Fin (n + 1) → Option (Fin π.length), ∑ y : Fin (n + 1) → Y,
              if infoDensN PU VY u y ≤ τ n then (Bridge.iidDist PU (n + 1)).pmf u * (VY.power (n + 1)).trans u y else 0) ≤
              ∑ w : Fin (n + 1) → Option (Fin π.length) × Y,
                if ∑ i : Fin (n + 1), (infoDens PU VY (w i).1 (w i).2 -
                    ∑ q, (VY.joint PU).pmf q * infoDens PU VY q.1 q.2) ≤ - ((ε / 4) * s n)
                then (Bridge.iidDist (VY.joint PU) (n + 1)).pmf w else 0 := by
            rw [← Fintype.sum_prod_type']
            rw [Fintype.sum_equiv ePair.symm _ (fun w =>
              if ∑ i : Fin (n + 1), infoDens PU VY (w i).1 (w i).2 ≤ τ n then
                (Bridge.iidDist (VY.joint PU) (n + 1)).pmf w else 0)
              (fun p => by
                change (if infoDensN PU VY p.1 p.2 ≤ τ n then (Bridge.iidDist PU (n + 1)).pmf p.1 * (VY.power (n + 1)).trans p.1 p.2 else 0) =
                  if ∑ i : Fin (n + 1), infoDens PU VY (p.1 i) (p.2 i) ≤ τ n then
                    (Bridge.iidDist (VY.joint PU) (n + 1)).pmf (fun i => (p.1 i, p.2 i)) else 0
                simp only [Bridge.iidDist, DMC.power, DMC.joint, infoDensN, Finset.prod_mul_distrib]; rfl)]
            refine Finset.sum_le_sum fun w _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exfalso; apply h2
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              dsimp only [τ] at h1; linarith
            · exact (Bridge.iidDist (VY.joint PU) (n + 1)).nonneg w
            · exact le_rfl
          refine hmiss_rew.trans ?_
          have hs_pos : 0 < s n := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
          have hbern := bernstein_iid_lower (VY.joint PU) (fun p => infoDens PU VY p.1 p.2)
            hMY_pos (mul_nonneg hCY_pos.le (hα_nn n)) hbdY hvarY (n + 1)
            (mul_pos (div_pos hε0 (by norm_num : (0 : ℝ) < 4)) hs_pos)
          exact hbern.trans hbY
        · -- False-alarm term `M * exp(-τ) ≤ exp(-(ε/2) s)`
          calc (M n : ℝ) * Real.exp (- τ n)
              = (M n : ℝ) * Real.exp (- (BFunc WY x0 π - ε / 2) * s n) := by
                congr 2; dsimp only [τ]; ring
            _ ≤ Real.exp ((BFunc WY x0 π - ε) * s n) * Real.exp (- (BFunc WY x0 π - ε / 2) * s n) :=
                mul_le_mul_of_nonneg_right hM_le (Real.exp_pos _).le
            _ = Real.exp (- (ε / 2) * s n) := by rw [← Real.exp_add]; congr 1; ring
      -- 2) Bound expected resolvability `E[D(R_cb ‖ P_Z^n)] ≤ resUB n`
      have hE_res : (∑ cb, (singleCBDist PU (n + 1) (M n) (KS n)).pmf cb *
          klNats (singleCBOut VZ (hM n) (hKS n) cb) (Bridge.iidDist (outDist VZ PU) (n + 1))) ≤ resUB n := by
        let τZ : ℝ := (BFunc WZ x0 π + ε / 4) * s n
        have hjensen_split :
            (∑ cb, (singleCBDist PU (n + 1) (M n) (KS n)).pmf cb *
              klNats (singleCBOut VZ (hM n) (hKS n) cb) (Bridge.iidDist (outDist VZ PU) (n + 1))) ≤
            Real.log (1 + Real.exp τZ / ((M n : ℝ) * (KS n : ℝ))) +
              ∑ u : Fin (n + 1) → Option (Fin π.length), ∑ z : Fin (n + 1) → Z,
                (Bridge.iidDist PU (n + 1)).pmf u * (VZ.power (n + 1)).trans u z *
                  if τZ < infoDensN PU VZ u z then Real.log (1 + Real.exp (infoDensN PU VZ u z)) else 0 := by
          refine (singleCBDist_jensen_resolvability PU VZ (hM n) (hKS n)).trans ?_
          have htot : (∑ u : Fin (n + 1) → Option (Fin π.length), ∑ z : Fin (n + 1) → Z,
              (Bridge.iidDist PU (n + 1)).pmf u * (VZ.power (n + 1)).trans u z) = 1 := by
            simp_rw [← Finset.mul_sum, (VZ.power (n + 1)).sum_one, mul_one, (Bridge.iidDist PU (n + 1)).sum_one]
          have hconst : Real.log (1 + Real.exp τZ / ((M n : ℝ) * (KS n : ℝ))) =
              ∑ u : Fin (n + 1) → Option (Fin π.length), ∑ z : Fin (n + 1) → Z,
                (Bridge.iidDist PU (n + 1)).pmf u * (VZ.power (n + 1)).trans u z *
                  Real.log (1 + Real.exp τZ / ((M n : ℝ) * (KS n : ℝ))) := by
            simp_rw [← Finset.sum_mul, htot, one_mul]
          rw [hconst, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun z _ => ?_
          rw [← mul_add]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg ((Bridge.iidDist PU (n + 1)).nonneg u) ((VZ.power (n + 1)).nonneg u z))
          have hMK_ge1 : (1 : ℝ) ≤ (M n : ℝ) * (KS n : ℝ) := by
            have h1 : (1 : ℝ) ≤ (M n : ℝ) := by exact_mod_cast hM n
            have h2 : (1 : ℝ) ≤ (KS n : ℝ) := by exact_mod_cast hKS n
            nlinarith
          by_cases hgt : τZ < infoDensN PU VZ u z
          · rw [if_pos hgt]
            have hle1 : Real.exp (infoDensN PU VZ u z) / ((M n : ℝ) * (KS n : ℝ)) ≤ Real.exp (infoDensN PU VZ u z) :=
              div_le_self (Real.exp_pos _).le hMK_ge1
            have hlog_nn : 0 ≤ Real.log (1 + Real.exp τZ / ((M n : ℝ) * (KS n : ℝ))) :=
              Real.log_nonneg (by
                have hdiv_nn : 0 ≤ Real.exp τZ / ((M n : ℝ) * (KS n : ℝ)) :=
                  div_nonneg (Real.exp_pos _).le (by positivity)
                linarith)
            calc Real.log (1 + Real.exp (infoDensN PU VZ u z) / ((M n : ℝ) * (KS n : ℝ)))
                ≤ Real.log (1 + Real.exp (infoDensN PU VZ u z)) := Real.log_le_log (by positivity) (by linarith)
              _ ≤ Real.log (1 + Real.exp τZ / ((M n : ℝ) * (KS n : ℝ))) + Real.log (1 + Real.exp (infoDensN PU VZ u z)) := by linarith
          · push Not at hgt
            rw [if_neg (not_lt.mpr hgt), add_zero]
            exact Real.log_le_log (by positivity) (by
              have := Real.exp_le_exp.mpr hgt
              have hdiv := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ (M n : ℝ) * (KS n : ℝ))
              linarith)
        refine hjensen_split.trans (add_le_add ?_ ?_)
        · -- `log (1 + exp τZ / (M * KS)) ≤ log (1 + exp (-(ε/4) s))`
          apply Real.log_le_log (by positivity)
          have hMK_ge : Real.exp ((BFunc WY x0 π + k - ε) * s n) / 4 ≤ (M n : ℝ) * (KS n : ℝ) := by
            have hprod := mul_le_mul hM_gt hKS_gt (by positivity) (by positivity)
            refine le_trans ?_ hprod
            rw [div_mul_div_comm, ← Real.exp_add]
            have : (BFunc WY x0 π - ε) * s n + k * s n = (BFunc WY x0 π + k - ε) * s n := by ring
            rw [this]; norm_num
          have hlog4 : (4 : ℝ) ≤ Real.exp ((ε / 2) * s n) := by
            have h1 : Real.log 4 ≤ (ε / 2) * s n := by
              have h4 : (4 : ℝ) = 2 * 2 := by norm_num
              rw [h4, Real.log_mul two_ne_zero two_ne_zero]; linarith
            calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
              _ ≤ Real.exp ((ε / 2) * s n) := Real.exp_le_exp.mpr h1
          have hdiv : Real.exp τZ / ((M n : ℝ) * (KS n : ℝ)) ≤ Real.exp (- (ε / 4) * s n) := by
            have hMK_pos : (0 : ℝ) < (M n : ℝ) * (KS n : ℝ) :=
              mul_pos (Nat.cast_pos.mpr (hM n)) (Nat.cast_pos.mpr (hKS n))
            rw [div_le_iff₀ hMK_pos]
            calc Real.exp τZ
                = Real.exp (- (ε / 4) * s n) * (Real.exp ((BFunc WZ x0 π + ε / 2) * s n)) := by
                  rw [← Real.exp_add]; congr 1; dsimp only [τZ]; ring
              _ ≤ Real.exp (- (ε / 4) * s n) * (Real.exp ((BFunc WY x0 π + k - ε) * s n) / 4) := by
                  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
                  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
                  calc Real.exp ((BFunc WZ x0 π + ε / 2) * s n) * 4
                      ≤ Real.exp ((BFunc WZ x0 π + ε / 2) * s n) * Real.exp ((ε / 2) * s n) :=
                        mul_le_mul_of_nonneg_left hlog4 (Real.exp_pos _).le
                    _ = Real.exp ((BFunc WZ x0 π + ε) * s n) := by rw [← Real.exp_add]; congr 1; ring
                    _ ≤ Real.exp ((BFunc WY x0 π + k - ε) * s n) := by
                        apply Real.exp_le_exp.mpr
                        have hs_nn : 0 ≤ s n := Real.sqrt_nonneg _
                        nlinarith
              _ ≤ Real.exp (- (ε / 4) * s n) * ((M n : ℝ) * (KS n : ℝ)) :=
                  mul_le_mul_of_nonneg_left hMK_ge (Real.exp_pos _).le
          linarith
        · -- Tail sum bounded by `((n+1) MZ + 1) * exp(-cZ s)` via `bernstein_iid_upper`
          have hαZ : α n ≤ αZ0 := hαle.trans ((min_le_left _ _).trans (min_le_right _ _))
          obtain ⟨hbdZ, hvarZ⟩ := hBZ_bds (α n) (hα_nn n) (hα_wt n hn) hαZ
          have hmeanZ : (∑ p : Option (Fin π.length) × Z, (VZ.joint PU).pmf p * infoDens PU VZ p.1 p.2) =
              miNats (VZ.joint PU) :=
            mean_infoDens_eq_miNats PU VZ
          have hmean_le : ((n + 1 : ℕ) : ℝ) *
              (∑ p : Option (Fin π.length) × Z, (VZ.joint PU).pmf p * infoDens PU VZ p.1 p.2) ≤
              BFunc WZ x0 π * s n := by
            rw [hmeanZ, profile_mi_u π hπ WZ hacZ (hα_nn n) (hα_wt n hn), mul_sub]
            have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hnα : ((n + 1 : ℕ) : ℝ) * α n = s n := by dsimp only [α]; field_simp [hn_pos.ne']
            have hkl_nn : 0 ≤ klNats (outDist WZ (outDist (profileK π) PU)) (dmcRow WZ x0) :=
              klNats_nonneg _ _ (fun z hz => by
                simp only [outDist_pmf]
                exact Finset.sum_eq_zero fun x _ => by rw [show WZ.trans x z = 0 from hacZ x z hz, mul_zero])
            rw [← mul_assoc, hnα]; nlinarith
          let ePairZ : (Fin (n + 1) → Option (Fin π.length) × Z) ≃
              (Fin (n + 1) → Option (Fin π.length)) × (Fin (n + 1) → Z) :=
            { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
              invFun := fun p i => (p.1 i, p.2 i)
              left_inv := fun f => by funext i; exact Prod.eta (f i)
              right_inv := fun p => rfl }
          have htail_le : (∑ u : Fin (n + 1) → Option (Fin π.length), ∑ z : Fin (n + 1) → Z,
              (Bridge.iidDist PU (n + 1)).pmf u * (VZ.power (n + 1)).trans u z *
                (if τZ < infoDensN PU VZ u z then Real.log (1 + Real.exp (infoDensN PU VZ u z)) else 0)) ≤
              (((n + 1 : ℕ) : ℝ) * MZ + 1) *
                ∑ w : Fin (n + 1) → Option (Fin π.length) × Z,
                  if (ε / 4) * s n ≤ ∑ i : Fin (n + 1), (infoDens PU VZ (w i).1 (w i).2 -
                      ∑ q, (VZ.joint PU).pmf q * infoDens PU VZ q.1 q.2)
                  then (Bridge.iidDist (VZ.joint PU) (n + 1)).pmf w else 0 := by
            rw [← Fintype.sum_prod_type', Finset.mul_sum]
            rw [Fintype.sum_equiv ePairZ.symm _ (fun w =>
              (Bridge.iidDist (VZ.joint PU) (n + 1)).pmf w *
                (if τZ < ∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2
                 then Real.log (1 + Real.exp (∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2)) else 0))
              (fun p => by
                change (Bridge.iidDist PU (n + 1)).pmf p.1 * (VZ.power (n + 1)).trans p.1 p.2 *
                    (if τZ < infoDensN PU VZ p.1 p.2 then Real.log (1 + Real.exp (infoDensN PU VZ p.1 p.2)) else 0) =
                  (Bridge.iidDist (VZ.joint PU) (n + 1)).pmf (fun i => (p.1 i, p.2 i)) *
                    (if τZ < ∑ i : Fin (n + 1), infoDens PU VZ (p.1 i) (p.2 i)
                     then Real.log (1 + Real.exp (∑ i : Fin (n + 1), infoDens PU VZ (p.1 i) (p.2 i))) else 0)
                simp only [Bridge.iidDist, DMC.power, DMC.joint, infoDensN, Finset.prod_mul_distrib]; rfl)]
            refine Finset.sum_le_sum fun w _ => ?_
            by_cases hw : (Bridge.iidDist (VZ.joint PU) (n + 1)).pmf w ≤ 0
            · have h0 : (Bridge.iidDist (VZ.joint PU) (n + 1)).pmf w = 0 :=
                le_antisymm hw ((Bridge.iidDist (VZ.joint PU) (n + 1)).nonneg w)
              simp [h0]
            · push Not at hw
              by_cases hτ : τZ < ∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2
              · have hdev : (ε / 4) * s n ≤ ∑ i : Fin (n + 1), (infoDens PU VZ (w i).1 (w i).2 -
                    ∑ q, (VZ.joint PU).pmf q * infoDens PU VZ q.1 q.2) := by
                  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                  dsimp only [τZ] at hτ; linarith
                rw [if_pos hτ, if_pos hdev]
                -- `log(1 + exp(∑ infoDens)) ≤ (n+1) * MZ + 1`
                have hsum_bd : ∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2 ≤ ((n + 1 : ℕ) : ℝ) * MZ := by
                  have h1 : ∀ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2 ≤ MZ := fun i => by
                    have hwi : 0 < (VZ.joint PU).pmf (w i) := by
                      by_contra h; push Not at h
                      have h0 : (VZ.joint PU).pmf (w i) = 0 := le_antisymm h ((VZ.joint PU).nonneg _)
                      have hp0 : (Bridge.iidDist (VZ.joint PU) (n + 1)).pmf w = 0 :=
                        Finset.prod_eq_zero (Finset.mem_univ i) h0
                      linarith
                    exact (abs_le.mp (hbdZ (w i) hwi)).2
                  calc (∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2)
                      ≤ ∑ _i : Fin (n + 1), MZ := Finset.sum_le_sum fun i _ => h1 i
                    _ = ((n + 1 : ℕ) : ℝ) * MZ := by simp
                have hlog_bd : Real.log (1 + Real.exp (∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2)) ≤
                    ((n + 1 : ℕ) : ℝ) * MZ + 1 := by
                  have h1 : 1 + Real.exp (∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2) ≤
                      Real.exp (((n + 1 : ℕ) : ℝ) * MZ + 1) := by
                    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                    have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * MZ := by positivity
                    have hge1 : (1 : ℝ) ≤ Real.exp (((n + 1 : ℕ) : ℝ) * MZ) := Real.one_le_exp hnn
                    rw [Real.exp_add]
                    have he_le : Real.exp (∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2) ≤
                        Real.exp (((n + 1 : ℕ) : ℝ) * MZ) := Real.exp_le_exp.mpr hsum_bd
                    nlinarith
                  calc Real.log (1 + Real.exp (∑ i : Fin (n + 1), infoDens PU VZ (w i).1 (w i).2))
                      ≤ Real.log (Real.exp (((n + 1 : ℕ) : ℝ) * MZ + 1)) :=
                        Real.log_le_log (by positivity) h1
                    _ = ((n + 1 : ℕ) : ℝ) * MZ + 1 := Real.log_exp _
                nlinarith [hw]
              · rw [if_neg hτ, mul_zero]
                split_ifs <;> positivity
          refine htail_le.trans ?_
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hs_pos : 0 < s n := Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ)
          have hbern := bernstein_iid_upper (VZ.joint PU) (fun p => infoDens PU VZ p.1 p.2)
            hMZ_pos (mul_nonneg hCZ_pos.le (hα_nn n)) hbdZ hvarZ (n + 1)
            (mul_pos (div_pos hε0 (by norm_num : (0 : ℝ) < 4)) hs_pos)
          exact hbern.trans hbZ
      -- 3) Total expected KL `E[D(R_cb ‖ Q_0^n)] ≤ δ * (1 - gapG / 2)`
      have hE_kl : (∑ cb, (singleCBDist PU (n + 1) (M n) (KS n)).pmf cb *
          klNats (singleCBOut VZ (hM n) (hKS n) cb) (Bridge.iidDist (dmcRow WZ x0) (n + 1))) ≤
          δ * (1 - gapG / 2) := by
        have hacVZ : ∀ u, AbsCont (dmcRow VZ u) (dmcRow WZ x0) := fun u z hz => by
          simp only [dmcRow, VZ, dmcComp]
          exact Finset.sum_eq_zero fun x _ => by rw [show WZ.trans x z = 0 from hacZ x z hz, mul_zero]
        rw [singleCBDist_kl_decomp PU VZ (dmcRow WZ x0) hacVZ (hM n) (hKS n)]
        have hPZ_eq : outDist VZ PU = outDist WZ (outDist (profileK π) PU) := by
          apply probDist_ext; intro z
          simp only [outDist_pmf, VZ, dmcComp, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        have hαCKL : α n * CKL ≤ 1 / 2 := by
          have h1 : α n ≤ 1 / (2 * CKL) := hαle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          calc α n * CKL ≤ (1 / (2 * CKL)) * CKL := mul_le_mul_of_nonneg_right h1 hCKL_pos.le
            _ = 1 / 2 := by field_simp [hCKL_pos.ne']
        have hklZ := hKL_ub (α n) (hα_nn n) (hα_wt n hn) hαCKL
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hnα : ((n + 1 : ℕ) : ℝ) * α n = s n := by dsimp only [α]; field_simp [hn_pos.ne']
        have hnsq : ((n + 1 : ℕ) : ℝ) * (α n) ^ 2 = δ := by
          have hsq : (s n) ^ 2 = ((n + 1 : ℕ) : ℝ) * δ := Real.sq_sqrt (mul_pos hn_pos hδ).le
          dsimp only [α]; field_simp [hn_pos.ne']; linarith
        have hnklZ : ((n + 1 : ℕ) : ℝ) * klNats (outDist VZ PU) (dmcRow WZ x0) ≤
            (δ / 2) * (GForm WZ x0 (bVec π) + gapG) := by
          rw [hPZ_eq]
          calc ((n + 1 : ℕ) : ℝ) * klNats (outDist WZ (outDist (profileK π) PU)) (dmcRow WZ x0)
              ≤ ((n + 1 : ℕ) : ℝ) * ((α n) ^ 2 / 2 * GForm WZ x0 (bVec π) + (α n) ^ 3 * CKL) :=
                mul_le_mul_of_nonneg_left hklZ hn_pos.le
            _ = (δ / 2) * GForm WZ x0 (bVec π) + s n * (α n) ^ 2 * CKL := by
                have h1 : ((n + 1 : ℕ) : ℝ) * ((α n) ^ 2 / 2) = δ / 2 := by linarith
                have h2 : ((n + 1 : ℕ) : ℝ) * (α n) ^ 3 = s n * (α n) ^ 2 := by
                  calc ((n + 1 : ℕ) : ℝ) * (α n) ^ 3 = (((n + 1 : ℕ) : ℝ) * α n) * (α n) ^ 2 := by ring
                    _ = s n * (α n) ^ 2 := by rw [hnα]
                rw [mul_add, ← mul_assoc, h1, ← mul_assoc, h2]
            _ ≤ (δ / 2) * (GForm WZ x0 (bVec π) + gapG) := hklZ_bd
        -- `(δ/2)(G + gapG) + (δ/2) gapG = (δ/2)(G + 2 gapG) = δ (1 - gapG) ≤ δ (1 - gapG/2)`
        dsimp only [gapG] at hnklZ hres_bd ⊢
        nlinarith [hE_res, hres_bd, hnklZ, hδ, hG]
      -- 4) Simultaneous Markov selection!
      have hgap_lt1 : gapG / 2 < 1 := by
        have hG_nn : 0 ≤ GForm WZ x0 (bVec π) := by
          unfold GForm
          refine Finset.sum_nonneg fun z _ => ?_
          split_ifs with hz
          · exact le_rfl
          · exact div_nonneg (sq_nonneg _) (lt_of_not_ge hz).le
        dsimp only [gapG]; linarith
      obtain ⟨cb, hcb_kl, hcb_err⟩ := simultaneous_markov (singleCBDist PU (n + 1) (M n) (KS n))
        (fun cb => klNats (singleCBOut VZ (hM n) (hKS n) cb) (Bridge.iidDist (dmcRow WZ x0) (n + 1)))
        (fun cb => singleCBErr PU VY (hM n) (τ n) cb)
        hδ (show 0 < gapG by dsimp only [gapG]; linarith) (by dsimp only [errUB]; positivity)
        (fun cb => klNats_nonneg _ _ (fun z hz => by
          change (singleCBOut VZ (hM n) (hKS n) cb).pmf z = 0
          unfold singleCBOut
          dsimp only
          have h0 : (∏ i : Fin (n + 1), WZ.trans x0 (z i)) = 0 := hz
          obtain ⟨i0, _, hi0⟩ := Finset.prod_eq_zero_iff.mp h0
          rw [mul_eq_zero]; right
          refine Finset.sum_eq_zero fun a _ => ?_
          exact Finset.prod_eq_zero (Finset.mem_univ i0) (by
            simp only [VZ, dmcComp]
            exact Finset.sum_eq_zero fun x _ => by rw [show WZ.trans x (z i0) = 0 from hacZ x (z i0) hi0, mul_zero])))
        (fun cb => singleCBErr_nonneg PU VY (hM n) (τ n) cb)
        (by rw [mul_comm]; exact hE_kl) hE_err
      refine ⟨cb, fun _ => ⟨?_, hcb_kl⟩⟩
      rw [hPU_eq]
      exact hcb_err
    · exact ⟨fun _ _ => none, fun h => absurd h hn⟩
  choose cb hcb using hexists
  refine ⟨N0, M, KS, hM, hKS, cb, τ, PU_seq, ?_, ?_, ?_, ?_, fun n hn => (hcb n hn).2⟩
  · intro hk0 n; dsimp only [KS]; rw [if_pos (Or.inr hk0)]
  · intro n hn
    dsimp only [M]; rw [if_neg (not_lt.mpr hn)]
    exact ⟨Nat.floor_le (Real.exp_pos _).le, by linarith [Nat.lt_floor_add_one (Real.exp ((BFunc WY x0 π - ε) * s n))]⟩
  · intro n hn
    dsimp only [KS]
    split_ifs with h
    · exact Real.one_le_exp (mul_nonneg hk (Real.sqrt_nonneg _))
    · exact Nat.floor_le (Real.exp_pos _).le
  · -- `singleCBErr → 0` by squeeze against `(4 / gapG) * errUB n`
    have htop : Tendsto (fun n => (4 / gapG) * errUB n) atTop (𝓝 0) := by
      simpa using herrUB_zero.const_mul (4 / gapG)
    refine squeeze_zero' ?_ ?_ htop
    · exact Filter.Eventually.of_forall fun n => singleCBErr_nonneg (PU_seq n) VY (hM n) (τ n) (cb n)
    · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      exact (hcb n hn).1

/-- Single-user memoryless channel-prefix achievability (for Theorem 3):
    any strict profile `π` with `G(b(π)) < 2`, `B_Y(π) > 0`, `B_Y(π) + k > B_Z(π)`
    achieves `(0, B_Y(π)) ∈ Cstoch WY WY WZ x0 δ k`. -/
theorem single_layer_prefix_achievable {x0 : X}
    (WY : DMC X Y) (WZ : DMC X Z)
    (hacY : ∀ x, AbsCont (dmcRow WY x) (dmcRow WY x0))
    (hacZ : ∀ x, AbsCont (dmcRow WZ x) (dmcRow WZ x0))
    {δ k : ℝ} (hδ : 0 < δ) (hk : 0 ≤ k)
    (π : Profile X x0) (hπ : StrictProfile π)
    (hG : GForm WZ x0 (bVec π) < 2)
    (hBY_pos : 0 < BFunc WY x0 π)
    (hres : BFunc WZ x0 π < BFunc WY x0 π + k) :
    (0, BFunc WY x0 π) ∈ Cstoch WY WY WZ x0 δ k := by
  -- Show `(0, B_Y(π) - ε) ∈ Cstoch` for all sufficiently small `ε > 0`, then pass to closure!
  rw [Cstoch, Metric.mem_closure_iff]
  intro r hr
  let ε : ℝ := min (r / 2) (min (BFunc WY x0 π / 8) ((BFunc WY x0 π + k - BFunc WZ x0 π) / 8))
  have hε0 : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε1 : ε < BFunc WY x0 π / 4 := by
    have : ε ≤ BFunc WY x0 π / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hε2 : ε < (BFunc WY x0 π + k - BFunc WZ x0 π) / 4 := by
    have : ε ≤ (BFunc WY x0 π + k - BFunc WZ x0 π) / 8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  obtain ⟨N0, M, KS, hM, hKS, cb, τ, PU_seq, hk0_eq, hM_bds, hKS_le, herr_zero, hkl_le⟩ :=
    profile_single_layer_exists π hπ WY WZ hacY hacZ hδ hk hG hBY_pos hres hε0 hε1 hε2
  refine ⟨(0, BFunc WY x0 π - ε), ?_, ?_⟩
  · -- Construct `StochBCCode` sequence achieving `(0, B_Y(π) - ε)`
    refine ⟨le_rfl, by linarith, ?_⟩
    let codes : ∀ n : ℕ, StochBCCode X Y Y (n + 1) := fun n =>
      if h : n ≥ N0 then
        { M1 := 1
          M2 := M n
          KS := KS n
          hM1 := one_pos
          hM2 := hM n
          hKS := hKS n
          keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩
          enc := { trans := fun a x => ((profileK π).power (n + 1)).trans (cb n (a.2.1, a.2.2)) x
                   nonneg := fun a x => ((profileK π).power (n + 1)).nonneg _ _
                   sum_one := fun a => ((profileK π).power (n + 1)).sum_one _ }
          dec1 := fun _ => ⟨0, one_pos⟩
          dec2 := cloudDecoder (PU_seq n) (dmcComp (profileK π) WY) (hM n) (τ n) (cb n) }
      else
        { M1 := 1, M2 := 1, KS := 1, hM1 := one_pos, hM2 := one_pos, hKS := one_pos,
          keyDist := pointMass 0,
          enc := { trans := fun _ x => if x = (fun _ => x0) then 1 else 0
                   nonneg := fun _ x => by split_ifs <;> linarith
                   sum_one := fun _ => by simp },
          dec1 := fun _ => 0, dec2 := fun _ => 0 }
    refine ⟨codes, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro hk0 n
      by_cases h : n ≥ N0
      · simp only [codes, dif_pos h]; exact hk0_eq hk0 n
      · simp only [codes, dif_neg h]
    · intro η hη
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      have hent_eq : entNats (codes n).keyDist = entNats (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩) :=
        congrArg (fun c : StochBCCode X Y Y (n + 1) => entNats c.keyDist) (dif_pos hn)
      rw [hent_eq]
      have hent : entNats (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩) ≤ Real.log (KS n : ℝ) := by
        rw [entNats_eq_sum]
        have hKSp : (0 : ℝ) < (KS n : ℝ) := Nat.cast_pos.mpr (hKS n)
        have hsum_eq : (∑ s : Fin (KS n),
            if (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf s ≤ 0 then 0
            else - (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf s *
                Real.log ((@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf s)) =
            ∑ _s : Fin (KS n), (1 / (KS n : ℝ)) * Real.log (KS n : ℝ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          have hp : 0 < (@ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩).pmf s := by
            simp only [ProbDist.uniform, Fintype.card_fin]
            exact one_div_pos.mpr hKSp
          rw [if_neg (not_le.mpr hp)]
          simp only [ProbDist.uniform, Fintype.card_fin, one_div, Real.log_inv]
          ring
        rw [hsum_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hKSp.ne']; exact le_rfl
      have hlog : Real.log (KS n : ℝ) ≤ k * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := by
        calc Real.log (KS n : ℝ) ≤ Real.log (Real.exp (k * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ))) :=
              Real.log_le_log (Nat.cast_pos.mpr (hKS n)) (hKS_le n hn)
          _ = k * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := Real.log_exp _
      nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
    · -- `errProb → 0`: for `n ≥ N0`, `err1 = 0` and `err2 = singleCBErr`!
      refine herr_zero.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop N0] with n hn
      simp only [codes, dif_pos hn]
      unfold StochBCCode.errProb StochBCCode.err1 StochBCCode.err2
      have herr1_zero : (∑ m1 : Fin 1, ∑ m2 : Fin (M n), ∑ s : Fin (KS n),
          ({ M1 := 1, M2 := M n, KS := KS n, hM1 := one_pos, hM2 := hM n, hKS := hKS n,
             keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩,
             enc := { trans := fun a x => ((profileK π).power (n + 1)).trans (cb n (a.2.1, a.2.2)) x
                      nonneg := fun a x => ((profileK π).power (n + 1)).nonneg _ _
                      sum_one := fun a => ((profileK π).power (n + 1)).sum_one _ },
             dec1 := fun _ => ⟨0, one_pos⟩,
             dec2 := cloudDecoder (PU_seq n) (dmcComp (profileK π) WY) (hM n) (τ n) (cb n) } : StochBCCode X Y Y (n + 1)).msgKeyDist.pmf (m1, m2, s) *
            ∑ y : Fin (n + 1) → Y,
              if (⟨0, one_pos⟩ : Fin 1) ≠ m1 then
                (dmcComp { trans := fun a x => ((profileK π).power (n + 1)).trans (cb n (a.2.1, a.2.2)) x
                           nonneg := fun a x => ((profileK π).power (n + 1)).nonneg _ _
                           sum_one := fun a => ((profileK π).power (n + 1)).sum_one _ } (WY.power (n + 1))).trans (m1, m2, s) y
              else 0) = 0 := by
        refine Finset.sum_eq_zero fun m1 _ => Finset.sum_eq_zero fun m2 _ => Finset.sum_eq_zero fun s _ => ?_
        have hm1 : (⟨0, one_pos⟩ : Fin 1) = m1 := Subsingleton.elim _ _
        simp [hm1]
      dsimp only at herr1_zero ⊢
      rw [herr1_zero, zero_add]
      unfold singleCBErr
      simp only [Fin.sum_univ_one, StochBCCode.msgKeyDist, ProbDist.prod, ProbDist.uniform,
        Fintype.card_fin, Nat.cast_one, div_one, one_mul, dmcComp]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m2 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hMp : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr (hM n)
      have hKSp : (0 : ℝ) < (KS n : ℝ) := Nat.cast_pos.mpr (hKS n)
      by_cases hc : cloudDecoder (PU_seq n) (dmcComp (profileK π) WY) (hM n) (τ n) (cb n) (y, s) = m2
      · simp only [dmcComp] at hc; simp [hc]
      · simp only [dmcComp] at hc
        simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte]
        have hcomp := dmc_power_comp (profileK π) WY (n + 1) (cb n (m2, s)) y
        simp only [dmcComp] at hcomp
        rw [hcomp]
        field_simp [hMp.ne', hKSp.ne']
    · -- `klNats (outputDist WZ) Q0^{n+1} ≤ δ` for all `n`
      intro n
      by_cases hn : n ≥ N0
      · simp only [codes, dif_pos hn]
        have hout_eq : (StochBCCode.outputDist
            ({ M1 := 1, M2 := M n, KS := KS n, hM1 := one_pos, hM2 := hM n, hKS := hKS n,
               keyDist := @ProbDist.uniform (Fin (KS n)) _ ⟨⟨0, hKS n⟩⟩,
               enc := { trans := fun a x => ((profileK π).power (n + 1)).trans (cb n (a.2.1, a.2.2)) x
                        nonneg := fun a x => ((profileK π).power (n + 1)).nonneg _ _
                        sum_one := fun a => ((profileK π).power (n + 1)).sum_one _ },
               dec1 := fun _ => ⟨0, one_pos⟩,
               dec2 := cloudDecoder (PU_seq n) (dmcComp (profileK π) WY) (hM n) (τ n) (cb n) } : StochBCCode X Y Y (n + 1)) WZ) =
            singleCBOut (dmcComp (profileK π) WZ) (hM n) (hKS n) (cb n) := by
          apply probDist_ext; intro z
          simp only [StochBCCode.outputDist, StochBCCode.inputDist, StochBCCode.msgKeyDist,
            ProbDist.prod, outDist_pmf, singleCBOut, ProbDist.uniform, Fintype.card_fin]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Fintype.sum_prod_type]
          simp only [Fin.sum_univ_one, Nat.cast_one, div_one, one_mul]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← dmc_power_comp (profileK π) WZ (n + 1) (cb n a) z, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
        rw [hout_eq]
        exact hkl_le n hn
      · simp only [codes, dif_neg hn]
        have hout0 : (StochBCCode.outputDist
            ({ M1 := 1, M2 := 1, KS := 1, hM1 := one_pos, hM2 := one_pos, hKS := one_pos,
               keyDist := pointMass 0,
               enc := { trans := fun _ x => if x = (fun _ => x0) then 1 else 0
                        nonneg := fun _ x => by split_ifs <;> linarith
                        sum_one := fun _ => by simp },
               dec1 := fun _ => 0, dec2 := fun _ => 0 } : StochBCCode X Y Y (n + 1)) WZ) = Bridge.iidDist (dmcRow WZ x0) (n + 1) := by
          apply probDist_ext; intro z
          simp only [StochBCCode.outputDist, StochBCCode.inputDist, outDist_pmf, Bridge.iidDist, DMC.power, dmcRow]
          rw [Finset.sum_eq_single (fun _ => x0)]
          · simp only [↓reduceIte, mul_one, ProbDist.sum_one, one_mul]
          · intro x _ hx; simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hout0, klNats_self]; exact hδ.le
    · -- `M1` rate bound (for `L1 = 0`)
      intro η hη
      filter_upwards with n
      have hM1_eq : (codes n).M1 = 1 := by
        by_cases h : n ≥ N0
        · simp only [codes, dif_pos h]
        · simp only [codes, dif_neg h]
      rw [hM1_eq, Nat.cast_one, Real.log_one]
      nlinarith [Real.sqrt_nonneg (((n + 1 : ℕ) : ℝ) * δ)]
    · -- `M2` rate bound (for `L2 = B_Y(π) - ε`)
      intro η hη
      have hev_log2 : ∀ᶠ n : ℕ in atTop, Real.log 2 ≤ η * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) := by
        have hs_top : Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hδ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
        exact (hs_top.const_mul_atTop hη).eventually (Filter.eventually_ge_atTop (Real.log 2))
      have hev_big : ∀ᶠ n : ℕ in atTop, (2 : ℝ) ≤ Real.exp ((BFunc WY x0 π - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) := by
        have hs_top : Tendsto (fun n : ℕ => Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const hδ ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
        exact (Real.tendsto_exp_atTop.comp (hs_top.const_mul_atTop (by linarith))).eventually (Filter.eventually_ge_atTop 2)
      filter_upwards [Filter.eventually_ge_atTop N0, hev_log2, hev_big] with n hn hlog2 hbig
      have hM2_eq : (codes n).M2 = M n := by dsimp only [codes]; rw [dif_pos hn]
      rw [hM2_eq]
      have hgt : Real.exp ((BFunc WY x0 π - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) / 2 ≤ (M n : ℝ) := by
        linarith [(hM_bds n hn).2]
      calc (BFunc WY x0 π - ε - η) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)
          ≤ (BFunc WY x0 π - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ) - Real.log 2 := by linarith
        _ = Real.log (Real.exp ((BFunc WY x0 π - ε) * Real.sqrt (((n + 1 : ℕ) : ℝ) * δ)) / 2) := by
            rw [Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
        _ ≤ Real.log (M n : ℝ) := Real.log_le_log (by positivity) hgt
  · -- Distance `< r`
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_sub_cancel, abs_of_pos hε0]
    have : ε ≤ r / 2 := min_le_left _ _
    exact max_lt hr (by linarith)

end AchievabilityEngine

end InfoTheory.PaperProofs.CovertBroadcastSquareRootRegion
