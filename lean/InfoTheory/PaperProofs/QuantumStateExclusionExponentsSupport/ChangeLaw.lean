module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Diagonal
public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.FixedPoint

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Finset Real Filter Topology
variable {J X : Type} [Fintype J] [Fintype X]
variable {P q l : J → ℝ} {R S : ℝ} {n : ℕ}

theorem poly_small {ε : ℝ} (hε : 0 < ε) (d : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (n+1:ℝ)^d ≤ exp (n*ε) := by
  by_cases hc : 0 < C
  · have ht : Tendsto (fun n : ℕ => log C / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hs : Tendsto (fun n : ℕ => (2*d:ℝ)/√(n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hk := ht.add hs
    rw [add_zero] at hk
    filter_upwards [hk.eventually (gt_mem_nhds hε),eventually_gt_atTop 0] with n h hn
    have hn' : 0 < (n:ℝ) := by positivity
    have he : log (n+1:ℝ) ≤ 2*√(n:ℝ) := by
      have hh := log_le_sub_one_of_pos (show 0 < √(n+1:ℝ) by positivity)
      rw [log_sqrt (by positivity)] at hh
      have hv : √(n+1:ℝ) ≤ √(n:ℝ)+1 :=
        (sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_sqrt hn'.le,sqrt_nonneg (n:ℝ)]⟩)
      linarith
    have hl : 2*(d:ℝ)/√(n:ℝ) = 2*d*√(n:ℝ)/n := by
      rw [div_eq_div_iff (by positivity) hn'.ne']
      nlinarith [congrArg (fun x : ℝ => 2*d*x) (sq_sqrt hn'.le)]
    change log C / (n:ℝ) + 2*d/√(n:ℝ) < ε at h
    rw [hl, ← add_div, div_lt_iff₀ hn'] at h
    rw [← log_le_log_iff (by positivity) (exp_pos _), log_exp, log_mul hc.ne' (by positivity),
      log_pow]
    linarith only [h,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)]
  · exact Eventually.of_forall fun n =>
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) (by positivity)).trans (exp_pos _).le

def centered (q f : J → ℝ) (j : J) := f j - average q f

theorem centered_sum (hq : law q) (f : J → ℝ) : ∑ j, q j * centered q f j = 0 := by
  simp [centered,mul_sub,sum_sub_distrib,← sum_mul,hq.2,average]

theorem centered_total (q f : J → ℝ) (i : Fin n → J) :
    total (centered q f) i = total f i - n * average q f := by
  simp [total,centered,sum_sub_distrib]

def fluct (q : J → ℝ) (H : X → J → ℝ) (i : Fin n → J) :=
  ∑ x, |total (centered q (H x)) i|

theorem fluct_ge (q : J → ℝ) (H : X → J → ℝ) (x : X) (i : Fin n → J) :
    total (H x) i - n * average q (H x) ≤ fluct q H i := by
  rw [← centered_total]
  exact (le_abs_self _).trans (single_le_sum (f := fun x => |total (centered q (H x)) i|)
    (fun _ _ => abs_nonneg _) (mem_univ x))

theorem fluct_budget (hq : law q) (H : X → J → ℝ) :
    ∃ V : ℝ, ∀ n : ℕ, ∑ i : Fin n → J, mass q i * fluct q H i ≤ √(n:ℝ) * V := by
  refine ⟨∑ x, √(∑ j, q j * (centered q (H x) j)^2),fun n => ?_⟩
  simp only [fluct,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← sqrt_mul (by positivity)]
  exact abs_moment hq (centered_sum hq _) n

/-- Simultaneous deviations under an arbitrary auxiliary law. Jensen
costs only exp(O(√n)), without any lower estimate for type sizes. -/
theorem laplace_lower (hq : law q) (H : X → J → ℝ)
    (g : ∀ n : ℕ, (Fin n → J) → ℝ) (A : ℝ) (d : ℕ) (C : ℝ) (hc : 0 < C)
    (hh : ∀ n : ℕ, 0 < n → ∀ i, mass q i * exp (-(n*A) - fluct q H i) ≤
      C*(n+1:ℝ)^d * g n i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, exp (-n*(A+ε)) ≤ ∑ i, g n i := by
  obtain ⟨V,hv⟩ := fluct_budget hq H
  have ht : Tendsto (fun n : ℕ => V / √(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hd := half_pos hε
  filter_upwards [poly_small hd d C, ht.eventually (gt_mem_nhds hd),eventually_gt_atTop 0]
    with n hn hk h₀
  have hs : 0 < (n:ℝ) := by positivity
  have hr : √(n:ℝ)*V ≤ n*(ε/2) := by
    change V/√(n:ℝ) < ε/2 at hk
    rw [div_lt_iff₀ (by positivity)] at hk
    nlinarith [mul_le_mul_of_nonneg_left hk.le (sqrt_nonneg (n:ℝ)),
      congrArg (fun x : ℝ => ε*x) (sq_sqrt hs.le)]
  apply le_of_mul_le_mul_left _ (show 0 < C*(n+1:ℝ)^d by positivity)
  calc
    _ ≤ exp (n*(ε/2)) * exp (-n*(A+ε)) :=
      mul_le_mul_of_nonneg_right hn (exp_pos _).le
    _ ≤ exp (-(n*A)) * exp (-(√(n:ℝ)*V)) := by
      rw [← exp_add,← exp_add,exp_le_exp]; linarith
    _ ≤ exp (-(n*A)) * ∑ i : Fin n → J, mass q i * exp (-fluct q H i) :=
      mul_le_mul_of_nonneg_left (exp_expectation (mass_law hq n) (hv n)) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [mul_left_comm,← exp_add, ← sub_eq_add_neg]
      exact hh n h₀ i

def likelihood (q P : J → ℝ) (j : J) := log (q j) - log (P j)

theorem change_likelihood (hq : law q) (hs : supported q P) {i : Fin n → J} (hi : 0 < mass q i) :
    mass q i = mass P i * exp (total (likelihood q P) i) := by
  have hk k : 0 < q (i k) := (hq.1 _).lt_of_ne (fun hz =>
    hi.ne' (prod_eq_zero (mem_univ k) hz.symm))
  simp only [mass,total,likelihood,exp_sum,← prod_mul_distrib]
  exact prod_congr rfl fun k _ => by
    rw [exp_sub,exp_log (hk k),exp_log (hs _ (hk k)),mul_div_cancel₀ _ (hs _ (hk k)).ne']

omit [Fintype J] in
theorem mass_lower {i : Fin n → J} (l : J → ℝ) (hp : ∀ k, 0 < l (i k)) :
    mass l i = exp (total (fun j => log (l j)) i) := by
  simp only [mass,total,exp_sum]
  exact prod_congr rfl fun k _ => (exp_log (hp k)).symm

theorem avg_likelihood (q P : J → ℝ) : average q (likelihood q P) = divergence q P := rfl

theorem avg_diff (q f g : J → ℝ) :
    average q (fun j => f j - g j) = average q f - average q g := by
  simp [average,mul_sub,sum_sub_distrib]

omit [Fintype J] in
theorem total_diff (f g : J → ℝ) (i : Fin n → J) :
    total (fun j => f j - g j) i = total f i - total g i := by
  simp [total,sum_sub_distrib]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
