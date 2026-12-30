module
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Oversampled
public import InfoTheory.PaperProofs.AperiodicAmbiguitySharpBoundsSupport.Alltop

/-! Exact discrete polynomial certificates for parabolic weights. Inner and outer
antidifferences are supplied explicitly and checked by ring identities. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
open Finset Filter
open scoped Topology

variable {N K Q : ℕ}

def parabola (n a : ℝ) := (a+1/2)*(n-1/2-a)

def trial (N : ℕ) (a : Fin N) := parabola N a.val

theorem trial_nonneg (a : Fin N) : 0 ≤ trial N a := by
  have h : (a.val : ℝ) + 1 ≤ N := by exact_mod_cast a.isLt
  unfold trial parabola
  exact mul_nonneg (by positivity) (by linarith)

def kern (n : ℝ) (p : ℕ) (i j : ℕ) :=
  parabola n i * parabola n j * (n - |(i : ℝ)-j|)^p

theorem S_range (N p : ℕ) :
    S (trial N) N p = ∑ i ∈ range N, ∑ j ∈ range N, kern N p i j := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold S weighted
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  have h : ((i.val : ℤ) - j.val).natAbs ≤ N := by omega
  simp [kern, trial, overlap, Nat.cast_sub h]

theorem kernel_step (n : ℝ) (p a : ℕ) :
    (∑ i ∈ range (a+1), ∑ j ∈ range (a+1), kern n p i j) =
    (∑ i ∈ range a, ∑ j ∈ range a, kern n p i j) +
      parabola n a * (2 * (∑ j ∈ range a, parabola n j * (n-a+j)^p) +
      n^p * parabola n a) := by
  have he (j : ℕ) (hj : j ∈ range a) :
      kern n p a j = parabola n a * (parabola n j * (n-a+j)^p) := by
    have hh : (j : ℝ) ≤ a := by exact_mod_cast (mem_range.mp hj).le
    rw [kern, abs_of_nonneg (sub_nonneg.mpr hh), sub_sub_eq_add_sub, add_sub_right_comm,
      mul_assoc]
  have hs : (∑ j ∈ range a, kern n p a j) =
      parabola n a * (∑ j ∈ range a, parabola n j * (n-a+j)^p) := by
    rw [mul_sum]
    exact sum_congr rfl he
  have hsym (i : ℕ) : kern n p i a = kern n p a i := by
    unfold kern
    rw [abs_sub_comm, mul_comm (parabola n i)]
  rw [sum_range_succ]
  simp_rw [sum_range_succ, hsym, sum_add_distrib, hs]
  simp only [kern, sub_self, abs_zero, sub_zero]
  ring

theorem trial_sq (N : ℕ) :
    squares (trial N) = N * (8*(N : ℝ)^4+7)/240 := by
  let G := fun n b : ℝ => b*(48*b^4 - 120*b^3*n + 80*b^2*n^2 - 40*b^2 + 60*b*n - 20*n^2 + 7)/240
  have hh (n : ℝ) (b : ℕ) : (∑ i ∈ range b, parabola n i ^ 2) = G n b := by
    induction b with
    | zero => simp [G]
    | succ b ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      unfold G parabola
      ring
  unfold squares trial
  rw [Fin.sum_univ_eq_sum_range (fun j => parabola N j ^ 2), hh]
  unfold G
  ring

theorem trial_S1 (N : ℕ) :
    S (trial N) N 1 = (let n : ℝ := N; n*(104*n^6 + 98*n^4 + 56*n^2 + 57)/5040) := by
  let H := fun n a b : ℝ => b*(8*a*b^2 - 12*a*b*n - 2*a - 6*b^3 + 4*b^2 + 12*b*n^2 - 6*b*n + 3*b - 1)/24
  let G := fun n b : ℝ => -b*(120*b^6 - 980*b^5*n + 2016*b^4*n^2 - 378*b^4 - 1260*b^3*n^3 + 1120*b^3*n - 840*b^2*n^2 + 315*b^2 - 455*b*n + 84*n^2 - 57)/5040
  have hH (n a : ℝ) (b : ℕ) :
      (∑ j ∈ range b, parabola n j * (n-a+j)^1) = H n a b := by
    induction b with
    | zero => simp [H]
    | succ b ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      unfold H parabola
      ring
  have hG (n : ℝ) (b : ℕ) :
      (∑ i ∈ range b, ∑ j ∈ range b, kern n 1 i j) = G n b := by
    induction b with
    | zero => simp [G]
    | succ b ih =>
      rw [kernel_step, ih, hH, Nat.cast_succ]
      unfold G H parabola
      ring
  rw [S_range, hG]
  unfold G
  ring

theorem trial_S2 (N : ℕ) :
    S (trial N) N 2 = (let n : ℝ := N; n^2*(164*n^6 + 196*n^4 + 91*n^2 + 179)/10080) := by
  let H := fun n a b : ℝ => -b*(40*a^2*b^2 - 60*a^2*b*n - 10*a^2 - 60*a*b^3 + 40*a*b^2 + 120*a*b*n^2 - 60*a*b*n + 30*a*b - 10*a + 24*b^4 + 30*b^3*n - 30*b^3 - 40*b^2*n^2 - 10*b^2 - 60*b*n^3 + 60*b*n^2 - 30*b*n + 15*b + 10*n^2 + 1)/120
  let G := fun n b : ℝ => b*(84*b^7 - 816*b^6*n + 3080*b^5*n^2 - 196*b^5 - 4704*b^4*n^3 + 1932*b^4*n + 2520*b^3*n^4 - 4060*b^3*n^2 + 161*b^3 + 2520*b^2*n^3 - 1344*b^2*n + 1610*b*n^2 - 49*b - 336*n^3 + 228*n)/10080
  have hH (n a : ℝ) (b : ℕ) :
      (∑ j ∈ range b, parabola n j * (n-a+j)^2) = H n a b := by
    induction b with
    | zero => simp [H]
    | succ b ih =>
      rw [sum_range_succ, ih, Nat.cast_succ]
      unfold H parabola
      ring
  have hG (n : ℝ) (b : ℕ) :
      (∑ i ∈ range b, ∑ j ∈ range b, kern n 2 i j) = G n b := by
    induction b with
    | zero => simp [G]
    | succ b ih =>
      rw [kernel_step, ih, hH, Nat.cast_succ]
      unfold G H parabola
      ring
  rw [S_range, hG]
  unfold G
  ring

theorem finite_checks {D : Set Circle} [NeZero Q] :
    (6 ≤ Q → domain Q ⊆ D →
      3701/3639 ≤ dopplerTheta 2 3 3 D ^ 2 / 3 ∧
      1.008482 ≤ dopplerTheta 2 3 3 D / Real.sqrt 3) ∧
    (20 ≤ Q → domain Q ⊆ D → 1.013374 ≤ dopplerTheta 2 10 10 D / Real.sqrt 10) ∧
    (24 ≤ Q → domain Q ⊆ D → 1.014039 ≤ dopplerTheta 2 12 12 D / Real.sqrt 12) := by
  have hn (n : ℕ) [NeZero n] : 0 ≤ dopplerTheta 2 n n D := by
    let _ : Nonempty (Family 2 n) := ⟨flat 2 n⟩
    exact le_ciInf (fun F => doppler_nonneg F _ _)
  have hs (n : ℕ) [NeZero n] (hq : 2*n ≤ Q) (hD : domain Q ⊆ D)
      (hd : 0 < 2 * S (trial n) n 1 - n * squares (trial n)) :=
    oversampled_quartic (K := 2) (N := n) (Z := n) (Or.inl (le_refl _)) hq hD
      trial_nonneg (by simpa using hd)
  have hc (n : ℕ) [NeZero n] (c : ℝ) (h : c^2 * n ≤ dopplerTheta 2 n n D ^ 2) :
      c ≤ dopplerTheta 2 n n D / Real.sqrt n := by
    have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mpr
    apply le_of_sq_le_sq _ (hn _)
    rwa [mul_pow, Real.sq_sqrt hp.le]
  refine ⟨?_, ?_, ?_⟩
  · intro hq hd
    have h := hs 3 hq hd (by rw [trial_S1, trial_sq]; norm_num)
    rw [trial_S1, trial_S2, trial_sq] at h
    norm_num at h
    exact ⟨by linarith, hc 3 _ (by linarith)⟩
  · intro hq hd
    have h := hs 10 hq hd (by rw [trial_S1, trial_sq]; norm_num)
    rw [trial_S1, trial_S2, trial_sq] at h
    norm_num at h
    exact hc 10 _ (by linarith)
  · intro hq hd
    have h := hs 12 hq hd (by rw [trial_S1, trial_sq]; norm_num)
    rw [trial_S1, trial_S2, trial_sq] at h
    norm_num at h
    exact hc 12 _ (by linarith)

def W (x : ℝ) := (8+7*x^4)/240
def A (x : ℝ) := (104+98*x^2+56*x^4+57*x^6)/5040
def B (x : ℝ) := (164+196*x^2+91*x^4+179*x^6)/10080

def denom (k x : ℝ) := k * A x - x * W x
def numer (k x y : ℝ) := k * (2*B x - x*A x) - y*W x

theorem power_scaling (N : ℕ) [NeZero N] :
    squares (trial N) = (N : ℝ)^5 * W (1/N) ∧
    S (trial N) N 1 = (N : ℝ)^7 * A (1/N) ∧
    S (trial N) N 2 = (N : ℝ)^8 * B (1/N) := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [trial_S1, trial_S2, trial_sq]
  unfold W A B
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

def trialRatio (K N : ℕ) (c : ℝ) :=
  (K * (2 * S (trial N) N 2 - S (trial N) N 1) - c * squares (trial N)) /
    (K * S (trial N) N 1 - N * squares (trial N))

theorem asymptotic_trial (K : ℕ) [NeZero K] (f : ℕ → ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) (hf : ∀ n : ℕ, 2 ≤ n → 0 ≤ f n)
    (hb : ∀ n : ℕ, 2 ≤ n → 0 < K * S (trial n) n 1 - n * squares (trial n) →
      trialRatio K n (g (1/n) * (n : ℝ)^3) ≤ f n ^ 2) :
    liminfGe (fun n => f n / Real.sqrt n)
      (Real.sqrt ((41 - 42*g 0/K)/26)) := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hd : 0 < denom K 0 := by unfold denom; rw [zero_mul, sub_zero]; exact mul_pos hk (by norm_num [A])
  have he : numer K 0 (g 0) / denom K 0 = (41 - 42*g 0/K)/26 := by
    norm_num [numer, denom, A, B, W]
    field_simp
    ring
  have h₁ : Continuous (denom K) := by unfold denom W A; fun_prop
  have h₂ : Continuous (fun x => numer K x (g x)) := by unfold numer W A B; fun_prop
  have ht := (h₂.continuousAt (x := 0)).div (h₁.continuousAt (x := 0)) hd.ne'
  have hz : Tendsto (fun n : ℕ => 1/(n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  intro t h
  rw [← he] at h
  filter_upwards [(ht.tendsto.comp hz).sqrt.eventually (lt_mem_nhds h),
    ((h₁.tendsto _).comp hz).eventually (lt_mem_nhds hd), eventually_ge_atTop 2] with n h' hp hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let _ : NeZero n := ⟨by omega⟩
  let x : ℝ := 1/n
  change 0 < denom K x at hp
  obtain ⟨hw,ha,hb'⟩ := power_scaling n
  have hd' : K * S (trial n) n 1 - n * squares (trial n) = n^7 * denom K x := by
    rw [ha, hw]
    unfold denom x
    field_simp
  have hr := hb n hn (hd'.symm ▸ mul_pos (by positivity) hp)
  unfold trialRatio at hr
  rw [hd', show K * (2 * S (trial n) n 2 - S (trial n) n 1) -
      g (1/n) * (n : ℝ)^3 * squares (trial n) = n^8 * numer K x (g x) by
        rw [hb', ha, hw]; unfold numer x; field_simp] at hr
  apply lt_of_lt_of_le h'
  change Real.sqrt (numer K x (g x) / denom K x) ≤ _
  rw [Real.sqrt_le_iff, div_pow, Real.sq_sqrt hn'.le]
  refine ⟨div_nonneg (hf n hn) (by positivity), ?_⟩
  apply le_trans _ (div_le_div_of_nonneg_right hr hn'.le)
  exact le_of_eq (by field_simp)

def discrete (K N Z : ℕ) := if h : N = 0 then 0 else
  let _ : NeZero N := ⟨h⟩
  theta K N Z

theorem parabolic_closed (hK : 3 ≤ K) :
    liminfGe (fun n => discrete K n n / Real.sqrt n)
      (Real.sqrt ((41-42/(K : ℝ))/26)) := by
  let _ : NeZero K := ⟨by omega⟩
  have hh := asymptotic_trial K (fun n => discrete K n n) (fun _ => 1) continuous_const
  simp only [mul_one, one_mul] at hh
  apply hh
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    let _ : Nonempty (Family K n) := ⟨flat K n⟩
    rw [discrete, dite_eq_right (by omega)]
    exact le_ciInf (fun F => peak_nonneg F n)
  · intro n hn hd
    let _ : NeZero n := ⟨by omega⟩
    have h₁ : S (trial n) n 1 = weighted (trial n) n (fun m => m) := by simp [S]
    have h₂ : weighted (trial n) n (P 2) = 2 * S (trial n) n 2 - S (trial n) n 1 := by
      simp only [S, weighted, P_two, pow_one, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    rw [h₁] at hd
    have h := finite_aperiodic (K := K) (N := n) (Z := n) (Or.inl (le_refl _))
      (le_refl 2) trial_nonneg hd
    rw [h₂, ← h₁] at h
    rw [discrete, dite_eq_right (by omega)]
    exact h

theorem parabolic_continuous {D : ℕ → Set Circle}
    (hD : ∀ n : ℕ, 2 ≤ n → ∃ q : ℕ, ∃ _ : NeZero q, 2*n ≤ q ∧ domain q ⊆ D n) :
    liminfGe (fun n => dopplerTheta 2 n n (D n) / Real.sqrt n)
      (Real.sqrt (27/26)) := by
  let g := fun x : ℝ => (2 + x^2)/3
  have hh := asymptotic_trial 2 (fun n => dopplerTheta 2 n n (D n)) g (by unfold g; fun_prop)
  rw [show (41-42*g 0/(↑(2 : ℕ) : ℝ))/26 = 27/26 by norm_num [g]] at hh
  apply hh
  · intro n hn
    let _ : NeZero n := ⟨by omega⟩
    let _ : Nonempty (Family 2 n) := ⟨flat 2 n⟩
    exact le_ciInf (fun F => doppler_nonneg F _ _)
  · intro n hn hd
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨q, hq, hqn, hqd⟩ := hD n hn
    have hh' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [show g (1/n) * (n : ℝ)^3 = (2*(n : ℝ)^3+n)/3 by unfold g; field_simp]
    exact oversampled_quartic (Or.inl (le_refl _)) hqn hqd trial_nonneg hd

end InfoTheory.PaperProofs.AperiodicAmbiguitySharpBounds
