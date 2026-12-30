import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.EqualPositiveTilt

/-! Rounding with square-root slack. A second, larger admissible key gives the uniform ML failure estimate. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem equalPositive_key {D V C L A : ℝ} (hD : 0 < D) (hv : 0 < V)
    (hC : 0 < C) (hL : 0 < L) (hA : 0 < A) (U ε : ℝ) :
    ∃ H > 0, ∀ᶠ w : ℕ in atTop, ∀ M : ℕ, 0 < M →
      |log M - binaryRate D U ε w| ≤ L →
      ∃ K : ℕ, 0 < K ∧ w*D + √(V*w*log w) + C*√w ≤ log ((K*M:ℕ):ℝ) ∧
        |log K - √(V*w*log w)| ≤ H*√w ∧
        K*(A/√M) ≤ 1/(w:ℝ)^10 ∧ 1/√M ≤ 1/(w:ℝ)^10 := by
  obtain ⟨P,hP,hp⟩ := klBook_key hD hv zero_lt_one hL hA U ε
  obtain ⟨Q,hQ,hq⟩ := klBook_key hD (show 0 < 4*V by positivity) zero_lt_one hL hA U ε
  let H := P+C+log 2
  have hh : 0 < H := by unfold H; positivity
  have hg : Tendsto (fun w : ℕ => log w) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨H,hh,?_⟩
  filter_upwards [hp,hq,hg.eventually (eventually_ge_atTop ((C+Q)^2/V)),
    eventually_gt_atTop 1] with w h1 h2 hg' hw M hM hr
  have hw1 : (1:ℝ) < w := by exact_mod_cast hw
  have hw0 := zero_lt_one.trans hw1
  have hl := log_pos hw1
  have hs : 1 ≤ √(w:ℝ) := by simpa using sqrt_le_sqrt hw1.le
  obtain ⟨J,hJ,hj,hj',_⟩ := h1 M hM hr
  obtain ⟨I,hI,hi,hi',hfail,hpr⟩ := h2 M hM hr
  let T := √(V*w*log w)
  have ht : (C+Q)*√w ≤ T := by
    unfold T
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt hw0.le]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hv).mp hg') hw0.le]
  have he : √(4*V*w*log w) = 2*T := by
    rw [show 4*V*w*log w = 2^2*(V*w*log w) by ring,sqrt_mul (by norm_num),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [he] at hi hi'
  obtain ⟨K,_,_,_,hk,hk'⟩ := multiLeastKey_spec hJ (log J+C*√w)
  let R := multiLeastKey J (log J+C*√w)
  have hR : 0 < R := K
  have hr' : C*√w ≤ log R := by
    have h := (le_max_left _ _).trans hk
    change log J+C*√w-log J ≤ log R at h
    linarith only [h]
  have hr'' : log R ≤ C*√w+log 2 := by
    change log R ≤ max (log J+C*√w-log J) 0 + log 2 at hk'
    rwa [show log J+C*√w-log J = C*√w by ring,max_eq_left (by positivity)] at hk'
  have he' : log ((J*R:ℕ):ℝ) = log J+log R := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have hsize : w*D + T + C*√w ≤ log ((J*R*M:ℕ):ℝ) := by
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),he']
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),one_mul] at hj
    unfold T
    linarith only [hj,hr',hl]
  have hai : w*D + T + C*√w ≤ log ((I*M:ℕ):ℝ) := by
    linarith only [hi,hl,ht,mul_pos hQ (sqrt_pos.mpr hw0)]
  have hmin : 0 < min (J*R) I := lt_min (Nat.mul_pos hJ hR) hI
  refine ⟨min (J*R) I,hmin,?_,?_,?_,hpr⟩
  · rcases le_total (J*R) I with h|h
    · rw [min_eq_left h]; exact hsize
    · rw [min_eq_right h]; exact hai
  · have hp' := mul_le_mul_of_nonneg_left hs (log_nonneg one_le_two)
    have hu := log_le_log (Nat.cast_pos.mpr hmin) (Nat.cast_le.mpr (min_le_left _ _))
    rw [he'] at hu
    change |log J-T| ≤ _ at hj'
    rw [abs_le] at hj' hi' ⊢
    unfold H
    constructor
    · rcases le_total (J*R) I with h|h
      · rw [min_eq_left h,he']
        change _ ≤ log J+log R-T
        linarith only [hj',hr',hp',log_nonneg one_le_two,mul_pos hC (sqrt_pos.mpr hw0)]
      · rw [min_eq_right h]
        change _ ≤ log I-T
        linarith only [hi',ht,hp',log_nonneg one_le_two,mul_pos hP (sqrt_pos.mpr hw0),
          mul_pos hC (sqrt_pos.mpr hw0)]
    change log ((min (J*R) I : ℕ):ℝ)-T ≤ _
    linarith only [hu,hj',hr'',hp']
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _))
      (by positivity)).trans hfail

end
open Lean in
run_cmd do
  for decl in [``equalPositive_key] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
