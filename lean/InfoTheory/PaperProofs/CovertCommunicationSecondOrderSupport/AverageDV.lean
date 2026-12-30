import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.AverageChebyshev
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.WardenMarginal
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.PowerShortfall
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MixtureKL

/-! Finite variational converse on the actual normalized warden score.
Shell monotonicity reduces the unbounded range of retained weights to
a single reference shell without using an upper-tail truncation. -/

open InfoTheory InfoTheory.Bridge Finset Real
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section
variable {Z : Type*} [Fintype Z] {n : ℕ} {μ a : ℝ}

/-- Finite Donsker–Varadhan with a positive, unnormalized test density. -/
theorem average_dv (P Q : ProbDist Z) (hQ : ∀ z, 0 < Q.pmf z)
    (F : Z → ℝ) (hF : ∀ z, 0 < F z) :
    finiteMean P (fun z => log (F z)) - log (finiteMean Q F) ≤ klNats P Q := by
  let c := finiteMean Q F
  have hc : 0 < c := by
    have hu : (univ : Finset Z).Nonempty := by
      by_contra h
      have h1 := Q.sum_one
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h1
      norm_num at h1
    exact sum_pos (fun z _ => mul_pos (hQ z) (hF z)) hu
  let R : ProbDist Z := {
    pmf := fun z => Q.pmf z * F z / c
    nonneg := fun z => (div_pos (mul_pos (hQ z) (hF z)) hc).le
    sum_one := by rw [← sum_div]; exact div_self hc.ne' }
  have hr (z : Z) : 0 < R.pmf z := div_pos (mul_pos (hQ z) (hF z)) hc
  have hn : 0 ≤ klNats P R := mul_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
    (klDivergence_nonneg P R (fun z hz => False.elim ((hr z).ne' hz)))
  have he : klNats P R = klNats P Q - finiteMean P (fun z => log (F z)) +
      (∑ z, P.pmf z) * log c := by
    rw [klNats_eq_sum, klNats_eq_sum, finiteMean, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro z _
    by_cases hz : P.pmf z ≤ 0
    · simp [le_antisymm hz (P.nonneg z)]
    have hp := lt_of_not_ge hz
    rw [ite_eq_right hz, ite_eq_right hz, log_div hp.ne' (hr z).ne', log_div hp.ne' (hQ z).ne']
    change _ * (_ - log (Q.pmf z * F z / c)) = _
    rw [log_div (mul_pos (hQ z) (hF z)).ne' hc.ne', log_mul (hQ z).ne' (hF z).ne']
    ring
  rw [he, P.sum_one, one_mul] at hn
  change _ - log c ≤ _
  linarith

/-- One contribution to the normalized sum S_n, in the manuscript's units. -/
def averageIncrement (W : DMC Bool Z) (n : ℕ) (z : Z) : ℝ :=
  (W.trans true z / W.trans false z - 1) /
    √((n : ℝ) * chiSqDivergence (dmcRow W true) (dmcRow W false))

def averageLogTest (W : DMC Bool Z) (n : ℕ) (μ a : ℝ) (y : Fin n → Z) : ℝ :=
  log (mixRatio μ a (∑ i, averageIncrement W n (y i)))

def averageNormalizer (W : DMC Bool Z) (n : ℕ) (μ a : ℝ) : ℝ :=
  1 - μ + μ * exp (-(a^2/2)) *
    (finiteMean (dmcRow W false) (fun z => exp (a * averageIncrement W n z)))^n

theorem average_score_normalizer (W : DMC Bool Z) (n : ℕ) (μ a : ℝ) :
    finiteMean (iidDist (dmcRow W false) n)
      (fun y => mixRatio μ a (∑ i, averageIncrement W n (y i))) =
    averageNormalizer W n μ a := by
  let Q := dmcRow W false
  let f (z : Z) := exp (a * averageIncrement W n z)
  let N := iidDist Q n
  have hprod : ∑ y, N.pmf y * (∏ i, f (y i)) = (finiteMean Q f)^n := by
    change ∑ y : Fin n → Z, (∏ i, Q.pmf (y i)) * (∏ i, f (y i)) = _
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun _ : Fin n => fun z => Q.pmf z * f z)]
    simp [finiteMean]
  have he (y : Fin n → Z) :
      N.pmf y * mixRatio μ a (∑ i, averageIncrement W n (y i)) =
      N.pmf y * (1-μ) + μ * exp (-(a^2/2)) * (N.pmf y * (∏ i, f (y i))) := by
    unfold mixRatio shiftRatio f
    rw [sub_eq_add_neg (a * _), exp_add, mul_sum, exp_sum]
    ring
  change (∑ y, N.pmf y * mixRatio μ a (∑ i, averageIncrement W n (y i))) = _
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, N.sum_one, one_mul, ← mul_sum, hprod]
  rfl

theorem average_score_dv (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (P : ProbDist (Fin n → Z)) (hm : μ ∈ Set.Ioc (0:ℝ) 1) (a : ℝ) :
    finiteMean P (averageLogTest W n μ a) - log (averageNormalizer W n μ a) ≤
      klNats P (iidDist (dmcRow W false) n) := by
  rw [← average_score_normalizer]
  exact average_dv P (iidDist (dmcRow W false) n) (fun y => by
    change 0 < ∏ i, W.trans false (y i)
    exact prod_pos fun i _ => h₀ (y i))
    (fun y => mixRatio μ a (∑ i, averageIncrement W n (y i)))
    (fun _ => mixRatio_pos hm a _)

theorem average_log_monotone (hm : μ ∈ Set.Ioc (0:ℝ) 1) (ha : 0 ≤ a) :
    Monotone (fun x => log (mixRatio μ a x)) := by
  intro x y h
  apply log_le_log (mixRatio_pos hm a x)
  exact add_le_add_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_sub_right (mul_le_mul_of_nonneg_left h ha) _)) hm.1.le) _

theorem average_log_symmetric (W : DMC Bool Z) (n : ℕ) (μ a : ℝ)
    (σ : Equiv.Perm (Fin n)) (y : Fin n → Z) :
    averageLogTest W n μ a (y ∘ σ) = averageLogTest W n μ a y := by
  unfold averageLogTest
  rw [show (∑ i, averageIncrement W n ((y ∘ σ) i)) =
    ∑ i, averageIncrement W n (y i) from Equiv.sum_comp σ (fun i => averageIncrement W n (y i))]

theorem average_log_shell_mono (W : DMC Bool Z) (h₀ : ∀ z, 0 < W.trans false z)
    (hm : μ ∈ Set.Ioc (0:ℝ) 1) (ha : 0 ≤ a) {w k : ℕ} (hwk : w ≤ k) (hk : k ≤ n) :
    shellPower W (averageLogTest W n μ a) w ≤ shellPower W (averageLogTest W n μ a) k := by
  let T := averageLogTest W n μ a
  have hmono (i : Fin n) (z : Fin n → Z) (x y : Z)
      (h : W.trans true x / W.trans false x ≤ W.trans true y / W.trans false y) :
      T (Function.update z i x) ≤ T (Function.update z i y) := by
    unfold T averageLogTest
    apply average_log_monotone hm ha
    apply sum_le_sum
    intro j _
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact div_le_div_of_nonneg_right (sub_le_sub_right h 1) (sqrt_nonneg _)
    · simp [Function.update, hj]
  have hsym := average_log_symmetric W n μ a
  induction k, hwk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    obtain ⟨S, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (n := k)
      (by simpa using (show k ≤ n by omega))
    have hc : 0 < Sᶜ.card := by rw [card_compl, Fintype.card_fin, hs]; omega
    obtain ⟨i, hi⟩ := card_pos.mp hc
    have h := flip_power_mono W h₀ T hmono S i
    rw [shellPower_word W T hsym S hs, shellPower_word W T hsym (insert i S)
      (show (insert i S).card = k+1 by rw [card_insert_of_notMem (mem_compl.mp hi), hs])] at h
    exact (ih (by omega)).trans h

/-- Transfer a lower tail bound on the weight of an arbitrary codebook
to a variational KL bound involving exactly two shell expectations.
The test is unrestricted in magnitude and can take negative values. -/
theorem average_shell_dv {A : Type*} [Fintype A] (W : DMC Bool Z)
    (h₀ : ∀ z, 0 < W.trans false z) (hm : μ ∈ Set.Ioc (0:ℝ) 1) (ha : 0 ≤ a)
    (ρ : ProbDist A) (enc : A → Fin n → Bool) (J : Finset A) {w : ℕ}
    (hw : w ≤ n) (hmass : μ ≤ ∑ i ∈ J, ρ.pmf i)
    (hweight : ∀ i ∈ J, w ≤ binaryWeight (enc i)) :
    let T := averageLogTest W n μ a
    (1-μ) * shellPower W T 0 + μ * shellPower W T w - log (averageNormalizer W n μ a) ≤
      klNats (codebookWardenLaw W ρ enc) (iidDist (dmcRow W false) n) := by
  classical
  intro T
  let b := shellPower W T 0
  let d := shellPower W T w - b
  have hd : 0 ≤ d := sub_nonneg.mpr (average_log_shell_mono W h₀ hm ha (Nat.zero_le _) hw)
  have hpoint (i : A) : ρ.pmf i * b + (if i ∈ J then ρ.pmf i * d else 0) ≤
      ρ.pmf i * ∑ y, (W.power n).trans (enc i) y * T y := by
    let S := univ.filter fun j => enc i j = true
    have hcard : S.card = binaryWeight (enc i) := by rw [binaryWeight, Fintype.card_subtype]
    have hk : binaryWeight (enc i) ≤ n := by simpa [hcard] using card_le_univ S
    have he : (fun j => decide (j ∈ S)) = enc i := by funext j; simp [S]
    have hword := shellPower_word W T (average_log_symmetric W n μ a) S hcard
    simp only [wordMass, he] at hword
    rw [hword]
    split
    · rename_i hi
      rw [← mul_add, show b+d = shellPower W T w by unfold d; ring]
      exact mul_le_mul_of_nonneg_left
        (average_log_shell_mono W h₀ hm ha (hweight i hi) hk) (ρ.nonneg _)
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left
        (average_log_shell_mono W h₀ hm ha (Nat.zero_le _) hk) (ρ.nonneg _)
  have he : finiteMean (codebookWardenLaw W ρ enc) T =
      ∑ i, ρ.pmf i * ∑ y, (W.power n).trans (enc i) y * T y := by
    simp only [finiteMean, codebookWardenLaw, mixtureDist, dmcRow, sum_mul]
    rw [sum_comm]
    simp_rw [mul_assoc, ← mul_sum]
  have hs := sum_le_sum (s := univ) (fun i _ => hpoint i)
  rw [sum_add_distrib, ← sum_mul, ρ.sum_one, one_mul, ← sum_filter,
    show (univ.filter fun i => i ∈ J) = J by ext; simp, ← sum_mul, ← he] at hs
  refine le_trans (sub_le_sub_right ?_ _) (average_score_dv W h₀ (codebookWardenLaw W ρ enc) hm a)
  calc
    _ = b + μ * d := by unfold d b; ring
    _ ≤ b + (∑ i ∈ J, ρ.pmf i) * d := add_le_add_right (mul_le_mul_of_nonneg_right hmass hd) _
    _ ≤ _ := hs

open Filter in
/-- Converse for actual keyed codes. Every finite reference shell with
normalized shift at most a gives the same lower bound on the code KL,
uniformly for large n. No Gaussian approximation is assumed. -/
theorem average_code_shell_dv {Y : Type*} [Fintype Y] [DecidableEq Y]
    (B : DMC Bool Y) (W : DMC Bool Z)
    (hB : ∀ y, 0 < B.trans false y) (h₀ : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    {L χ η ε κ : ℝ} (hχdef : χ = chiSqDivergence (dmcRow W true) (dmcRow W false))
    (hχ : 0 < χ) (ha : 0 < a) (hη : 0 < η) (hη1 : η < 1) (hκ : 0 < κ)
    (hm : μ ∈ Set.Ioc (0:ℝ) 1) (hμ : μ = 1 - ε/(1-η) - κ)
    (hgap : a < √χ * L / klNats (dmcRow B true) (dmcRow B false)) :
    ∀ᶠ n : ℕ in atTop, ∀ {M K w : ℕ} (hM : 0 < M) (hK : 0 < K)
      (enc : Fin K → Fin M → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin M),
      w ≤ n → (w : ℝ) * √(χ / n) ≤ a →
      (∑ k, dmcAvgError B n M (enc k) (dec k)) / K ≤ ε →
      L * √n ≤ log M →
      letI : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
      let R := codebookWardenLaw W ProbDist.uniform (fun i : Fin K × Fin M => enc i.1 i.2)
      let T := averageLogTest W n μ a
      (1-μ) * shellPower W T 0 + μ * shellPower W T w - log (averageNormalizer W n μ a) ≤
        klNats R (iidDist (dmcRow W false) n) := by
  subst χ
  filter_upwards [eventually_gt_atTop 0,
    average_many_shifted_pairs B hB hD hχ ha hη hη1 (ε := ε) hκ hgap] with n hn hp
  intro M K w hM hK enc dec hw hshift herr hL
  let : Nonempty (Fin K × Fin M) := ⟨⟨⟨0,hK⟩,⟨0,hM⟩⟩⟩
  let χ := chiSqDivergence (dmcRow W true) (dmcRow W false)
  let J := univ.filter fun p => pairError B enc dec p ≤ 1-η ∧
    a ≤ (pairWeight enc p).val * √(χ / n)
  have hj : ((K : ℝ)*M) * μ ≤ J.card := by rw [hμ]; exact hp hM hK enc dec herr hL
  have ht : 0 < √(χ / n) := sqrt_pos.mpr (div_pos hχ (Nat.cast_pos.mpr hn))
  refine average_shell_dv W h₀ hm ha.le ProbDist.uniform
    (fun i : Fin K × Fin M => enc i.1 i.2) J hw ?_ ?_
  · simp only [ProbDist.uniform, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
      sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
    rw [le_div_iff₀ (by positivity), mul_comm μ]
    exact hj
  · intro i hi
    have h := le_of_mul_le_mul_right (hshift.trans (mem_filter.mp hi).2.2) ht
    exact Nat.cast_le.mp h

end
open Lean in
run_cmd do
  for decl in #[``average_dv, ``average_score_normalizer, ``average_score_dv,
      ``average_log_monotone, ``average_log_symmetric, ``average_log_shell_mono,
      ``average_shell_dv, ``average_code_shell_dv] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
