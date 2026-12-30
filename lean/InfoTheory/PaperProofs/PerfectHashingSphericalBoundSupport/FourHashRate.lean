import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SchurWitness
import InfoTheory.Known.Certificates.PerfectHashingFourCapacity
import Lean.Util.CollectAxioms

/-! The four-symbol rate bound from balanced puncturing and the Schur window. -/

open scoped BigOperators Matrix
open Matrix InfoTheory InfoTheory.Problems.PerfectHashingFourCapacity

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

private theorem log2_mono_pos {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log2 a ≤ log2 b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) (Real.log_pos one_lt_two).le

private theorem log2_le_twice {x : ℝ} (hx : 0 < x) : log2 x ≤ 2*x := by
  unfold log2
  apply (div_le_iff₀ (Real.log_pos one_lt_two)).mpr
  have h := mul_le_mul_of_nonneg_left log_two_lower (by positivity : 0 ≤ 2*x)
  linarith only [h, Real.log_le_sub_one_of_pos hx, hx]

private theorem hansel_loss {M : ℝ} (hM : 4 ≤ M) :
    log2 M - 5 ≤ (1-2/M)*log2 (M-2) := by
  have hp : 0 < M := by linarith
  have harg : M/2 ≤ M-2 := by linarith
  have hlog := log2_mono_pos (by positivity : 0 < M/2) harg
  have hratio : log2 (M/2) = log2 M-1 := by
    unfold log2
    rw [Real.log_div hp.ne' (by norm_num), sub_div, div_self (Real.log_pos one_lt_two).ne']
  rw [hratio] at hlog
  have hnon : 0 ≤ 1-2/M := by
    rw [sub_nonneg, div_le_one hp]
    linarith
  have hbound : (2/M)*log2 M ≤ 4 := by
    calc
      _ ≤ (2/M)*(2*M) := mul_le_mul_of_nonneg_left (log2_le_twice hp) (by positivity)
      _ = _ := by field_simp [hp.ne'] <;> norm_num
  linarith only [mul_le_mul_of_nonneg_left hlog hnon, hbound,
    show 0 ≤ 2/M by positivity]

private theorem finite_balanced_rate {n : ℕ} (hn : 10^12 ≤ n)
    {C : Finset (Fin n → Fin 4)} (hC : IsFourHashCode n C) (hb : Balanced C)
    (hM : 4 ≤ C.card) :
    log2 (C.card : ℝ) < (0.287899 : ℝ)*n := by
  classical
  by_contra! hr
  let C' := diagonalSelection C
  let p := symbolFrequency C
  let T : Matrix C' C' ℝ := kernelTotal p Subtype.val
  let E : ℕ → Matrix C' C' ℝ := kernelLevel p Subtype.val
  let v := (∑ i, marginalVariance (p i))/(n : ℝ)
  have hn' : (10^12 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith only [hn']
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hM' : (4:ℝ) ≤ C.card := by exact_mod_cast hM
  have hsel := diagonalSelection_card (by omega : 0 < n) hCne hb
  have hC' : C'.Nonempty := by
    apply Finset.card_pos.mp
    have hp : (0 : ℝ) < (C.card : ℝ)/(3*Real.sqrt n+1) :=
      div_pos (by linarith only [hM']) (by positivity)
    exact_mod_cast (hp.trans_le hsel)
  have hsub : C' ⊆ C := Finset.filter_subset _ _
  have hT (i j : C') : T i j = totalKernel C i.val j.val := by
    simp only [T,kernelTotal,Matrix.sum_apply,coordinateKernel,Matrix.submatrix_apply,p,totalKernel]
  have hv_nonneg (i : Fin n) : 0 ≤ marginalVariance (p i) := by
    unfold marginalVariance InfoTheory.Solutions.PerfectHashingFourCapacitySupport.variance
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv₀ : 0 ≤ v := div_nonneg (Finset.sum_nonneg fun i _ => hv_nonneg i) hnpos.le
  have hv₁ : v ≤ 0.0588 := by
    apply (div_le_iff₀ hnpos).2
    calc
      _ ≤ ∑ _i : Fin n, (0.0588 : ℝ) := Finset.sum_le_sum fun i _ => by
        have h := marginalVariance_bound (admissible_of_balanced hCne hb i)
        convert h using 1 <;> norm_num [p]
      _ = (0.0588 : ℝ)*n := by simp [mul_comm]
  obtain ⟨_,hE,hrec⟩ := schur_recurrence_for_code hsub hC' hb
  obtain ⟨κ,s,F,hκ,hs,hmargin,hF,hdiag,hwindow,hrank⟩ :=
    schur_window_witness hn hv₀ hv₁ T E hE hrec
  have hsqrt : Real.sqrt n ≤ (n : ℝ)/10^6 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hnpos.le]
    nlinarith only [mul_nonneg hnpos.le (sub_nonneg.mpr hn')]
  have hnv : (n : ℝ)*v = ∑ i, marginalVariance (p i) := by
    unfold v
    rw [mul_comm,div_mul_cancel₀ _ hnpos.ne']
  have hdiagT (i : C') : T i i ≤ (n : ℝ)*(3-8*v)+Real.sqrt n := by
    have hm := i.property
    change i.val ∈ C.filter (fun x => totalKernel C x x ≤
      3*(n : ℝ)-8*(∑ i, marginalVariance (symbolFrequency C i))+Real.sqrt n) at hm
    have hi := (Finset.mem_filter.mp hm).2
    rw [hT,show (n : ℝ)*(3-8*v) = 3*n-8*((n : ℝ)*v) by ring, hnv]
    exact hi
  have hTupper (i : C') : T i i-(n : ℝ)*s ≤ 4*(n : ℝ) := by
    have h₁ := mul_nonneg hnpos.le hv₀
    have h₂ := mul_nonneg hnpos.le hs
    linarith only [hdiagT i, hsqrt, h₁, h₂, hnpos.le]
  have hoff (i j : C') (hij : i ≠ j) : T i j-(n : ℝ)*s ≤ -((n : ℝ)*0.0002/2) := by
    have hp := totalKernel_hansel hC hb hM (hsub i.property) (hsub j.property)
      (fun h => hij (Subtype.ext h))
    rw [← hT i i, ← hT j j, ← hT i j] at hp
    have hquant := mul_le_mul_of_nonneg_left hmargin hnpos.le
    norm_num [targetRate] at hquant
    linarith only [hdiagT i, hdiagT j, hansel_loss hM', hr, hp, hsqrt, hquant, hn']
  have hcard := four_hash_rank_certificate (by omega : 0 < n)
    (x := windowFraction) (δ := 0.0002) (by norm_num [windowFraction])
    (by norm_num [windowFraction]) hκ (by norm_num) hF hdiag hwindow hTupper hoff hrank
  have hvol : (2:ℝ)^((n : ℝ)*(binaryEntropy windowFraction + windowFraction * log2 3))
      ≤ (2:ℝ)^((n : ℝ)*ballExponentBound) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left window_ball_exponent.le hnpos.le)
  have hsize : (C.card : ℝ) ≤ (3*Real.sqrt n+1)*(40001*(2:ℝ)^((n : ℝ)*ballExponentBound)) := by
    have hu := (div_le_iff₀ (by positivity : (0:ℝ) < 3*Real.sqrt n+1)).mp hsel
    have HV := hcard.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
    norm_num at HV
    calc
      (C.card : ℝ) ≤ (C'.card : ℝ)*(3*Real.sqrt n+1) := hu
      _ ≤ (40001*(2:ℝ)^((n : ℝ)*ballExponentBound))*(3*Real.sqrt n+1) :=
        mul_le_mul_of_nonneg_right HV (by positivity)
      _ = _ := mul_comm _ _
  have hlog := log2_mono_pos (by linarith only [hM']) hsize
  have hl : log2 ((3*Real.sqrt n+1)*(40001*(2:ℝ)^((n : ℝ)*ballExponentBound))) =
      log2 (3*Real.sqrt n+1) + log2 40001 + (n : ℝ)*ballExponentBound := by
    unfold log2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow (by norm_num)]
    field_simp [(Real.log_pos one_lt_two).ne']
    <;> ring
  rw [hl] at hlog
  have hcount := log2_le_twice (by positivity : (0 : ℝ) < 3*Real.sqrt n+1)
  have hconstant := log2_le_twice (x := 40001) (by norm_num)
  norm_num [ballExponentBound] at hlog
  linarith only [hlog,hcount,hconstant,hsqrt,hr,hn']

theorem four_hash_rate_lt : fourHashRate < targetRate := by
  let r : ℝ := 0.287899
  have hgap : 0 < r-punctureCost := sub_pos.mpr punctureCost_lt
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*10^12 : ℝ)/(r-punctureCost))
  have hNreal : (0 : ℝ) < N := (div_pos (by norm_num) hgap).trans hN
  have hNpos : 0 < N := by exact_mod_cast hNreal
  have hmem : r ∈ { R : ℝ | ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ C : Finset (Fin n → Fin 4), C.Nonempty → IsFourHashCode n C →
        log2 (C.card : ℝ) / (n : ℝ) ≤ R } := by
    refine ⟨N,hNpos,fun n₀ hn₀ C₀ _ hC₀ => ?_⟩
    by_contra! h
    have hn₀pos : (0 : ℝ) < n₀ := by exact_mod_cast (hNpos.trans_le hn₀)
    have hr := (lt_div_iff₀ hn₀pos).mp h
    have hlarge : (2*10^12 : ℝ) < (n₀ : ℝ)*(r-punctureCost) :=
      (div_lt_iff₀ hgap).mp (hN.trans_le (by exact_mod_cast hn₀))
    have hsize : (n₀ : ℝ)*punctureCost+2 ≤ log2 (C₀.card : ℝ) := by linarith only [hr, hlarge]
    obtain ⟨n,hn,_,C,hC,hb,hCsize⟩ := balanced_puncturing hC₀ hsize
    have hClo : 2*10^12 < log2 (C.card : ℝ) := by
      linarith only [le_max_right ((n : ℝ)*(log2 (C₀.card : ℝ)/n₀))
        (log2 (C₀.card : ℝ)-(n₀ : ℝ)*punctureCost), hCsize, hlarge, hr]
    have hM : 4 ≤ C.card := by
      by_contra! hl
      by_cases hz : C.card = 0
      · norm_num [hz, log2] at hClo
      · have hu := log2_mono_pos (by exact_mod_cast (Nat.pos_of_ne_zero hz) : (0:ℝ) < C.card)
          (by exact_mod_cast hl.le : (C.card : ℝ) ≤ 4)
        have hfour : log2 4 = 2 := by
          rw [show (4:ℝ) = 2^2 by norm_num]
          simp [log2,Real.log_pow,(Real.log_pos one_lt_two).ne']
        linarith only [hClo,hu,hfour]
    have hcard : C.card ≤ 4^n := C.card_le_univ.trans_eq (by simp)
    have hCpos : (0 : ℝ) < C.card := by exact_mod_cast (show 0 < C.card by omega)
    have hu := log2_mono_pos hCpos
      (by exact_mod_cast hcard : (C.card : ℝ) ≤ 4^n)
    have hlog : log2 ((4:ℝ)^n) = 2*(n : ℝ) := by
      rw [show (4:ℝ)^n = 2^(2*n) by rw [pow_mul]; norm_num]
      simp [log2,Real.log_pow, mul_div_assoc,(Real.log_pos one_lt_two).ne']
    have hnlarge : 10^12 ≤ n := by
      rw [hlog] at hu
      exact_mod_cast (show (10^12:ℝ) ≤ n by linarith only [hClo,hu])
    have hbad := finite_balanced_rate hnlarge hC hb hM
    have hl := (le_max_left _ _).trans hCsize
    have hnr := mul_lt_mul_of_pos_left h (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)
    dsimp [r] at hnr
    linarith only [hbad,hl,hnr]
  have hle : fourHashRate ≤ r :=
    csInf_le InfoTheory.Known.Certificates.PerfectHashingFourCapacity.capSet_bddBelow hmem
  exact hle.trans_lt (by norm_num [r,targetRate])

run_cmd do
  for result in #[``four_hash_rate_lt] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
