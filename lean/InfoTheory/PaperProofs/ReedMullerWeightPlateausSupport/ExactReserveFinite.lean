import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.LatticeNearHalf
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReserveCorrection

/-! An actual exact-shell injection from the finite annular reserve construction. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset

private theorem dyadic_reserve_fraction (s : ℕ) (hs : 4 ≤ s) :
    0 < 1/(2:ℝ)^s ∧ 1/(2:ℝ)^s ≤ 1/16 := by
  have h : (2:ℝ)^4 ≤ (2:ℝ)^s :=
    pow_le_pow_right₀ (by norm_num) hs
  norm_num at h
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h⟩

private theorem main_fraction_normalized {s n L : ℕ}
    (hL : L+9*2^s=(2^s-1)^2) :
    (L:ℝ)*(2:ℝ)^n/(2:ℝ)^((s+s)+n) = mainBlockFraction (1/(2:ℝ)^s) := by
  rw [← mainBlockFraction_eq_card_ratio hL]
  simp only [pow_add,pow_two]
  field_simp <;> ring

private theorem fill_capacity_normalized {s r d : ℕ}
    {W : Finset (BitVector (s+s))} (hW : W.card = 8*2^s) :
    ((2^d*(fillPrefixPool (r := r) W).card:ℕ):ℝ)/(2:ℝ)^((s+s)+(r+d)) =
      8*(1/(2:ℝ)^s) := by
  rw [fillPrefixPool_card,hW]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  field_simp <;> ring

/-- The finite annular family fits on the target layer whenever its
normalized weight is near the specified relative radius and the
dimension and order meet the reserve construction's bounds. -/
theorem exact_shell_from_annular_prefixes {s r d w : ℕ} {x : ℝ}
    {V W M : Finset (BitVector (s+s))} (hV : V ⊆ outsideTwoCylinders s)
    (hVc : V.card = 2^s) (hW : W ⊆ outsideTwoCylinders s \ V)
    (hWc : W.card = 8*2^s) (hM : M = (outsideTwoCylinders s \ V) \ W)
    (hMc : M.card+9*2^s=(2^s-1)^2)
    (hs : 4 ≤ s) (hx : 0 < x) (hx' : x ≤ 1/2) (hεx : 1/(2:ℝ)^s < x)
    (hm : 100 ≤ (s+s)+(r+d)) (hr : 49*((s+s)+(r+d)) ≤ 100*(r+(s+s)))
    (hd : 2 ≤ d) (hL : 100*(s+s+Nat.clog 2 ((s+s)+(r+d))) ≤ (s+s)+(r+d))
    (hclose : |(w:ℝ)/(2:ℝ)^((s+s)+(r+d))-x| ≤ (1/(2:ℝ)^s)*x/2)
    (hsmall : 3*(((s+s)+(r+d):ℕ):ℝ)/(2:ℝ)^((((s+s)+(r+d):ℕ):ℝ)/7) ≤ 10*(1/(2:ℝ)^s)*x)
    (hw : reedMullerLatticeStep ((s+s)+(r+d)) (r+(s+s)) ∣ w) :
    (rmLowWeightCount (r+d) r ⌊x*(2:ℝ)^(r+d)⌋₊ -
      rmLowWeightCount (r+d) r ⌊(x-1/(2:ℝ)^s)*(2:ℝ)^(r+d)⌋₊)^M.card ≤
      weightCount (indexedReedMuller ((s+s)+(r+d)) (r+(s+s))) w := by
  let m := (s+s)+(r+d)
  let R := r+(s+s)
  let ε := 1/(2:ℝ)^s
  let B := mainBlockFraction ε
  let N := (2:ℝ)^m
  let K := (2:ℝ)^(r+d)
  let lo := ⌊(x-ε)*K⌋₊
  let hi := ⌊x*K⌋₊
  have hN : 0 < N := by dsimp [N]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨hε,hε₀⟩ := dyadic_reserve_fraction s hs
  have hB : 0 < B := (mainBlockFraction_range hε hε₀).1
  have hScale : (M.card:ℝ)*K/N = B := main_fraction_normalized hMc
  have hlo : lo ≤ hi := Nat.floor_mono
    (mul_le_mul_of_nonneg_right (show x-ε ≤ x by linarith) hK.le)
  have hLower : B*(x-ε) ≤ ((M.card*(lo+1):ℕ):ℝ)/N := by
    rw [← hScale,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    calc
      _ = ((M.card:ℝ)*((x-ε)*K))/N := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.lt_floor_add_one ((x-ε)*K)).le (Nat.cast_nonneg _)) hN.le
  have hUpper : ((M.card*hi:ℕ):ℝ)/N ≤ B*x := by
    rw [← hScale,Nat.cast_mul]
    calc
      _ ≤ ((M.card:ℝ)*(x*K))/N := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hx.le hK.le))
          (Nat.cast_nonneg _)) hN.le
      _ = _ := by ring
  have hLowCenter : B*(x-ε) ≤ B*x :=
    mul_le_mul_of_nonneg_left (by linarith) hB.le
  have hBudget : M.card*hi ≤ w := by
    have h := (relative_deficit_bounds hε hε₀ hx hx' hclose hLowCenter le_rfl).1
    have hcenter : B*x ≤ (w:ℝ)/N :=
      sub_nonneg.1 ((show 0 ≤ 10*ε*x by positivity).trans h)
    have hNat := (div_le_div_iff_of_pos_right hN).1 (hUpper.trans hcenter)
    exact_mod_cast hNat
  have hLat : reedMullerLatticeStep m R = 2^(reserveCorrectionStart m R) := by
    rw [reedMuller_lattice_near_half (by dsimp [m,R] at *; omega)
      (by dsimp [m,R]; omega) (by dsimp [m,R] at *; omega),reserveCorrectionStart]
    split <;> rfl
  have hStart : reserveCorrectionStart m R ≤ d := (reserveCorrectionStart_range m R).2.trans hd
  obtain ⟨a,ha⟩ : V.Nonempty := Finset.card_pos.1 (by rw [hVc]; positivity)
  refine annular_prefix_exact_shell_lower M hlo hBudget ?_
  intro f hf _ hfLo hfHi
  have hdw : rmWordWeight f ≤ w := hfHi.trans hBudget
  let Δ := w-rmWordWeight f
  have hbLo : B*(x-ε) ≤ (rmWordWeight f:ℝ)/N :=
    hLower.trans (div_le_div_of_nonneg_right (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using (Nat.cast_le (α := ℝ).2 hfLo)) hN.le)
  have hbHi : (rmWordWeight f:ℝ)/N ≤ B*x :=
    (div_le_div_of_nonneg_right (by simpa only [Nat.cast_mul] using (Nat.cast_le (α := ℝ).2 hfHi)) hN.le).trans hUpper
  obtain ⟨hΔLo,hΔHi⟩ := relative_deficit_bounds hε hε₀ hx hx' hclose hbLo hbHi
  have hDiff : (Δ:ℝ)/N = (w:ℝ)/N - (rmWordWeight f:ℝ)/N := by
    rw [show (Δ:ℝ) = (w:ℝ)-(rmWordWeight f:ℝ) by exact Nat.cast_sub hdw,sub_div]
  have hMin : 3*(m:ℝ)/(2:ℝ)^((m:ℝ)/7) ≤ (Δ:ℝ)/N := by
    rw [hDiff]
    exact hsmall.trans hΔLo
  have hCap : Δ ≤ 2^d*(fillPrefixPool (r := r) W).card := by
    have h := calc
      (Δ:ℝ)/N < 7*ε := by simpa only [hDiff] using hΔHi
      _ ≤ 8*ε := by linarith
      _ = ((2^d*(fillPrefixPool (r := r) W).card:ℕ):ℝ)/N := (fill_capacity_normalized hWc).symm
    exact_mod_cast (div_le_div_iff_of_pos_right hN).1 h.le
  have hfD := reedMuller_weight_divisible hf
  change reedMullerLatticeStep m R ∣ rmWordWeight f at hfD
  change reedMullerLatticeStep m R ∣ w at hw
  rw [hLat] at hw hfD
  exact reserve_corrects_deficit hV ha hW hM hs hm hr hL hStart
    (Nat.dvd_sub hw hfD) hMin hCap

open Lean in
run_cmd do
  for ax in ← collectAxioms ``exact_shell_from_annular_prefixes do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in exact reserve construction"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
