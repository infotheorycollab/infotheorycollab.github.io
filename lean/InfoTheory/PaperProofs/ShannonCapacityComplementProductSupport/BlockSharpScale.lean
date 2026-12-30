import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockSharpInfima
import Lean.Util.CollectAxioms

/-!
# The sharp logarithmic constant for the two block-rank infima
-/

open scoped BigOperators Topology

namespace InfoTheory.PaperProofs.ShannonCapacityComplementProduct

private noncomputable def lowerScaleCoefficient (p : ℕ) : ℝ :=
  Real.sqrt ((1 - 1 / (p : ℝ) ^ 2) * (2 - 1 / Real.log (p : ℝ)))

private noncomputable def upperProductCoefficient (p : ℕ) : ℝ :=
  4 + 2 * (Real.log (Real.log (p : ℝ)) / Real.log (p : ℝ)) +
    (2 * Real.log 4 + 4) / Real.log (p : ℝ)

private lemma sharp_block_lower_scale (p : ℕ) (hp : 4 ≤ p)
    (hLog : 1 ≤ Real.log (p : ℝ)) :
    let k := p ^ 2 - 1
    let r := sharpBlockLayerSize p
    let N := Nat.choose r k
    p ≤ N ∧ 0 < T2 N ∧
      lowerScaleCoefficient p * ((p : ℝ) * Real.log (p : ℝ)) ≤ T2 N := by
  intro k r N
  obtain ⟨hm, hpk, _, hSize, hR, _⟩ := sharp_block_layer_parameters p hp hLog
  let x := (p : ℝ)
  let L := Real.log x
  let S := Real.log (N : ℝ)
  have hx : (4 : ℝ) ≤ x := by
    dsimp only [x]
    exact_mod_cast hp
  have hxPos : 0 < x := by linarith only [hx]
  have hLPos : 0 < L := by linarith only [hLog]
  have hkPos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkVal : (k : ℝ) = x ^ 2 - 1 := by
    dsimp only [k, x]
    have hkOne : 1 ≤ p ^ 2 := by nlinarith
    rw [Nat.cast_sub hkOne, Nat.cast_pow, Nat.cast_one]
  have hkHalf : x ^ 2 / 2 ≤ (k : ℝ) := by
    rw [hkVal]
    nlinarith only [hx, sq_nonneg (x - 4)]
  have hrBig : x ^ 3 ≤ (r : ℝ) := (le_mul_of_one_le_right (by positivity) hLog).trans hR
  have hrk : x ≤ (r : ℝ) / (k : ℝ) := by
    apply (le_div_iff₀ hkPos).mpr
    calc
      _ ≤ x * x ^ 2 := mul_le_mul_of_nonneg_left (by linarith only [hkVal]) hxPos.le
      _ = _ := by ring
      _ ≤ _ := hrBig
  have hPow : x ^ k ≤ (N : ℝ) :=
    (pow_le_pow_left₀ hxPos.le hrk _).trans (pow_div_le_choose r k (by omega) (by omega))
  have hN : p ≤ N := by
    have hLe : x ≤ x ^ k := by
      simpa using pow_le_pow_right₀ (by linarith only [hx] : 1 ≤ x) (show 1 ≤ k by omega)
    have hCast : (p : ℝ) ≤ (N : ℝ) := hLe.trans hPow
    exact_mod_cast hCast
  have hS : (k : ℝ) * L ≤ S := by
    have h := Real.log_le_log (pow_pos hxPos _) hPow
    rw [Real.log_pow] at h
    exact h
  have hLk : 0 < (k : ℝ) * L := mul_pos hkPos hLPos
  have hSPos : 0 < S := hLk.trans_le hS
  have hLnS : 2 * L - 1 ≤ Real.log S := by
    have hL1 : 1 ≤ L := hLog
    have hSBig : x ^ 2 / 2 ≤ S := hkHalf.trans
      ((le_mul_of_one_le_right hkPos.le hL1).trans hS)
    have h := Real.log_le_log (show 0 < x ^ 2 / 2 by positivity) hSBig
    rw [Real.log_div (pow_pos hxPos _).ne' (by norm_num), Real.log_pow] at h
    norm_num at h
    change 2 * L ≤ Real.log S + Real.log 2 at h
    have hTwo := Real.log_two_lt_d9
    linarith only [h, hTwo]
  have hLnSPos : 0 < Real.log S := by
    have hL1 : 1 ≤ L := hLog
    linarith only [hLnS, hL1]
  refine ⟨hN, Real.sqrt_pos.mpr (mul_pos hSPos hLnSPos), ?_⟩
  have hProd : ((k : ℝ) * L) * (2 * L - 1) ≤ S * Real.log S :=
    mul_le_mul hS hLnS (by have hL1 : 1 ≤ L := hLog; linarith only [hL1]) hSPos.le
  have hFactor : (1 - 1 / x ^ 2) * (2 - 1 / L) * (x * L) ^ 2 =
      ((k : ℝ) * L) * (2 * L - 1) := by
    rw [hkVal]
    field_simp [hxPos.ne', hLPos.ne']
  change Real.sqrt ((1 - 1 / x ^ 2) * (2 - 1 / L)) * (x * L) ≤ Real.sqrt (S * Real.log S)
  have hSqrt : Real.sqrt ((x * L) ^ 2) = x * L := Real.sqrt_sq (mul_nonneg hxPos.le hLPos.le)
  rw [← hSqrt, ← Real.sqrt_mul' _ (sq_nonneg (x * L)), hFactor]
  exact Real.sqrt_le_sqrt hProd

private lemma sharp_block_upper_product (p : ℕ) (hp : 4 ≤ p)
    (hLog : 1 ≤ Real.log (p : ℝ)) (R Q : ℝ) (hRPos : 0 < R) (hQPos : 0 < Q) :
    let m := p - 1
    let r := sharpBlockLayerSize p
    R ≤ (Nat.choose r m : ℝ) →
    Q ≤ (↑(∑ i ∈ Finset.range (m + 1), Nat.choose r i) : ℝ) →
    Real.log (R * Q) ≤ upperProductCoefficient p * ((p : ℝ) * Real.log (p : ℝ)) := by
  intro m r hR hQ
  obtain ⟨hm, hpk, hDiv, hSize, hRlow, hRup⟩ := sharp_block_layer_parameters p hp hLog
  obtain ⟨_, hErr⟩ := sharp_block_choose_errors p hp hLog
  let x := (p : ℝ)
  let L := Real.log x
  let B := (Nat.choose r m : ℝ)
  have hx : (4 : ℝ) ≤ x := by
    dsimp only [x]
    exact_mod_cast hp
  have hxPos : 0 < x := by linarith only [hx]
  have hLPos : 0 < L := by linarith only [hLog]
  have hL1 : 1 ≤ L := hLog
  have hB : 0 < B := hRPos.trans_le hR
  have hmPos : 0 < (m : ℝ) := Nat.cast_pos.mpr (show 0 < m from hm)
  have hrPos : 0 < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmVal : (m : ℝ) = x - 1 := by
    dsimp only [m, x]
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hmHalf : x / 2 ≤ (m : ℝ) := by linarith only [hmVal, hx]
  have hrm : (r : ℝ) / (m : ℝ) ≤ 4 * x ^ 2 * L := by
    apply (div_le_iff₀ hmPos).mpr
    calc
      _ ≤ 2 * x ^ 3 * L := hRup
      _ = (4 * x ^ 2 * L) * (x / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmHalf (by positivity)
  have hLogRatio : Real.log ((r : ℝ) / (m : ℝ)) ≤ Real.log 4 + 2 * L + Real.log L := by
    have h := Real.log_le_log (div_pos hrPos hmPos) hrm
    rw [Real.log_mul (by positivity : 4 * x ^ 2 ≠ 0) hLPos.ne',
      Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (pow_pos hxPos 2).ne', Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have hChoose := choose_le_exp_mul_div_pow r m hm (by omega)
  have hLogChoose : Real.log B ≤ (m : ℝ) * (1 + Real.log ((r : ℝ) / (m : ℝ))) := by
    have h := Real.log_le_log hB hChoose
    rw [Real.log_pow, show Real.exp 1 * (r : ℝ) / (m : ℝ) =
        Real.exp 1 * ((r : ℝ) / (m : ℝ)) by ring,
      Real.log_mul (Real.exp_pos _).ne' (div_pos hrPos hmPos).ne', Real.log_exp] at h
    exact h
  have hCoefficientNonneg : 0 ≤ 1 + (Real.log 4 + 2 * L + Real.log L) := by
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have hLnL : 0 ≤ Real.log L := Real.log_nonneg hL1
    linarith only [h4, hLnL, hLPos]
  have hLogB : Real.log B ≤ x * (1 + (Real.log 4 + 2 * L + Real.log L)) := by
    calc
      _ ≤ (m : ℝ) * (1 + Real.log ((r : ℝ) / (m : ℝ))) := hLogChoose
      _ ≤ (m : ℝ) * (1 + (Real.log 4 + 2 * L + Real.log L)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hLogRatio]) hmPos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hmVal]) hCoefficientNonneg
  have hQBound : Q ≤ (1 + 2 / L) * B :=
    hQ.trans ((div_le_iff₀ hB).mp hErr)
  have hFactor : 0 < 1 + 2 / L := by positivity
  have hLogQ := Real.log_le_log hQPos hQBound
  rw [Real.log_mul hFactor.ne' hB.ne'] at hLogQ
  have hLogFactor : Real.log (1 + 2 / L) ≤ 2 / L := by
    linarith only [Real.log_le_sub_one_of_pos hFactor]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hLogFactor' : 2 / L ≤ (2 / L) * (x * L) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hx1 hL1)
  have hLogR := Real.log_le_log hRPos hR
  rw [Real.log_mul hRPos.ne' hQPos.ne']
  calc
    _ ≤ 2 * (x * (1 + (Real.log 4 + 2 * L + Real.log L))) + (2 / L) * (x * L) := by
      linarith only [hLogR, hLogQ, hLogFactor, hLogFactor', hLogB]
    _ = _ := by
      change _ = (4 + 2 * (Real.log L / L) + (2 * Real.log 4 + 4) / L) * (x * L)
      field_simp [hLPos.ne']
      ring


/-- The logarithm of the product of the two infima attains the uniform (2sqrt{2})
barrier along the manuscript's sharp prime layers. -/
theorem sharp_block_rank_infima_log_product (hHA : HaemersAlonBounds) (p : ℕ → ℕ)
    (hPrime : ∀ n, (p n).Prime) (hInf : Filter.Tendsto p Filter.atTop Filter.atTop) :
    let r := fun n => sharpBlockLayerSize (p n)
    let k := fun n => (p n) ^ 2 - 1
    let N := fun n => Nat.choose (r n) (k n)
    let R := fun n => sInf (graphBlockRanks (r n) (k n) (p n))
    let Q := fun n => sInf (complementInvariantBlockRanks (r n) (k n) (p n))
    Filter.Tendsto (fun n => Real.log (R n * Q n) / T2 (N n)) Filter.atTop
      (nhds (2 * Real.sqrt 2)) := by
  intro r k N R Q
  have hP : Filter.Tendsto (fun n => (p n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hInf
  have hL := Real.tendsto_log_atTop.comp hP
  have hBase : ∀ᶠ n in Filter.atTop, 4 ≤ p n ∧ 1 ≤ Real.log (p n : ℝ) :=
    (hInf.eventually (Filter.eventually_ge_atTop 4)).and
      (hL.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  have hN : Filter.Tendsto N Filter.atTop Filter.atTop := by
    exact Filter.tendsto_atTop_mono' Filter.atTop
      (hBase.mono fun n h => (sharp_block_lower_scale (p n) h.1 h.2).1) hInf
  have hPow : Filter.Tendsto (fun n => (p n : ℝ) ^ 2) Filter.atTop Filter.atTop :=
    (Filter.tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hP
  have hInvSq : Filter.Tendsto (fun n => 1 / (p n : ℝ) ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hPow
  have hInvL : Filter.Tendsto (fun n => 1 / Real.log (p n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hL
  have hLL : Filter.Tendsto (fun n => Real.log (Real.log (p n : ℝ)) / Real.log (p n : ℝ))
      Filter.atTop (nhds 0) :=
    (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
      Filter.Tendsto (fun x : ℝ => Real.log x / x) Filter.atTop (nhds 0)).comp hL
  have hOne : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hTwo : Filter.Tendsto (fun _ : ℕ => (2 : ℝ)) Filter.atTop (nhds 2) := tendsto_const_nhds
  have hFour : Filter.Tendsto (fun _ : ℕ => (4 : ℝ)) Filter.atTop (nhds 4) := tendsto_const_nhds
  have hErr : Filter.Tendsto (fun n => (2 * Real.log 4 + 4) / Real.log (p n : ℝ))
      Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop hL
  have hLower : Filter.Tendsto (fun n => lowerScaleCoefficient (p n))
      Filter.atTop (nhds (Real.sqrt 2)) := by
    simpa [lowerScaleCoefficient] using (((hOne.sub hInvSq).mul (hTwo.sub hInvL)).sqrt)
  have hUpper : Filter.Tendsto (fun n => upperProductCoefficient (p n))
      Filter.atTop (nhds 4) := by
    simpa [upperProductCoefficient] using ((hFour.add (hTwo.mul hLL)).add hErr)
  have hSqrt : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hRatio : Filter.Tendsto
      (fun n => upperProductCoefficient (p n) / lowerScaleCoefficient (p n))
      Filter.atTop (nhds (2 * Real.sqrt 2)) := by
    have hConstant : (4 : ℝ) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
      apply (div_eq_iff hSqrt.ne').mpr
      have hSquare := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
      nlinarith only [hSquare]
    exact hConstant ▸ hUpper.div hLower hSqrt.ne'
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := (2 * Real.sqrt 2 - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith only [ha]
    obtain ⟨N₀, hUniform⟩ := block_fitting_uniform_lower_bound ε hε
    filter_upwards [hBase, hN.eventually (Filter.eventually_ge_atTop N₀)] with n hn hN₀
    let : Fact (p n).Prime := ⟨hPrime n⟩
    obtain ⟨hm, hpk, hDiv, hSize, _, _⟩ := sharp_block_layer_parameters (p n) hn.1 hn.2
    obtain ⟨hLowerR, _, hLowerQ, _⟩ := sharp_block_rank_infima_bounds hHA (p n) hn.1 hn.2
    obtain ⟨_, hT, _⟩ := sharp_block_lower_scale (p n) hn.1 hn.2
    have hkPos : 1 ≤ k n := by
      change 1 ≤ p n ^ 2 - 1
      omega
    have hrBig : 2 * k n ≤ r n := by
      change 2 * (p n ^ 2 - 1) ≤ sharpBlockLayerSize (p n)
      omega
    have hUniformN := hUniform (r n) (k n) (p n) (R n) (Q n)
      (by omega) hkPos hrBig hN₀ (by rw [ite_eq_left hpk]; exact hLowerR)
      (by rw [hDiv]; exact hLowerQ)
    exact lt_of_lt_of_le (by dsimp [ε]; linarith only [ha]) ((le_div_iff₀ hT).mpr hUniformN)
  · intro a ha
    filter_upwards [hBase, hRatio.eventually (gt_mem_nhds ha),
      hLower.eventually (lt_mem_nhds hSqrt),
      hUpper.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 4))]
      with n hn haN hCoeffL hCoeffU
    let : Fact (p n).Prime := ⟨hPrime n⟩
    obtain ⟨hm, hpk, hDiv, hSize, _, _⟩ := sharp_block_layer_parameters (p n) hn.1 hn.2
    obtain ⟨hLowerR, hUpperR, hLowerQ, hUpperQ⟩ :=
      sharp_block_rank_infima_bounds hHA (p n) hn.1 hn.2
    obtain ⟨_, hT, hScale⟩ := sharp_block_lower_scale (p n) hn.1 hn.2
    have hRpos : 0 < R n :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).trans_le hLowerR
    have hQpos : 0 < Q n :=
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).trans_le hLowerQ
    let y := (p n : ℝ) * Real.log (p n : ℝ)
    have hy : 0 < y := mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith only [hn.2])
    have hProduct := sharp_block_upper_product (p n) hn.1 hn.2 (R n) (Q n)
      hRpos hQpos hUpperR hUpperQ
    have hBound : Real.log (R n * Q n) / T2 (N n) ≤
        upperProductCoefficient (p n) / lowerScaleCoefficient (p n) := by
      calc
        _ ≤ upperProductCoefficient (p n) * y / T2 (N n) :=
          div_le_div_of_nonneg_right hProduct hT.le
        _ ≤ upperProductCoefficient (p n) * y / (lowerScaleCoefficient (p n) * y) :=
          div_le_div_of_nonneg_left (mul_nonneg hCoeffU.le hy.le) (mul_pos hCoeffL hy) hScale
        _ = _ := mul_div_mul_right _ _ hy.ne'
    exact hBound.trans_lt haN

end InfoTheory.PaperProofs.ShannonCapacityComplementProduct

open Lean InfoTheory.PaperProofs.ShannonCapacityComplementProduct in
run_cmd do
  let decl := ``sharp_block_rank_infima_log_product
  let axioms ← collectAxioms decl
  unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "Unexpected axioms for {decl}: {axioms}"
