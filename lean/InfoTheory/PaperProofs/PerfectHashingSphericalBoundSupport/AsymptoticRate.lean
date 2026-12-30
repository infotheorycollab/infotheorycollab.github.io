import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.SphericalLift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecificLimits.Basic
import Lean.Util.CollectAxioms

/-! Passing from finite perfect hash codes to an asymptotic spherical rate
inequality. -/

open InfoTheory Filter Set Topology Real Finset

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

noncomputable section

/-- All sizes attained by perfect k-hash codes of length n. -/
def perfectHashSizes (k n : ℕ) : Set ℕ :=
  {m | ∃ C : Finset (Fin n → Fin k), IsPerfectHashCode k n C ∧ C.card = m}

/-- The largest code size at block length n. -/
def perfectHashMax (k n : ℕ) : ℕ := sSup (perfectHashSizes k n)

/-- The manuscript's asymptotic rate in bits. -/
def perfectHashRate (k : ℕ) : ℝ :=
  limsup (fun n : ℕ => log2 (perfectHashMax k n : ℝ)/n) atTop

private theorem perfectHashSizes_bdd (k n : ℕ) : BddAbove (perfectHashSizes k n) := by
  refine ⟨k^n,?_⟩
  rintro m ⟨C,_,rfl⟩
  exact C.card_le_univ.trans_eq (by simp)

private theorem perfectHashMax_attained {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃ C : Finset (Fin n → Fin k), IsPerfectHashCode k n C ∧ C.card = perfectHashMax k n := by
  classical
  letI : NeZero k := ⟨by omega⟩
  have he : 1 ∈ perfectHashSizes k n := by
    refine ⟨{fun _ => 0},?_,rfl⟩
    intro S hS hc
    have h : S.card ≤ ({fun _ : Fin n => (0 : Fin k)} : Finset (Fin n → Fin k)).card := card_le_card hS
    simp only [Finset.card_singleton,hc] at h
    omega
  exact Nat.sSup_mem ⟨1,he⟩ (perfectHashSizes_bdd k n)

private theorem perfectHashMax_pos {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : 0 < perfectHashMax k n := by
  classical
  letI : NeZero k := ⟨by omega⟩
  apply le_csSup (perfectHashSizes_bdd k n)
  refine ⟨{fun _ => 0},?_,rfl⟩
  intro S hS hc
  have h : S.card ≤ ({fun _ : Fin n => (0 : Fin k)} : Finset (Fin n → Fin k)).card := card_le_card hS
  simp only [Finset.card_singleton,hc] at h
  omega

private theorem codeRate_bounds {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    0 ≤ log2 (perfectHashMax k n : ℝ)/n ∧ log2 (perfectHashMax k n : ℝ)/n ≤ log2 (k:ℝ) := by
  have hM : 1 ≤ (perfectHashMax k n : ℝ) := by
    exact_mod_cast (show 1 ≤ perfectHashMax k n from perfectHashMax_pos hk n)
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlog : 0 ≤ log2 (k:ℝ) := div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))
    (log_pos one_lt_two).le
  have hnum : 0 ≤ log2 (perfectHashMax k n : ℝ) :=
    div_nonneg (log_nonneg hM) (log_pos one_lt_two).le
  refine ⟨div_nonneg hnum (Nat.cast_nonneg _),?_⟩
  by_cases hn : n = 0
  · simp [hn,hlog]
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  apply (div_le_iff₀ hn').mpr
  have hm : (perfectHashMax k n : ℝ) ≤ (k:ℝ)^n := by
    obtain ⟨C,_,hc⟩ := perfectHashMax_attained hk n
    rw [← hc]
    exact_mod_cast (C.card_le_univ.trans_eq (by simp) : C.card ≤ k^n)
  have hu := div_le_div_of_nonneg_right (Real.log_le_log (by linarith only [hM]) hm) (log_pos one_lt_two).le
  rw [Real.log_pow] at hu
  unfold log2
  linarith only [hu, show Real.log (k:ℝ) / Real.log 2 * (n:ℝ) = (n:ℝ) * Real.log k / Real.log 2 by ring]

private theorem log2_ge_zero_of_card {M : ℕ} (hM : 1 ≤ M) : 0 ≤ log2 (M:ℝ) :=
  div_nonneg (log_nonneg (by exact_mod_cast hM)) (log_pos one_lt_two).le

private theorem log2_le_of_card {M N : ℕ} (hM : 0 < M) (hle : M ≤ N) : log2 (M:ℝ) ≤ log2 (N:ℝ) :=
  div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hM) (by exact_mod_cast hle))
    (log_pos one_lt_two).le

/-- Along any sequence of positive asymptotic rate the codebook sizes
diverge, and the weighted Hansel distance has the same limiting rate. -/
theorem hanselDistance_limit {k : ℕ} (hk : 4 ≤ k) {b M : ℕ → ℕ}
    (hb : Tendsto b atTop atTop) {R : ℝ} (hRp : 0 < R)
    (hr : Tendsto (fun j => log2 (M j : ℝ)/(b j : ℝ)) atTop (𝓝 R)) :
    Tendsto M atTop atTop ∧
      Tendsto (fun j => hanselDistance k (M j)/(b j : ℝ)) atTop (𝓝 R) := by
  let B (j : ℕ) : ℝ := b j
  let A (j : ℕ) : ℝ := M j
  have hBr : Tendsto B atTop atTop := tendsto_natCast_atTop_atTop.comp hb
  have hBp : ∀ᶠ j in atTop, 0 < B j := hBr.eventually_gt_atTop 0
  have hlogs : Tendsto (fun j => log2 (A j)) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (hBr.const_mul_atTop (show 0 < R/2 by positivity))
    filter_upwards [hr.eventually (lt_mem_nhds (show R/2 < R by linarith)),hBp] with j hj hp
    exact ((lt_div_iff₀ hp).mp hj).le
  have hM : Tendsto M atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [hlogs.eventually_gt_atTop (max 0 (log2 (N:ℝ)))] with j hj
    by_contra! h
    by_cases h0 : M j = 0
    · have hz : log2 (A j) = 0 := by simp [A,h0,log2]
      exact (not_lt_of_ge (le_max_left _ _)) (hz ▸ hj)
    · exact (not_lt_of_ge ((log2_le_of_card (Nat.pos_of_ne_zero h0) h.le).trans (le_max_right _ _))) hj
  refine ⟨hM,?_⟩
  have hInvB : Tendsto (fun j => 1/B j) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hb
  have hShift : Tendsto (fun j => log2 ((M j-(k-2) : ℕ) : ℝ)/B j) atTop (𝓝 R) := by
    have hlo : Tendsto (fun j => log2 (A j)/B j-1/B j) atTop (𝓝 R) := by
      simpa only [sub_zero] using hr.sub hInvB
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hr
    · filter_upwards [hM.eventually_ge_atTop (2*(k-2)), hBp] with j hj hp
      have hAj : 0 < A j := by dsimp [A]; exact_mod_cast (show 0 < M j by omega)
      have hnat : k-2 ≤ M j := by omega
      have hAm : A j/2 ≤ ((M j-(k-2) : ℕ) : ℝ) := by
        rw [Nat.cast_sub hnat]
        have hcast : (2:ℝ)*((k-2 : ℕ) : ℝ) ≤ A j := by dsimp [A]; exact_mod_cast hj
        linarith only [hcast]
      have hl := Real.log_le_log (half_pos hAj) hAm
      rw [Real.log_div hAj.ne' (by norm_num)] at hl
      have hd := div_le_div_of_nonneg_right hl (log_pos one_lt_two).le
      rw [sub_div,div_self (log_pos one_lt_two).ne'] at hd
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hd hp.le
    · filter_upwards [hM.eventually_ge_atTop (2*(k-2)), hBp] with j hj hp
      apply div_le_div_of_nonneg_right _ hp.le
      exact log2_le_of_card (by omega) (Nat.sub_le _ _)
  have hAinv : Tendsto (fun j => 1/A j) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp hM
  have hBern : Tendsto (fun j => (1-(k-2 : ℕ)/(A j))^(k-3)) atTop (𝓝 (1:ℝ)) := by
    have h1 : Tendsto (fun j => ((k-2 : ℕ) : ℝ)/(A j)) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := ((k-2 : ℕ) : ℝ))).mul hAinv
      rw [mul_zero] at h
      refine h.congr fun j => ?_
      rw [mul_one_div]
    have h3 := ((tendsto_const_nhds (x := (1:ℝ))).sub h1).pow (k-3)
    rw [sub_zero, one_pow] at h3
    exact h3
  simpa [hanselDistance, A, B, mul_div_assoc] using hBern.mul hShift

/-- A positive perfect-hash rate is bounded by the spherical exponent at
every inner-product threshold strictly above the limiting lift threshold. -/
theorem perfect_hash_spherical_rate (hKL : KabatianskyLevenshteinBound) {d : ℕ} (hk : 4 ≤ d+1)
    (hR : 0 < perfectHashRate (d+1)) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hs' : 1-perfectHashRate (d+1)/fkConstant (d+1) < s) :
    perfectHashRate (d+1) ≤ (d:ℝ)*klExponent s := by
  classical
  let k := d+1
  let R := perfectHashRate k
  let F := fkConstant k
  let r (n : ℕ) := log2 (perfectHashMax k n : ℝ)/(n:ℝ)
  have hk2 : 2 ≤ k := by dsimp [k]; omega
  have hF : 0 < F := fkConstant_pos (by omega)
  have hd0 : 0 < d := by omega
  have hd : (0:ℝ) < d := by exact_mod_cast hd0
  have hBound : IsBoundedUnder (· ≤ ·) atTop r :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (codeRate_bounds hk2 n).2)
  have hCobound : IsCoboundedUnder (· ≤ ·) atTop r :=
    isCoboundedUnder_le_of_le _ (fun n => (codeRate_bounds hk2 n).1)
  obtain ⟨b,hlim,hb⟩ := exists_seq_tendsto_limsup hCobound hBound
  choose C hC hcard using fun j : ℕ => perfectHashMax_attained hk2 (b j)
  let M (j : ℕ) := (C j).card
  have hlim' : Tendsto (fun j => log2 (M j : ℝ)/(b j : ℝ)) atTop (𝓝 R) := by
    convert hlim using 1
    ext j
    simp [M,hcard,r]
    rfl
  obtain ⟨hM,hH⟩ := hanselDistance_limit hk hb hR hlim'
  let η := (R-(1-s)*F)/(4*(1-s))
  have hmargin : (1-s)*F < R :=
    (lt_div_iff₀ hF).mp (by change 1-s < R/F; linarith only [hs'])
  have hη : 0 < η :=
    div_pos (sub_pos.mpr hmargin) (mul_pos (by norm_num) (sub_pos.mpr hs.2))
  let L := F+2*η
  let w := η/(F/2+η)
  have hL : 0 < L := by dsimp [L]; positivity
  have hw : 0 < w := by dsimp [w]; positivity
  have hdrop : 1-R/L < s := by
    have he : (1-s)*L = (1-s)*F+(R-(1-s)*F)/2 := by
      dsimp only [L,η]
      have hne : 1-s ≠ 0 := (sub_pos.mpr hs.2).ne'
      field_simp <;> ring
    have hh : (1-s)*L < R := by rw [he]; linarith only [hmargin]
    linarith only [(lt_div_iff₀ hL).mpr hh]
  have hLlim : Tendsto (fun j => 1-(hanselDistance k (M j)/(b j : ℝ))/L) atTop (𝓝 (1-R/L)) :=
    tendsto_const_nhds.sub (hH.div_const L)
  let N (j : ℕ) := b j*d+1
  have hN : Tendsto N atTop atTop := by
    apply tendsto_atTop_mono (f := b)
    · intro j
      show b j ≤ b j*d+1
      have h : b j*1 ≤ b j*d := Nat.mul_le_mul_left _ hd0
      omega
    · exact hb
  have hPacking : ∀ᶠ j in atTop, (M j : ℝ)*w ≤ sphericalCodeMax (N j) s := by
    filter_upwards [hb.eventually_gt_atTop 0,hM.eventually_ge_atTop k,
      hLlim.eventually (gt_mem_nhds hdrop)] with j hp hbig hh
    have hdist : 1-hanselDistance k (M j)/(L*(b j : ℝ)) ≤ s := by
      simpa only [div_div, mul_comm (b j : ℝ) L] using hh.le
    exact perfect_hash_spherical_lift hp hk (hC j) hbig hη hs.2 hdist
  have hNlim : Tendsto (fun j => (d:ℝ)+1/(b j : ℝ)) atTop (𝓝 (d:ℝ)) := by
    have h := (tendsto_const_nhds (x := (d:ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat.comp hb)
    rw [add_zero] at h
    exact h
  have hWlim : Tendsto (fun j => log2 w/(b j : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (log2 w)).comp hb
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε/(d:ℝ)
  have hδ : 0 < δ := div_pos hε hd
  let θ := Real.arccos s
  have hθ : 0 < θ := Real.arccos_pos.mpr hs.2
  have hθ' : θ < Real.pi/2 := Real.arccos_lt_pi_div_two.mpr hs.1
  have hcos : Real.cos θ = s := Real.cos_arccos (by linarith [hs.1]) hs.2.le
  have hKL' := hKL θ hθ hθ' δ hδ
  rw [kl_sine_eq_cosine hθ hθ',hcos] at hKL'
  have hle := hN.eventually hKL'
  have hRlim : Tendsto (fun j => log2 (M j : ℝ)/(b j : ℝ)+log2 w/(b j : ℝ)) atTop (𝓝 R) := by
    simpa only [add_zero] using hlim'.add hWlim
  have hSbound : R ≤ (d:ℝ)*(klExponent s+δ) := by
    apply le_of_tendsto_of_tendsto hRlim (hNlim.mul tendsto_const_nhds)
    filter_upwards [hPacking,hM.eventually_ge_atTop k,hb.eventually_gt_atTop 0,hle] with j hP hj hbj hkl
    have hMj : (0:ℝ) < M j := by exact_mod_cast (show 0 < M j by omega)
    have hbj' : (0:ℝ) < b j := by exact_mod_cast hbj
    have hNj' : (0:ℝ) < N j := by exact_mod_cast (show 0 < N j by dsimp [N]; omega)
    have hf := div_le_div_of_nonneg_right (Real.log_le_log (mul_pos hMj hw) hP) (log_pos one_lt_two).le
    rw [Real.log_mul hMj.ne' hw.ne',add_div] at hf
    change log2 (M j : ℝ)+log2 w ≤ log2 (sphericalCodeMax (N j) s : ℝ) at hf
    have hp := (div_le_iff₀ hNj').mp hkl
    have hNratio : (N j : ℝ)/(b j : ℝ) = (d:ℝ)+1/(b j : ℝ) := by
      dsimp only [N]
      push_cast
      field_simp <;> ring
    calc
      _ = (log2 (M j : ℝ)+log2 w)/(b j : ℝ) := (add_div _ _ _).symm
      _ ≤ ((klExponent s+δ)*(N j : ℝ))/(b j : ℝ) :=
        div_le_div_of_nonneg_right (hf.trans hp) hbj'.le
      _ = _ := by
        rw [mul_div_assoc,hNratio,mul_comm (klExponent s+δ)]
  convert hSbound using 1
  dsimp only [δ]
  field_simp <;> ring

private theorem klExponent_right_limit {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ q : ℕ → ℝ, (∀ j, q j ∈ Set.Ioo (0:ℝ) 1 ∧ s < q j) ∧
      Tendsto (fun j => klExponent (q j)) atTop (𝓝 (klExponent s)) := by
  let p (j : ℕ) : ℝ := 1/(((j+1 : ℕ) : ℝ)+1)
  let q (j : ℕ) := s+(1-s)*p j
  have hp : Tendsto p atTop (𝓝 0) := by
    refine ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)).congr
      fun j => ?_
    simp only [p, Function.comp_apply]
    push_cast
    ring
  have hq : Tendsto q atTop (𝓝 s) := by
    simpa only [add_zero,mul_zero] using tendsto_const_nhds.add (tendsto_const_nhds.mul hp)
  have hq' (j : ℕ) : q j ∈ Set.Ioo (0:ℝ) 1 ∧ s < q j := by
    have hden : 1 < ((j+1 : ℕ) : ℝ)+1 := by push_cast; linarith only [Nat.cast_nonneg (α:=ℝ) j]
    have hp0 : 0 < p j := div_pos one_pos (zero_lt_one.trans hden)
    have hp1 : p j < 1 := (div_lt_one (zero_lt_one.trans hden)).mpr hden
    have hsq : s < q j := by dsimp [q]; linarith only [mul_pos (sub_pos.mpr hs.2) hp0]
    have hq1 : q j < 1 := by
      dsimp [q]
      nlinarith only [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hp1)]
    exact ⟨⟨hs.1.trans_lt hsq,hq1⟩,hsq⟩
  refine ⟨q,hq',?_⟩
  have hWithin : Tendsto q atTop (𝓝[Set.Ico 0 1] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq,Eventually.of_forall fun j => ⟨(hq' j).1.1.le,(hq' j).1.2⟩⟩
  exact (klExponent_continuous s hs).tendsto.comp hWithin

/-- The general spherical-code upper bound and its unique rate root. The
only externally cited input is the exact acute-angle spherical-code bound. -/
theorem perfect_hash_rate_le_unique_root (hKL : KabatianskyLevenshteinBound)
    {k : ℕ} (hk : 4 ≤ k) :
    ∃! ρ : ℝ, 0 < ρ ∧ ρ < fkConstant k ∧
      ρ = ((k-1 : ℕ) : ℝ)*klExponent (1-ρ/fkConstant k) ∧ perfectHashRate k ≤ ρ := by
  obtain ⟨ρ,hρ,huniq⟩ := spherical_root_unique hk
  refine ⟨ρ,⟨hρ.1,hρ.2.1,hρ.2.2,?_⟩,fun σ hσ => huniq σ ⟨hσ.1,hσ.2.1,hσ.2.2.1⟩⟩
  let R := perfectHashRate k
  let F := fkConstant k
  let d : ℝ := ((k-1 : ℕ) : ℝ)
  have hF : 0 < F := fkConstant_pos (by omega)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < k-1 by omega)
  by_cases hR : R ≤ 0
  · exact hR.trans hρ.1.le
  have hR0 := lt_of_not_ge hR
  have hbnd (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) (hs' : 1-R/F < s) : R ≤ d*klExponent s := by
    let m := k-1
    have he : m+1 = k := Nat.sub_add_cancel (by omega)
    have h := perfect_hash_spherical_rate (d := m) hKL (by rw [he]; exact hk)
      (by rw [he]; exact hR0) hs (by rw [he]; exact hs')
    rw [he] at h
    exact h
  have hRF : R < F := by
    by_contra! h
    have hth : 1 - R/F ≤ 0 := by linarith only [(le_div_iff₀ hF).mpr (show 1*F ≤ R by simpa only [one_mul] using h)]
    obtain ⟨q,hq,hl⟩ := klExponent_right_limit (show (0:ℝ) ∈ Set.Ico 0 1 by norm_num)
    have H : R ≤ d*klExponent 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_const_nhds.mul hl) (fun j => hbnd _ (hq j).1 (hth.trans_lt (hq j).2))
    rw [klExponent_zero,mul_zero] at H
    exact hR H
  have harg : 1-R/F ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hF).mpr hRF),by linarith only [div_pos hR0 hF]⟩
  obtain ⟨q,hq,hl⟩ := klExponent_right_limit (show 1-R/F ∈ Set.Ico (0:ℝ) 1 from ⟨harg.1.le,harg.2⟩)
  have H : R ≤ d*klExponent (1-R/F) := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_const_nhds.mul hl) (fun j => hbnd _ (hq j).1 (hq j).2)
  by_contra! h
  have hargρ : 1-ρ/F ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hF).mpr hρ.2.1),by linarith only [div_pos hρ.1 hF]⟩
  have hh := mul_lt_mul_of_pos_left
    (klExponent_strictMono harg hargρ (by linarith only [div_lt_div_of_pos_right h hF])) hd
  have hr : ρ = d * klExponent (1-ρ/F) := hρ.2.2
  linarith only [hh,hr,H,h]

/-- The four-symbol specialization agrees with the tuple-based four-hash
predicate. -/
theorem perfectHashCode_four_iff {n : ℕ} (C : Finset (Fin n → Fin 4)) :
    IsPerfectHashCode 4 n C ↔ InfoTheory.Problems.PerfectHashingFourCapacity.IsFourHashCode n C := by
  classical
  constructor
  · intro h x hx y hy z hz w hw hxy hxz hxw hyz hyw hzw
    let T : Finset (Fin n → Fin 4) := {x,y,z,w}
    have hT : T ⊆ C := by simp [T,Finset.insert_subset_iff,hx,hy,hz,hw]
    have hc : T.card = 4 := Finset.card_eq_four.mpr ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩
    obtain ⟨i,hi⟩ := h T hT hc
    have hX : x ∈ T := by simp [T]
    have hY : y ∈ T := by simp [T]
    have hZ : z ∈ T := by simp [T]
    have hW : w ∈ T := by simp [T]
    exact ⟨i,fun he => hxy (hi hX hY he),fun he => hxz (hi hX hZ he),
      fun he => hxw (hi hX hW he),fun he => hyz (hi hY hZ he),
      fun he => hyw (hi hY hW he),fun he => hzw (hi hZ hW he)⟩
  · intro h T hT hc
    obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := Finset.card_eq_four.mp hc
    obtain ⟨i,hxy',hxz',hxw',hyz',hyw',hzw'⟩ := h x (hT (by simp)) y (hT (by simp))
      z (hT (by simp)) w (hT (by simp)) hxy hxz hxw hyz hyw hzw
    refine ⟨i,?_⟩
    intro a ha b hb he
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      first | rfl | solve_by_elim [False.elim,Eq.symm]

/-- The limsup of maximal rates equals the eventual-upper-bound definition
used for the four-symbol capacity. -/
theorem perfectHashRate_four_eq :
    perfectHashRate 4 = InfoTheory.Problems.PerfectHashingFourCapacity.fourHashRate := by
  classical
  unfold perfectHashRate InfoTheory.Problems.PerfectHashingFourCapacity.fourHashRate
  rw [limsup_eq]
  congr 1
  ext r
  constructor
  · intro hr
    obtain ⟨N,hN⟩ := eventually_atTop.1 hr
    refine ⟨max N 1,by omega,?_⟩
    intro n hn C hC hhash
    have hcard : C.card ≤ perfectHashMax 4 n :=
      le_csSup (perfectHashSizes_bdd 4 n) ⟨C,(perfectHashCode_four_iff C).mpr hhash,rfl⟩
    exact le_trans (div_le_div_of_nonneg_right (log2_le_of_card hC.card_pos hcard) (Nat.cast_nonneg _))
      (hN _ (le_trans (le_max_left _ _) hn))
  · rintro ⟨N,_,hN⟩
    apply eventually_atTop.mpr
    refine ⟨N,fun n hn => ?_⟩
    obtain ⟨C,hC,hcard⟩ := perfectHashMax_attained (k:=4) (by norm_num) n
    have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact perfectHashMax_pos (by norm_num) n)
    rw [← hcard]
    exact hN n hn C hCne ((perfectHashCode_four_iff C).mp hC)

run_cmd do
  for result in #[``hanselDistance_limit, ``perfect_hash_spherical_rate,
      ``perfect_hash_rate_le_unique_root, ``perfectHashCode_four_iff,
      ``perfectHashRate_four_eq] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
