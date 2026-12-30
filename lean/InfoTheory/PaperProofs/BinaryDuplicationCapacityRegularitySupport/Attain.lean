import InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularitySupport.Cap
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Attainment, positivity, mass bounds and infinite support -/

open scoped BigOperators ENNReal
open Finset Filter Topology

namespace InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity

open InfoTheory.Problems.BinaryDuplicationChannel

variable {p : ℝ}

/-! ### Attainment through a nonnegative dual functional -/

/-- **Attainment.** Any positive capacity value is attained. -/
theorem exists_opt (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} (hc : 0 < cap κ p) :
    ∃ P, IsOpt κ p P := by
  set c := cap κ p with hcdef
  -- reference law with decay rate `c / 2`
  set θ := Real.exp (-(c / 2)) with hθ
  have t0 : 0 < θ := Real.exp_pos _
  have t1 : θ < 1 := by rw [hθ, Real.exp_lt_one_iff]; linarith
  set Q := out p (GP θ t0 t1) with hQdef
  have hQ0 : ∀ s, 0 < Q s := fun s =>
    lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (pow_pos t0 0)) (W_pos h0 h1 (Nat.zero_le s)))
      (le_out h0 h1 (GP θ t0 t1) 0 s)
  have hrow := D_row_GP h0 h1 t0 t1
  set φ : ℕ → ℝ := fun r => (D (W p r) Q).toReal with hφ
  have hlog : ∀ r : ℕ, -Real.log ((1 - θ) * θ ^ r) = -Real.log (1 - θ) + r * (c / 2) := by
    intro r
    rw [Real.log_mul (by linarith) (by positivity), Real.log_pow, hθ, Real.log_exp]; ring
  have hlog1 : 0 ≤ -Real.log (1 - θ) := by
    have := Real.log_nonpos (x := 1 - θ) (by linarith) (by linarith); linarith
  have hφle : ∀ r : ℕ, φ r ≤ -Real.log (1 - θ) + r * (c / 2) := by
    intro r
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrow r)
    rwa [ENNReal.toReal_ofReal (by rw [hlog]; positivity), hlog] at this
  have hfin : ∀ r, D (W p r) Q ≠ ⊤ := fun r => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hrow r)
  set K : ℝ := -Real.log (1 - θ) + |κ| with hK
  have hK0 : 0 ≤ K := by positivity
  set ψ : ℕ → ℝ := fun r => c * ((r + 1 : ℕ) : ℝ) - κ - φ r + K with hψ
  have hψlb : ∀ r : ℕ, c / 2 * ((r + 1 : ℕ) : ℝ) ≤ ψ r := by
    intro r
    have := hφle r
    simp only [hψ, hK]; push_cast
    have := le_abs_self κ
    nlinarith
  have hψ0 : ∀ r, 0 ≤ ψ r := fun r => le_trans (by positivity) (hψlb r)
  -- the key identity
  have key : ∀ P : PosIntDist, D (out p P) Q + ∑' r, ENNReal.ofReal (P.pmf r * ψ r) =
      ENNReal.ofReal (c * meanRunLen P - κ - (info p P).toReal + K) := by
    intro P
    have g := golden h0 h1 P (fun s => (hQ0 s).le)
    have hφs : HasSum (fun r => P.pmf r * φ r) (avgD p P Q).toReal := by
      have hle : ∀ r : ℕ, P.pmf r * φ r ≤
          P.pmf r * (-Real.log (1 - θ) + ((r + 1 : ℕ) : ℝ) * (c / 2)) := fun r => by
        apply mul_le_mul_of_nonneg_left _ (P.nonneg r)
        have := hφle r; push_cast; nlinarith
      have hs1 : Summable fun r : ℕ =>
          P.pmf r * (-Real.log (1 - θ) + ((r + 1 : ℕ) : ℝ) * (c / 2)) := by
        refine ((P.summable.mul_right (-Real.log (1 - θ))).add
          (P.mean_summable.mul_right (c / 2))).congr fun r => by ring
      have hnn : ∀ r, 0 ≤ P.pmf r * φ r := fun r =>
        mul_nonneg (P.nonneg r) ENNReal.toReal_nonneg
      have hs := Summable.of_nonneg_of_le hnn hle hs1
      have : avgD p P Q = ENNReal.ofReal (∑' r, P.pmf r * φ r) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hnn hs]
        refine tsum_congr fun r => ?_
        rw [ENNReal.ofReal_mul (P.nonneg r), hφ, ENNReal.ofReal_toReal (hfin r)]
      rw [this, ENNReal.toReal_ofReal (tsum_nonneg hnn)]
      exact hs.hasSum
    have hAfin : avgD p P Q ≠ ⊤ := by
      intro h
      have : avgD p P Q ≤ ENNReal.ofReal ((c / 2) * meanRunLen P -
          (c / 2 + Real.log (1 - θ))) := by
        refine avgD_le P (fun r => ?_) (fun r => ?_)
        · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r]
        · refine (hrow r).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [hlog]; push_cast; linarith
      rw [h] at this
      exact absurd this (by simp)
    have hDfin : D (out p P) Q ≠ ⊤ := fun h => hAfin (by rw [g, h, add_top])
    have e1 : (avgD p P Q).toReal = (info p P).toReal + (D (out p P) Q).toReal := by
      rw [g, ENNReal.toReal_add (info_ne_top h0 h1 P) hDfin]
    have hψs : HasSum (fun r => P.pmf r * ψ r) (c * meanRunLen P - κ - (avgD p P Q).toReal + K) := by
      have := ((((mean_hasSum P).mul_left c).sub ((P_hasSum P).mul_right κ)).sub hφs).add
        ((P_hasSum P).mul_right K)
      simp only [one_mul] at this
      refine this.congr_fun fun r => ?_
      simp only [hψ]; ring
    have hnn : ∀ r, 0 ≤ P.pmf r * ψ r := fun r => mul_nonneg (P.nonneg r) (hψ0 r)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn hψs.summable, hψs.tsum_eq,
      ← ENNReal.ofReal_toReal hDfin, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (hψs.nonneg hnn),
      e1]
    congr 1; ring
  -- maximizing sequence
  have hseq : ∀ n : ℕ, ∃ P : PosIntDist, c - c / 4 / ((n : ℝ) + 1) < rate κ p P := by
    intro n
    have : c - c / 4 / ((n : ℝ) + 1) < cap κ p := by
      have : 0 < c / 4 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨P, rfl⟩, hP⟩ := exists_lt_of_lt_csSup (s := Set.range (rate κ p)) ⟨_, pm 0, rfl⟩ this
    exact ⟨P, hP⟩
  choose P hP using hseq
  have hdef : ∀ n, c * meanRunLen (P n) - κ - (info p (P n)).toReal ≤
      c / 4 / ((n : ℝ) + 1) * meanRunLen (P n) := by
    intro n
    have := hP n
    rw [rate, lt_div_iff₀ (mean_pos _)] at this
    linarith
  set B := 4 * K / c with hB
  have hmean : ∀ n, meanRunLen (P n) ≤ B := by
    intro n
    have k := key (P n)
    have hlow : ENNReal.ofReal (c / 2 * meanRunLen (P n)) ≤
        ∑' r, ENNReal.ofReal ((P n).pmf r * ψ r) := by
      have hs := (mean_hasSum (P n)).mul_left (c / 2)
      rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (by positivity)
        (mul_nonneg (by positivity) ((P n).nonneg r))) hs.summable]
      refine ENNReal.tsum_le_tsum fun r => ENNReal.ofReal_le_ofReal ?_
      have := mul_le_mul_of_nonneg_left (hψlb r) ((P n).nonneg r)
      linarith
    have h3 := hlow.trans (le_add_self.trans k.le)
    have hm := mean_pos (P n)
    have h4 := hdef n
    have h5 : c / 4 / ((n : ℝ) + 1) * meanRunLen (P n) ≤ c / 4 * meanRunLen (P n) := by
      apply mul_le_mul_of_nonneg_right _ hm.le
      apply div_le_self (by positivity); linarith [Nat.cast_nonneg (α := ℝ) n]
    have h6 : c / 2 * meanRunLen (P n) ≤
        c * meanRunLen (P n) - κ - (info p (P n)).toReal + K := by
      rcases le_or_gt (c * meanRunLen (P n) - κ - (info p (P n)).toReal + K) 0 with h | h
      · rw [ENNReal.ofReal_of_nonpos h] at h3
        have := ENNReal.ofReal_eq_zero.1 (le_antisymm h3 bot_le)
        nlinarith
      · exact (ENNReal.ofReal_le_ofReal_iff h.le).1 h3
    rw [hB, le_div_iff₀ hc]
    linarith
  -- compactness
  have hP1 : ∀ n r, (P n).pmf r ∈ Set.Icc (0 : ℝ) 1 := fun n r =>
    ⟨(P n).nonneg r, le_hasSum (P_hasSum (P n)) r fun j _ => (P n).nonneg j⟩
  have hcomp : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨x, -, σ, hσ, hx⟩ := hcomp.tendsto_subseq (x := fun n => (P n).pmf)
    (fun n => fun r _ => hP1 n r)
  have hx' : ∀ r, Tendsto (fun n => (P (σ n)).pmf r) atTop (𝓝 (x r)) := fun r =>
    (tendsto_pi_nhds.1 hx) r
  have hx0 : ∀ r, 0 ≤ x r := fun r => ge_of_tendsto' (hx' r) fun n => (P (σ n)).nonneg r
  have hsum_le : ∀ F : Finset ℕ, ∑ r ∈ F, x r ≤ 1 := fun F =>
    le_of_tendsto' (tendsto_finsetSum F fun r _ => hx' r) fun n =>
      sum_le_hasSum F (fun j _ => (P (σ n)).nonneg j) (P_hasSum _)
  have hxs : Summable x := summable_of_sum_le hx0 hsum_le
  have hmean_le : ∀ F : Finset ℕ, ∑ r ∈ F, ((r + 1 : ℕ) : ℝ) * x r ≤ B := fun F =>
    le_of_tendsto' (tendsto_finsetSum F fun r _ => (hx' r).const_mul _) fun n =>
      (sum_le_hasSum F (fun j _ => mul_nonneg (by positivity) ((P (σ n)).nonneg j))
        (mean_hasSum _)).trans (hmean _)
  have hxm : Summable fun r : ℕ => ((r + 1 : ℕ) : ℝ) * x r :=
    summable_of_sum_le (fun r => mul_nonneg (by positivity) (hx0 r)) hmean_le
  have hB0 : 0 < B := lt_of_lt_of_le (mean_pos (P 0)) (hmean 0)
  have htight : ∀ n N : ℕ, 1 - B / ((N : ℝ) + 1) ≤ ∑ r ∈ range N, (P n).pmf r := by
    intro n N
    have hs := ((mean_hasSum (P n)).div_const ((N : ℝ) + 1))
    have hge : HasSum (fun r => (P n).pmf r - if r ∈ range N then (P n).pmf r else 0)
        (1 - ∑ r ∈ range N, (P n).pmf r) := by
      refine (P_hasSum (P n)).sub ?_
      have : HasSum (fun r => if r ∈ range N then (P n).pmf r else 0)
          (∑ r ∈ range N, if r ∈ range N then (P n).pmf r else 0) :=
        hasSum_sum_of_ne_finset_zero (fun r hr => by simp [hr])
      rwa [sum_congr rfl fun r hr => if_pos hr] at this
    have := hasSum_le (fun r => ?_) hge hs
    · have h3 : meanRunLen (P n) / ((N : ℝ) + 1) ≤ B / ((N : ℝ) + 1) := by
        gcongr; exact hmean n
      linarith
    · have hn := (P n).nonneg r
      by_cases hr : r ∈ range N
      · simp only [hr, if_true, sub_self]; positivity
      · simp only [hr, if_false, sub_zero]
        rw [le_div_iff₀ (by positivity)]
        have : (N : ℝ) ≤ r := by exact_mod_cast (by simpa using hr : N ≤ r)
        push_cast; nlinarith
  have hx1 : ∑' r, x r = 1 := by
    apply le_antisymm (hxs.tsum_le_of_sum_le hsum_le)
    have h2 : ∀ N : ℕ, 1 - B / ((N : ℝ) + 1) ≤ ∑' r, x r := fun N =>
      (ge_of_tendsto' (tendsto_finsetSum (range N) fun r _ => hx' r) fun n =>
        htight (σ n) N).trans (hxs.sum_le_tsum _ fun j _ => hx0 j)
    have h3 : Tendsto (fun N : ℕ => 1 - B / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [sub_zero] at h3
    exact le_of_tendsto' h3 h2
  let Px : PosIntDist := ⟨x, hx0, hxs, hx1, hxm⟩
  refine ⟨Px, le_antisymm (rate_le_cap h0 h1 κ Px) ?_⟩
  -- lower semicontinuity
  have hout : ∀ s, Tendsto (fun n => out p (P (σ n)) s) atTop (𝓝 (out p Px s)) := fun s =>
    tendsto_finsetSum _ fun r _ => (hx' r).mul_const _
  have hlim : D (out p Px) Q + ∑' r, ENNReal.ofReal (Px.pmf r * ψ r) ≤ ENNReal.ofReal K := by
    unfold D
    rw [← ENNReal.tsum_add]
    refine tsum_fatou (f := fun n s => kt (out p (P (σ n)) s) (Q s) +
      ENNReal.ofReal ((P (σ n)).pmf s * ψ s))
      (a := fun n => ENNReal.ofReal (c / 4 / ((σ n : ℝ) + 1) * B + K)) (fun s => ?_)
      (Eventually.of_forall fun n => ?_) ?_
    · refine Tendsto.add ?_ ?_
      · simp only [kt_of_pos (hQ0 s)]
        exact (ENNReal.continuous_ofReal.tendsto _).comp
          (klt_tendsto (hQ0 s) (hout s) tendsto_const_nhds)
      · exact (ENNReal.continuous_ofReal.tendsto _).comp ((hx' s).mul_const _)
    · rw [ENNReal.tsum_add]
      have := key (P (σ n))
      unfold D at this
      rw [this]
      apply ENNReal.ofReal_le_ofReal
      have h4 := hdef (σ n)
      have h5 : c / 4 / ((σ n : ℝ) + 1) * meanRunLen (P (σ n)) ≤ c / 4 / ((σ n : ℝ) + 1) * B :=
        mul_le_mul_of_nonneg_left (hmean _) (by positivity)
      linarith
    · have h3 : Tendsto (fun n => c / 4 / ((σ n : ℝ) + 1) * B + K) atTop (𝓝 (0 * B + K)) := by
        refine Tendsto.add (Tendsto.mul_const _ ?_) tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hσ.tendsto_atTop).atTop_add tendsto_const_nhds)
      rw [zero_mul, zero_add] at h3
      exact (ENNReal.continuous_ofReal.tendsto _).comp h3
  rw [key Px, ENNReal.ofReal_le_ofReal_iff hK0] at hlim
  rw [rate, le_div_iff₀ (mean_pos Px)]
  linarith

/-! ### Positivity of capacity -/

lemma cap_ge_kappa (h0 : 0 < p) (h1 : p < 1) (κ : ℝ) : κ ≤ cap κ p := by
  have := kap_le h0 h1 κ 0
  simp at this; linarith

/-- `c(p) ≥ (log 2 / 3)(1 - p)` in the binary case. -/
theorem cap_lower (h0 : 0 < p) (h1 : p < 1) : Real.log 2 / 3 * (1 - p) ≤ cap 0 p := by
  set P := mixd (pm 0) (pm 1) (1 / 2) (by norm_num) (by norm_num) with hP
  have hmean : meanRunLen P = 3 / 2 := by
    rw [hP, mean_mixd, mean_pm, mean_pm]; norm_num
  have ho0 : out p P 0 = (1 - p) / 2 := by
    rw [hP, out_mixd]
    simp [out, pm, W_eq]; ring
  have hQ := out_nonneg h0 h1 P
  have hQ1 := out_hasSum_one h0 h1 P
  have e1 : info p P = ENNReal.ofReal (1 / 2) * D (W p 0) (out p P) +
      ENNReal.ofReal (1 / 2) * D (W p 1) (out p P) := by
    have := avgD_mixd p (pm 0) (pm 1) (1 / 2) (by norm_num) (by norm_num) (out p P)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, avgD_pm, avgD_pm] at this
    exact this
  have hsplit : ∀ {U : ℕ → ℝ} {a : ℝ}, HasSum U a → ∀ α : ℝ,
      HasSum (fun s => U s * if s = 0 then α else 0) (U 0 * α) := fun {U a} _ α => by
    have := hasSum_single (f := fun s => U s * if s = 0 then α else 0) 0
      (fun s hs => by simp [hs])
    simpa using this
  have d0 : ENNReal.ofReal ((1 - p) * Real.log 2 - (1 - p) / 2) ≤ D (W p 0) (out p P) := by
    have hR : HasSum (fun s => Real.exp (if s = 0 then Real.log 2 else 0) * out p P s)
        (1 + (1 - p) / 2) := by
      have := hQ1.add (hsplit hQ1 1)
      rw [ho0, mul_one] at this
      refine this.congr_fun fun s => ?_
      by_cases hs : s = 0
      · simp [hs, Real.exp_log]; ring
      · simp [hs]
    have := le_D_of_ratio (W_nonneg h0 h1 0) hQ hQ1 hR (fun s => le_rfl)
      (hsplit (W_hasSum h0 h1 0) (Real.log 2))
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) this
    have : W p 0 0 = 1 - p := by rw [W_eq le_rfl]; simp
    rw [this]; linarith
  have d1 : ENNReal.ofReal ((1 - p) / 2) ≤ D (W p 1) (out p P) := by
    have : kt (W p 1 0) (out p P 0) = ENNReal.ofReal ((1 - p) / 2) := by
      rw [W_zero (by norm_num), kt_zero_left, ho0]
    rw [← this]; exact ENNReal.le_tsum (f := fun s => kt (W p 1 s) (out p P s)) 0
  have hl := Real.log_two_gt_d9
  have h3 : ENNReal.ofReal ((1 - p) * Real.log 2 / 2) ≤ info p P := by
    rw [e1]
    calc ENNReal.ofReal ((1 - p) * Real.log 2 / 2)
        = ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 - p) * Real.log 2 - (1 - p) / 2) +
          ENNReal.ofReal (1 / 2) * ENNReal.ofReal ((1 - p) / 2) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
          congr 1; ring
      _ ≤ _ := by gcongr
  have h4 := ENNReal.toReal_mono (info_ne_top h0 h1 P) h3
  rw [ENNReal.toReal_ofReal (by nlinarith)] at h4
  have h5 := info_le_cap h0 h1 0 P
  rw [hmean] at h5
  linarith

theorem cap_pos (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} (hκ : 0 ≤ κ) : 0 < cap κ p := by
  have hz : 0 < cap 0 p := lt_of_lt_of_le
    (mul_pos (by positivity) (by linarith)) (cap_lower h0 h1)
  rcases hκ.eq_or_lt with rfl | hκ
  · exact hz
  · exact lt_of_lt_of_le hκ (cap_ge_kappa h0 h1 κ)

/-! ### Mass bounds -/

/-- `P*(r) ≤ e^{κ - c r}` for a run of length `r`. -/
theorem opt_mass_le (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) (r : ℕ) :
    P.pmf r ≤ Real.exp (κ - cap κ p * ((r + 1 : ℕ) : ℝ)) := by
  rcases (P.nonneg r).eq_or_lt with hr | hr
  · rw [← hr]; positivity
  · have e := kkt_eq h0 h1 h hr.ne'
    have l := D_le_of_dom hr (W_nonneg h0 h1 r) (W_hasSum h0 h1 r) (out_nonneg h0 h1 P)
      (out_hasSum_one h0 h1 P) (fun s => le_out h0 h1 P r s)
    rw [e] at l
    have h3 : cap κ p * ((r + 1 : ℕ) : ℝ) - κ ≤ -Real.log (P.pmf r) := by
      have hP1 : P.pmf r ≤ 1 := le_hasSum (P_hasSum P) r fun j _ => P.nonneg j
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top l
      rwa [ENNReal.toReal_ofReal (kap_le h0 h1 κ r), ENNReal.toReal_ofReal
        (by have := Real.log_nonpos hr.le hP1; linarith)] at this
    rw [← Real.log_le_iff_le_exp hr]; linarith

/-- The optimizer gives positive mass to runs of length one, with an explicit bound. -/
theorem opt_one_ge (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P) :
    Real.exp (-(cap κ p - κ - p * Real.log p) / (1 - p)) ≤ P.pmf 0 := by
  have hq : 0 < 1 - p := by linarith
  have k := kkt_le h0 h1 h 0
  have ho : out p P 0 = P.pmf 0 * (1 - p) := by simp [out, W_eq]
  have hw : W p 0 0 = 1 - p := by rw [W_eq le_rfl]; simp
  have hfin : D (W p 0) (out p P) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top k
  have hpos : 0 < out p P 0 := D_ne_top_pos (out_nonneg h0 h1 P) hfin (by rw [hw]; exact hq.ne')
  have hP0 : 0 < P.pmf 0 := by rw [ho] at hpos; exact pos_of_mul_pos_left hpos hq.le
  have hP1 : P.pmf 0 ≤ 1 := le_hasSum (P_hasSum P) 0 fun j _ => P.nonneg j
  set x := P.pmf 0
  -- likelihood ratio: `1/x` on `{0}` and `p` on the rest
  have hQ1 := out_hasSum_one h0 h1 P
  have hsplit : ∀ {U : ℕ → ℝ} {a : ℝ}, HasSum U a → ∀ α β : ℝ,
      HasSum (fun s => U s * if s = 0 then α else β) (U 0 * α + (a - U 0) * β) :=
    fun {U a} hU α β => by
      have h1 := hasSum_single (f := fun s => U s * if s = 0 then α - β else 0) 0
        (fun s hs => by simp [hs])
      have h2 := (hU.mul_right β).add h1
      convert h2 using 1
      · funext s; by_cases hs : s = 0 <;> simp [hs]; ring
      · simp; ring
  have hR : HasSum (fun s => Real.exp (if s = 0 then -Real.log x else Real.log p) * out p P s)
      ((1 - p) + (1 - x * (1 - p)) * p) := by
    have := hsplit hQ1 x⁻¹ p
    rw [ho] at this
    convert this using 1
    · funext s
      by_cases hs : s = 0
      · simp [hs, Real.exp_neg, Real.exp_log hP0]; ring
      · simp [hs, Real.exp_log h0]; ring
    · field_simp
  have l := le_D_of_ratio (W_nonneg h0 h1 0) (out_nonneg h0 h1 P) hQ1 hR (fun s => le_rfl)
    (hsplit (W_hasSum h0 h1 0) (-Real.log x) (Real.log p))
  have l2 := l.trans k
  rw [hw] at l2
  have hk := kap_le h0 h1 κ 0
  rw [ENNReal.ofReal_le_ofReal_iff hk] at l2
  have h5 : (1 - p) * -Real.log x + p * Real.log p ≤ cap κ p - κ := by
    have : 0 ≤ x * (1 - p) * p := by positivity
    simp at l2
    nlinarith
  rw [← Real.le_log_iff_exp_le hP0, div_le_iff₀ hq]
  linarith

/-! ### Mean output length and infinite support -/

/-- `E[S | R]`: the output length has mean `(r + 1) / (1 - p)`. -/
lemma W_mean (h0 : 0 < p) (h1 : p < 1) (r : ℕ) :
    HasSum (fun s : ℕ => W p r s * ((s + 1 : ℕ) : ℝ)) (((r + 1 : ℕ) : ℝ) / (1 - p)) := by
  have hq : 0 < 1 - p := by linarith
  -- `(s+1) C(s, r) = (r+1) C(s+1, r+1)`
  have h := (W_hasSum h0 h1 (r + 1)).mul_left (((r + 1 : ℕ) : ℝ) / (1 - p))
  have h2 := (hasSum_nat_add_iff' 1).2 h
  simp only [range_one, sum_singleton, W_zero (Nat.succ_pos r), mul_zero, sub_zero, mul_one] at h2
  refine h2.congr_fun fun s => ?_
  by_cases hs : r ≤ s
  · rw [W_eq hs, W_eq (Nat.succ_le_succ hs), Nat.succ_sub_succ]
    have hch : ((s + 1 : ℕ) : ℝ) * (s.choose r : ℝ) =
        ((s + 1).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq s r
    rw [pow_succ (1 - p) (r + 1), div_mul_eq_mul_div, eq_div_iff hq.ne']
    linear_combination (p ^ (s - r) * (1 - p) ^ (r + 1) * (1 - p)) * hch
  · rw [W_zero (by omega), W_zero (by omega)]; simp

lemma summable_succ_pow_mul_geom (M : ℕ) {x : ℝ} (hx0 : 0 < x) (hx : x < 1) :
    Summable fun s : ℕ => ((s : ℝ) + 1) ^ M * x ^ s := by
  have hn : ‖x‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hx0]
  have h2 : Summable fun s : ℕ => ((s + 1 : ℕ) : ℝ) ^ M * x ^ (s + 1) :=
    (summable_nat_add_iff (f := fun s : ℕ => (s : ℝ) ^ M * x ^ s) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one M hn)
  refine (h2.mul_left x⁻¹).congr fun s => ?_
  rw [pow_succ]; push_cast; field_simp

/-- **Infinite support**: when `c(p) < 1` (in particular in the binary case) the optimizer
charges arbitrarily long runs. -/
theorem opt_infinite (h0 : 0 < p) (h1 : p < 1) {κ : ℝ} {P : PosIntDist} (h : IsOpt κ p P)
    (hc : cap κ p < 1) : (Function.support P.pmf).Infinite := by
  have hq : 0 < 1 - p := by linarith
  intro hfin
  obtain ⟨M, hM⟩ : ∃ M, ∀ r, M < r → P.pmf r = 0 := by
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M, fun r hr => by
      by_contra hne; exact absurd (hM hne) (by omega)⟩
  -- the exponential rate `β` with `c (1 - p) < β < - log p`
  have hlogp : 1 - p < -Real.log p := by
    have := Real.log_lt_sub_one_of_pos h0 h1.ne; linarith
  obtain ⟨β, hβ1, hβ2⟩ := exists_between hlogp
  have hβ0 : 0 < β := by linarith
  -- polynomial times `(p e^β)^s` is summable
  have hx : p * Real.exp β < 1 := by
    have : p * Real.exp β < p * Real.exp (-Real.log p) := by gcongr
    rwa [Real.exp_neg, Real.exp_log h0, mul_inv_cancel₀ h0.ne'] at this
  have hx0 : 0 < p * Real.exp β := by positivity
  have hbd : ∀ s : ℕ, Real.exp (β * s) * out p P s ≤
      ((M + 1 : ℕ) : ℝ) * (p ^ M)⁻¹ * (((s : ℝ) + 1) ^ M * (p * Real.exp β) ^ s) := by
    intro s
    have ho : out p P s ≤ ((M + 1 : ℕ) : ℝ) * (p ^ M)⁻¹ * (((s : ℝ) + 1) ^ M * p ^ s) := by
      unfold out
      calc ∑ r ∈ range (s + 1), P.pmf r * W p r s
          ≤ ∑ r ∈ range (s + 1), if r ∈ range (M + 1) then
              (p ^ M)⁻¹ * (((s : ℝ) + 1) ^ M * p ^ s) else 0 := by
            refine sum_le_sum fun r hr => ?_
            have hrs : r ≤ s := by simpa [Nat.lt_succ_iff] using hr
            by_cases hrM : r ∈ range (M + 1)
            · rw [if_pos hrM]
              have hrM' : r ≤ M := by simpa [Nat.lt_succ_iff] using hrM
              have hP1 : P.pmf r ≤ 1 := le_hasSum (P_hasSum P) r fun j _ => P.nonneg j
              have hW : W p r s ≤ (p ^ M)⁻¹ * (((s : ℝ) + 1) ^ M * p ^ s) := by
                rw [W_eq hrs]
                have c1 : (s.choose r : ℝ) ≤ ((s : ℝ) + 1) ^ M := by
                  have : (s.choose r : ℝ) ≤ (s : ℝ) ^ r := by exact_mod_cast Nat.choose_le_pow s r
                  refine this.trans ((pow_le_pow_left₀ (Nat.cast_nonneg s) (le_add_of_nonneg_right zero_le_one) r).trans ?_)
                  exact pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) s]) hrM'
                have c2 : (1 - p) ^ (r + 1) ≤ 1 := pow_le_one₀ hq.le (by linarith)
                have c3 : p ^ (s - r) ≤ (p ^ M)⁻¹ * p ^ s := by
                  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity), ← pow_add]
                  exact pow_le_pow_of_le_one h0.le h1.le (by omega)
                calc (s.choose r : ℝ) * (1 - p) ^ (r + 1) * p ^ (s - r)
                    ≤ ((s : ℝ) + 1) ^ M * 1 * ((p ^ M)⁻¹ * p ^ s) := by gcongr
                  _ = _ := by ring
              calc P.pmf r * W p r s ≤ 1 * W p r s := by
                    gcongr; exact W_nonneg h0 h1 r s
                _ ≤ _ := by rw [one_mul]; exact hW
            · rw [if_neg hrM, hM r (by simpa [Nat.lt_succ_iff] using hrM), zero_mul]
        _ ≤ ∑ r ∈ range (M + 1), (p ^ M)⁻¹ * (((s : ℝ) + 1) ^ M * p ^ s) := by
            rw [← sum_filter]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro r hr; exact (mem_filter.1 hr).2
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    calc Real.exp (β * s) * out p P s
        ≤ Real.exp (β * s) * (((M + 1 : ℕ) : ℝ) * (p ^ M)⁻¹ * (((s : ℝ) + 1) ^ M * p ^ s)) := by
          gcongr
      _ = _ := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_comm (s : ℝ) β]; ring
  have hsum : Summable fun s : ℕ =>
      ((M + 1 : ℕ) : ℝ) * (p ^ M)⁻¹ * (((s : ℝ) + 1) ^ M * (p * Real.exp β) ^ s) := by
    apply Summable.mul_left
    exact summable_succ_pow_mul_geom M hx0 hx
  obtain ⟨R, C, hC, hbd⟩ : ∃ (R : ℕ → ℝ) (C : ℝ), HasSum R C ∧
      ∀ s : ℕ, Real.exp (β * s) * out p P s ≤ R s := ⟨_, _, hsum.hasSum, hbd⟩
  clear hsum
  have hQ1 := out_hasSum_one h0 h1 P
  -- lower bound on every row
  have hlow : ∀ r : ℕ, β * (((r + 1 : ℕ) : ℝ) / (1 - p) - 1) + 1 - C ≤
      cap κ p * ((r + 1 : ℕ) : ℝ) - κ := by
    intro r
    have hm : HasSum (fun s : ℕ => W p r s * (β * s)) (β * (((r + 1 : ℕ) : ℝ) / (1 - p) - 1)) := by
      have := ((W_mean h0 h1 r).sub (W_hasSum h0 h1 r)).mul_left β
      refine this.congr_fun fun s => ?_
      push_cast; ring
    have l := (le_D_of_ratio (W_nonneg h0 h1 r) (out_nonneg h0 h1 P) hQ1 hC hbd hm).trans
      (kkt_le h0 h1 h r)
    have k0 := kap_le h0 h1 κ r
    rw [ENNReal.ofReal_le_ofReal_iff k0] at l
    exact l
  have hgap : 0 < β / (1 - p) - cap κ p := by
    have : 1 < β / (1 - p) := by rw [lt_div_iff₀ hq]; linarith
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((β - 1 + C - κ) / (β / (1 - p) - cap κ p))
  rw [div_lt_iff₀ hgap] at hn
  have := hlow n
  have e : β * (((n + 1 : ℕ) : ℝ) / (1 - p) - 1) = ((n + 1 : ℕ) : ℝ) * (β / (1 - p)) - β := by ring
  rw [e] at this
  push_cast at this
  nlinarith

end InfoTheory.PaperProofs.BinaryDuplicationCapacityRegularity
