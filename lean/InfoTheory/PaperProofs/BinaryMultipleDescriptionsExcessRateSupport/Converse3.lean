import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Slices

/-!
# The single-letter converse behind Theorem 3

For a law of `(X, W, Y₀, Y₁, Y₂)` with `X` uniform, the Zhang–Berger sum-rate constraint
`R₁ + R₂ ≥ 2I(X;W) + I(X;Y₀Y₁Y₂|W) + I(Y₁;Y₂|W)` and central distortion `D₀ ≤ 1/2`,
Lemma 9 applied in every slice `W = v`, Pinsker per slice, Cauchy–Schwarz and Jensen give
`Δ ≤ (1+η) q √(ln 2 (σ + h(D₀))) + (s/√2) D₀ + C (σ + h(D₀) + 2D₀) + D₀` with
`σ = R₁ + R₂ - 1`; if `X` is independent of `W` (time sharing, El Gamal–Cover) the first term
improves to `(1+η) q √(ln 2 (σ + h(D₀))/2)`.  Note `q √ln 2 = 1/√K`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

section
variable {Ω : Type} [Fintype Ω]

lemma ind_nn (a b : Bool) : 0 ≤ ind a b := by unfold ind; split_ifs <;> norm_num

lemma MIf_chain {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] (p : Ω → ℝ) (X : Ω → A) (Z : Ω → B) (W : Ω → V) :
    MIf p X W + CMIf p X Z W = MIf p X (fun ω => (Z ω, W ω)) := by
  unfold MIf CMIf; ring

lemma MIf_le_of_fun {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] (p : Ω → ℝ) (hp : IsLaw p) (X : Ω → A) (G : Ω → B)
    (φ : B → C) : MIf p X (fun ω => φ (G ω)) ≤ MIf p X G := by
  have h := CMIf_nonneg p hp X G (fun ω => φ (G ω))
  unfold CMIf at h; unfold MIf
  have r1 : Hf p (fun ω => (G ω, φ (G ω))) = Hf p G :=
    Hf_relabel p G _ (fun b => (b, φ b))
      (Function.LeftInverse.injective (g := fun t => t.1) fun _ => rfl) fun _ => rfl
  have r2 : Hf p (fun ω => (X ω, G ω, φ (G ω))) = Hf p (fun ω => (X ω, G ω)) :=
    Hf_relabel p (fun ω => (X ω, G ω)) _ (fun t => (t.1, t.2, φ t.2))
      (Function.LeftInverse.injective (g := fun t => (t.1, t.2.1)) fun _ => rfl) fun _ => rfl
  rw [r1, r2] at h
  linarith

lemma push_bool_eq_bern (x : Bool → ℝ) (hx : IsLaw x) : x = bern (x true) := by
  funext b; cases b
  · have := hx.2; simp only [Fintype.sum_bool] at this; simp [bern]; linarith
  · simp [bern]

lemma push_true_eq (q : Ω → ℝ) (X : Ω → Bool) : push X q true = ∑ ω, q ω * bv (X ω) := by
  unfold push; refine Finset.sum_congr rfl fun ω _ => ?_
  cases X ω <;> simp [bv]

/-- `I(X; Y₀) ≥ ln 2 (1 - h(P(X ≠ Y₀)))` for a uniform bit `X`. -/
lemma MIf_XY0_ge (p : Ω → ℝ) (hp : IsLaw p) (X Y0 : Ω → Bool) (hX : ∀ b, push X p b = 1 / 2) :
    Real.log 2 * (1 - InfoTheory.binaryEntropy (∑ ω, p ω * ind (X ω) (Y0 ω))) ≤ MIf p X Y0 := by
  set N : Ω → Bool := fun ω => xor (X ω) (Y0 ω) with hN
  set D := ∑ ω, p ω * ind (X ω) (Y0 ω) with hD
  have hND : push N p true = D := by
    rw [push_true_eq]; refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [hN]; cases X ω <;> cases Y0 ω <;> simp [bv, ind]
  have hNl := push_isLaw N p hp
  have hD0 : 0 ≤ D := hND ▸ hNl.1 true
  have hD1 : D ≤ 1 := by
    have := hNl.2; simp only [Fintype.sum_bool] at this; linarith [hNl.1 false]
  have hHN : Hf p N = Real.log 2 * InfoTheory.binaryEntropy D := by
    unfold Hf; rw [push_bool_eq_bern _ hNl, hND, Hn_bern hD0 hD1]
  have hHX : Hf p X = Real.log 2 := by
    unfold Hf
    have : push X p = fun _ => (1 / 2 : ℝ) := funext hX
    rw [this, Hn_unif2]
  have r : Hf p (fun ω => (X ω, Y0 ω)) = Hf p (fun ω => (N ω, Y0 ω)) :=
    Hf_relabel p (fun ω => (N ω, Y0 ω)) _ (fun t => (xor t.1 t.2, t.2))
      (Function.LeftInverse.injective (g := fun t => (xor t.1 t.2, t.2)) fun t => by
        rcases t with ⟨a, b⟩; cases a <;> cases b <;> rfl)
      fun ω => by simp only [hN]; cases X ω <;> cases Y0 ω <;> rfl
  have h0 := MIf_nonneg p hp N Y0
  unfold MIf at h0 ⊢
  rw [r, hHX]; rw [hHN] at h0
  linarith

lemma h_mono (a b : ℝ) (h0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    InfoTheory.binaryEntropy a ≤ InfoTheory.binaryEntropy b := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [InfoTheory.Known.binaryEntropy_eq_binEntropy h0 (by linarith),
    InfoTheory.Known.binaryEntropy_eq_binEntropy (by linarith) (by linarith)]
  apply div_le_div_of_nonneg_right _ hl.le
  exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hab

end

/-- Jensen for the square root with weights. -/
lemma sum_sqrt_le {V : Type} [Fintype V] (w z : V → ℝ) (hw : ∀ v, 0 ≤ w v) (hw1 : ∑ v, w v = 1)
    (hz : ∀ v, 0 ≤ z v) : ∑ v, w v * Real.sqrt (z v) ≤ Real.sqrt (∑ v, w v * z v) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun v => Real.sqrt (w v))
    (fun v => Real.sqrt (w v) * Real.sqrt (z v))
  have e1 : ∀ v, Real.sqrt (w v) * (Real.sqrt (w v) * Real.sqrt (z v)) = w v * Real.sqrt (z v) :=
    fun v => by rw [← mul_assoc, Real.mul_self_sqrt (hw v)]
  have e2 : ∀ v, Real.sqrt (w v) ^ 2 = w v := fun v => Real.sq_sqrt (hw v)
  have e3 : ∀ v, (Real.sqrt (w v) * Real.sqrt (z v)) ^ 2 = w v * z v := fun v => by
    rw [mul_pow, Real.sq_sqrt (hw v), Real.sq_sqrt (hz v)]
  simp only [e1, e2, e3, hw1, one_mul] at hcs
  exact Real.le_sqrt_of_sq_le hcs

lemma sC_div_sqrt2 : sC / Real.sqrt 2 = qC := by
  unfold sC qC kC
  have h := sqrt2_pos
  field_simp
  try (rw [Real.sq_sqrt (by norm_num)])
  try ring

lemma Dstar_zero : Dstar 0 = sC / 2 := by unfold Dstar Ad; ring

set_option maxHeartbeats 3200000 in
/-- **The slice converse.** -/
theorem slice_core (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Ω : Type) [Fintype Ω] (V : Type) [Fintype V] [DecidableEq V]
      (p : Ω → ℝ) (X Y0 Y1 Y2 : Ω → Bool) (W : Ω → V) (S D0 D1 D2 : ℝ),
      IsLaw p → (∀ b, push X p b = 1 / 2) →
      (2 * MIf p X W + CMIf p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) W + CMIf p Y1 Y2 W) / Real.log 2
        ≤ S →
      ∑ ω, p ω * ind (X ω) (Y0 ω) ≤ D0 → D0 ≤ 1 / 2 →
      ∑ ω, p ω * ind (X ω) (Y1 ω) ≤ D1 → ∑ ω, p ω * ind (X ω) (Y2 ω) ≤ D2 →
      (Dstar 0 - (D1 + D2) / 2 ≤
          (1 + η) * qC * Real.sqrt (Real.log 2 * (S - 1 + InfoTheory.binaryEntropy D0))
          + sC / Real.sqrt 2 * D0 + C * (S - 1 + InfoTheory.binaryEntropy D0 + 2 * D0) + D0) ∧
      ((∀ v, 0 < push W p v → push X (pc p W v) true = 1 / 2) →
        Dstar 0 - (D1 + D2) / 2 ≤
          (1 + η) * qC * Real.sqrt (Real.log 2 * (S - 1 + InfoTheory.binaryEntropy D0) / 2)
          + sC / Real.sqrt 2 * D0 + C * (S - 1 + InfoTheory.binaryEntropy D0 + 2 * D0) + D0) := by
  obtain ⟨C, hC0, hLT⟩ := local_transport η hη0 hη1
  refine ⟨C, hC0, ?_⟩
  intro Ω _ V _ _ p X Y0 Y1 Y2 W S D0 D1 D2 hp hX hS hD0 hD0h hD1 hD2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hs0 := sC_pos
  have hq0 := qC_pos
  set D0' := ∑ ω, p ω * ind (X ω) (Y0 ω) with hD0'
  have hD0'0 : 0 ≤ D0' := Finset.sum_nonneg fun ω _ => mul_nonneg (hp.1 ω) (ind_nn _ _)
  set Pw := push W p with hPw
  have hPw0 : ∀ v, 0 ≤ Pw v := push_nonneg W p hp.1
  have hPw1 : ∑ v, Pw v = 1 := sum_push_W p W hp
  set hD := InfoTheory.binaryEntropy D0 with hhD
  -- slice quantities
  set M : V → ℝ := fun v => MIf (pc p W v) Y1 Y2 with hM
  set τ : V → ℝ := fun v => push X (pc p W v) true - 1 / 2 with hτ
  set tv : V → ℝ := fun v => ∑ ω, pc p W v ω * bv (Y0 ω) - 1 / 2 with htv
  set d0 : V → ℝ := fun v => ∑ ω, pc p W v ω * ind (X ω) (Y0 ω) with hd0
  set δv : V → ℝ := fun v => (sC - ∑ ω, pc p W v ω * (ind (Y0 ω) (Y1 ω) + ind (Y0 ω) (Y2 ω))) / 2
    with hδv
  have hM0 : ∀ v, 0 < Pw v → 0 ≤ M v := fun v hv => MIf_nonneg _ (pc_isLaw p W hp v hv) _ _
  -- Step A: rates
  have hA : MIf p X W + ∑ v, Pw v * M v ≤ Real.log 2 * (S - 1 + hD) := by
    have h1 : 2 * MIf p X W + CMIf p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) W + CMIf p Y1 Y2 W
        ≤ S * Real.log 2 := (div_le_iff₀ hl).mp hS
    have h2 := MIf_chain p X (fun ω => (Y0 ω, Y1 ω, Y2 ω)) W
    have h3 := MIf_le_of_fun p hp X (fun ω => ((Y0 ω, Y1 ω, Y2 ω), W ω))
      (fun z : (Bool × Bool × Bool) × V => z.1.1)
    have h4 := MIf_XY0_ge p hp X Y0 hX
    have h5 := h_mono D0' D0 hD0'0 hD0 hD0h
    have h6 := CMIf_decomp p W hp Y1 Y2
    have h7 : MIf p X (fun ω => Y0 ω) = MIf p X Y0 := rfl
    simp only at h3
    rw [h7] at h3
    rw [← hD0'] at h4
    have : Real.log 2 * (1 - InfoTheory.binaryEntropy D0) ≤
        Real.log 2 * (1 - InfoTheory.binaryEntropy D0') :=
      mul_le_mul_of_nonneg_left (by linarith) hl.le
    rw [h6] at h1
    nlinarith
  -- Step B: Pinsker per slice
  have hB : ∑ v, Pw v * (2 * τ v ^ 2) ≤ MIf p X W := by
    rw [MIf_decomp p W hp X]
    have hHX : Hf p X = Real.log 2 := by
      unfold Hf
      have : push X p = fun _ => (1 / 2 : ℝ) := funext hX
      rw [this, Hn_unif2]
    rw [hHX]
    have : Real.log 2 = ∑ v, Pw v * Real.log 2 := by rw [← Finset.sum_mul, hPw1, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← mul_sub]
    rcases (hPw0 v).lt_or_eq with hv | hv
    · refine mul_le_mul_of_nonneg_left ?_ (hPw0 v)
      have hxl := push_isLaw X _ (pc_isLaw p W hp v hv)
      have hx0 := hxl.1 true
      have hx1 : push X (pc p W v) true ≤ 1 := by
        have := hxl.2; simp only [Fintype.sum_bool] at this; linarith [hxl.1 false]
      unfold Hf; rw [push_bool_eq_bern _ hxl, Hn_bern hx0 hx1]
      have hh := one_sub_h_ge (τ v) (by simp only [hτ]; linarith) (by simp only [hτ]; linarith)
      have e : 1 / 2 + τ v = push X (pc p W v) true := by simp only [hτ]; ring
      rw [e] at hh
      rw [div_mul_eq_mul_div, div_le_iff₀ hl] at hh
      nlinarith
    · rw [← hv]; simp
  -- Step C: Lemma 9 in each slice
  have hC : ∀ v, 0 < Pw v → δv v ≤ (1 + η) * (qC * Real.sqrt (M v / 2)) + sC * |tv v| / Real.sqrt 2
      + C * (M v / Real.log 2 + tv v ^ 2) := by
    intro v hv
    have hpl := pc_isLaw p W hp v hv
    have h := hLT (law3 (pc p W v) Y0 Y1 Y2) (law3_nonneg _ hpl.1 Y0 Y1 Y2) (law3_sum _ hpl Y0 Y1 Y2)
    rw [triE_law3, triE_law3, r12_law3, MI_push_pair] at h
    have hK : MIf (pc p W v) Y1 Y2 / Real.log 2 / (2 * KC) = qC ^ 2 * (M v / 2) := by
      simp only [hM]; unfold KC; field_simp
    rw [hK, Real.sqrt_mul (by positivity), Real.sqrt_sq hq0.le] at h
    exact h
  -- Step D: `|t_v| ≤ |τ_v| + d0_v`
  have hD' : ∀ v, |tv v| ≤ |τ v| + d0 v := by
    intro v
    have e : tv v = τ v + ∑ ω, pc p W v ω * (bv (Y0 ω) - bv (X ω)) := by
      simp only [htv, hτ, push_true_eq, mul_sub, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ => ?_)
    rw [abs_mul, abs_of_nonneg (pc_nonneg p W hp.1 v ω)]
    refine mul_le_mul_of_nonneg_left ?_ (pc_nonneg p W hp.1 v ω)
    cases X ω <;> cases Y0 ω <;> simp [bv, ind]
  have hd00 : ∀ v, 0 ≤ d0 v := fun v =>
    Finset.sum_nonneg fun ω _ => mul_nonneg (pc_nonneg p W hp.1 v ω) (ind_nn _ _)
  have hd01 : ∀ v, 0 < Pw v → d0 v ≤ 1 := by
    intro v hv
    have : d0 v ≤ ∑ ω, pc p W v ω := Finset.sum_le_sum fun ω _ => by
      have := pc_nonneg p W hp.1 v ω
      unfold ind; split_ifs <;> nlinarith
    rw [sum_pc p W v hv] at this; exact this
  -- Step E: averaging
  have hE : Dstar 0 - (D1 + D2) / 2 ≤ ∑ v, Pw v * δv v + D0' := by
    have hpt : ∀ ω, ind (Y0 ω) (Y1 ω) + ind (Y0 ω) (Y2 ω) - 2 * ind (X ω) (Y0 ω)
        ≤ ind (X ω) (Y1 ω) + ind (X ω) (Y2 ω) := fun ω => by
      cases X ω <;> cases Y0 ω <;> cases Y1 ω <;> cases Y2 ω <;> simp [ind] <;> norm_num
    have hsum : ∑ ω, p ω * (ind (Y0 ω) (Y1 ω) + ind (Y0 ω) (Y2 ω)) - 2 * D0'
        ≤ D1 + D2 := by
      have := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt ω) (hp.1 ω)
      simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
      rw [hD0']
      simp only [mul_add, Finset.sum_add_distrib]
      have e : ∑ ω, p ω * (2 * ind (X ω) (Y0 ω)) = 2 * ∑ ω, p ω * ind (X ω) (Y0 ω) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ω _ => by ring
      rw [e] at this
      linarith
    have hav := avg_slices p W hp.1 (fun ω => ind (Y0 ω) (Y1 ω) + ind (Y0 ω) (Y2 ω))
    rw [← hPw] at hav
    have hδsum : ∑ v, Pw v * δv v = sC / 2 - (∑ ω, p ω * (ind (Y0 ω) (Y1 ω) + ind (Y0 ω) (Y2 ω))) / 2 := by
      rw [hav]
      have e : ∀ v, Pw v * δv v = sC / 2 * Pw v
          - (Pw v * ∑ ω, pc p W v ω * (ind (Y0 ω) (Y1 ω) + ind (Y0 ω) (Y2 ω))) / 2 := fun v => by
        simp only [hδv]; ring
      rw [Finset.sum_congr rfl fun v _ => e v, Finset.sum_sub_distrib, ← Finset.mul_sum, hPw1,
        ← Finset.sum_div]
      ring
    rw [Dstar_zero, hδsum]; linarith
  -- Step F: summing
  have hF : ∀ v, Pw v * δv v ≤ Pw v * ((1 + η) * (qC * Real.sqrt (M v / 2)) + qC * |τ v|)
      + Pw v * (qC * d0 v) + C * (Pw v * (M v / Real.log 2 + 2 * τ v ^ 2) + 2 * (Pw v * d0 v)) := by
    intro v
    rcases (hPw0 v).lt_or_eq with hv | hv
    · have h1 := hC v hv
      have h2 := hD' v
      have e : sC * |tv v| / Real.sqrt 2 = qC * |tv v| := by rw [← sC_div_sqrt2]; ring
      rw [e] at h1
      have h3 : tv v ^ 2 ≤ 2 * τ v ^ 2 + 2 * d0 v := by
        have : tv v ^ 2 ≤ (|τ v| + d0 v) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        have hd := hd01 v hv; have hd0 := hd00 v
        nlinarith [sq_abs (τ v), sq_nonneg (|τ v| - d0 v)]
      have h4 : δv v ≤ (1 + η) * (qC * Real.sqrt (M v / 2)) + qC * |τ v| + qC * d0 v
          + C * (M v / Real.log 2 + 2 * τ v ^ 2 + 2 * d0 v) := by
        have : qC * |tv v| ≤ qC * |τ v| + qC * d0 v := by nlinarith
        have : C * (M v / Real.log 2 + tv v ^ 2) ≤ C * (M v / Real.log 2 + 2 * τ v ^ 2 + 2 * d0 v) :=
          mul_le_mul_of_nonneg_left (by linarith) hC0
        linarith
      have := mul_le_mul_of_nonneg_left h4 (hPw0 v)
      nlinarith
    · rw [← hv]; simp
  have hFs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hF v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hFs
  have hd0s : ∑ v, Pw v * (qC * d0 v) = qC * D0' := by
    have h := avg_slices p W hp.1 (fun ω => ind (X ω) (Y0 ω))
    rw [← hPw] at h
    rw [hD0', h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by simp only [hd0]; ring
  have hd0s' : ∑ v, Pw v * d0 v = D0' := by
    have h := avg_slices p W hp.1 (fun ω => ind (X ω) (Y0 ω))
    rw [← hPw] at h
    rw [hD0', h]
  have hCs : ∑ v, (Pw v * (M v / Real.log 2 + 2 * τ v ^ 2) + 2 * (Pw v * d0 v))
      ≤ S - 1 + hD + 2 * D0 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hd0s']
    have : ∑ v, Pw v * (M v / Real.log 2 + 2 * τ v ^ 2)
        ≤ (∑ v, Pw v * M v + ∑ v, Pw v * (2 * τ v ^ 2)) / Real.log 2 := by
      rw [le_div_iff₀ hl, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      have : 0 ≤ Pw v * (2 * τ v ^ 2) := mul_nonneg (hPw0 v) (by positivity)
      have e : Pw v * (M v / Real.log 2 + 2 * τ v ^ 2) * Real.log 2
          = Pw v * M v + Pw v * (2 * τ v ^ 2) * Real.log 2 := by field_simp
      rw [e]; nlinarith
    have h2 : (∑ v, Pw v * M v + ∑ v, Pw v * (2 * τ v ^ 2)) / Real.log 2 ≤ S - 1 + hD := by
      rw [div_le_iff₀ hl]; linarith
    linarith
  have hCt := mul_le_mul_of_nonneg_left hCs hC0
  have hMs0 : 0 ≤ ∑ v, Pw v * M v := Finset.sum_nonneg fun v _ => by
    rcases (hPw0 v).lt_or_eq with hv | hv
    · exact mul_nonneg (hPw0 v) (hM0 v hv)
    · rw [← hv]; simp
  have hrest : qC * D0' + C * (S - 1 + hD + 2 * D0) + D0'
      ≤ sC / Real.sqrt 2 * D0 + C * (S - 1 + hD + 2 * D0) + D0 := by
    rw [sC_div_sqrt2]; nlinarith
  refine ⟨?_, ?_⟩
  · -- ZB: Cauchy–Schwarz and Jensen
    have hpt : ∀ v, Pw v * ((1 + η) * (qC * Real.sqrt (M v / 2)) + qC * |τ v|)
        ≤ (1 + η) * qC * (Pw v * Real.sqrt (max (M v + 2 * τ v ^ 2) 0)) := by
      intro v
      rcases (hPw0 v).lt_or_eq with hv | hv
      · have hm := hM0 v hv
        have hmax : max (M v + 2 * τ v ^ 2) 0 = M v + 2 * τ v ^ 2 := max_eq_left (add_nonneg hm (by positivity))
        rw [hmax]
        have h1 : Real.sqrt (M v / 2) + |τ v| ≤ Real.sqrt (M v + 2 * τ v ^ 2) := by
          apply Real.le_sqrt_of_sq_le
          have := Real.sq_sqrt (div_nonneg hm (by norm_num) : (0 : ℝ) ≤ M v / 2)
          nlinarith [sq_abs (τ v), sq_nonneg (Real.sqrt (M v / 2) - |τ v|)]
        have h2 : (1 + η) * (qC * Real.sqrt (M v / 2)) + qC * |τ v|
            ≤ (1 + η) * qC * (Real.sqrt (M v / 2) + |τ v|) := by
          have : 0 ≤ η * qC * |τ v| := by positivity
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 + η) * qC)
        have := mul_le_mul_of_nonneg_left (h2.trans h3) (hPw0 v)
        nlinarith
      · rw [← hv]; simp
    have hJ := sum_sqrt_le Pw (fun v => max (M v + 2 * τ v ^ 2) 0) hPw0 hPw1 (fun v => le_max_right _ _)
    have hJ2 : ∑ v, Pw v * max (M v + 2 * τ v ^ 2) 0 ≤ Real.log 2 * (S - 1 + hD) := by
      have : ∀ v, Pw v * max (M v + 2 * τ v ^ 2) 0 = Pw v * M v + Pw v * (2 * τ v ^ 2) := by
        intro v
        rcases (hPw0 v).lt_or_eq with hv | hv
        · rw [max_eq_left (add_nonneg (hM0 v hv) (by positivity))]; ring
        · rw [← hv]; simp
      simp only [this, Finset.sum_add_distrib]; linarith
    have hmain : ∑ v, Pw v * ((1 + η) * (qC * Real.sqrt (M v / 2)) + qC * |τ v|)
        ≤ (1 + η) * qC * Real.sqrt (Real.log 2 * (S - 1 + hD)) := by
      refine (Finset.sum_le_sum fun v _ => hpt v).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hJ.trans (Real.sqrt_le_sqrt hJ2)) (by positivity)
    linarith
  · -- EGC: `τ_v = 0` in every slice
    intro hind
    have hτ0 : ∀ v, 0 < Pw v → τ v = 0 := fun v hv => by simp only [hτ]; rw [hind v hv]; ring
    have hpt : ∀ v, Pw v * ((1 + η) * (qC * Real.sqrt (M v / 2)) + qC * |τ v|)
        ≤ (1 + η) * qC * (Pw v * Real.sqrt (max (M v / 2) 0)) := by
      intro v
      rcases (hPw0 v).lt_or_eq with hv | hv
      · rw [hτ0 v hv, abs_zero, mul_zero, add_zero,
          max_eq_left (div_nonneg (hM0 v hv) (by norm_num))]
        ring_nf; exact le_refl _
      · rw [← hv]; simp
    have hJ := sum_sqrt_le Pw (fun v => max (M v / 2) 0) hPw0 hPw1 (fun v => le_max_right _ _)
    have hJ2 : ∑ v, Pw v * max (M v / 2) 0 ≤ Real.log 2 * (S - 1 + hD) / 2 := by
      have : ∀ v, Pw v * max (M v / 2) 0 = Pw v * M v / 2 := by
        intro v
        rcases (hPw0 v).lt_or_eq with hv | hv
        · rw [max_eq_left (div_nonneg (hM0 v hv) (by norm_num))]; ring
        · rw [← hv]; simp
      simp only [this, ← Finset.sum_div]
      have : 0 ≤ ∑ v, Pw v * (2 * τ v ^ 2) := Finset.sum_nonneg fun v _ => by
        exact mul_nonneg (hPw0 v) (by positivity)
      have h0 : 0 ≤ MIf p X W := by linarith
      linarith
    have hmain : ∑ v, Pw v * ((1 + η) * (qC * Real.sqrt (M v / 2)) + qC * |τ v|)
        ≤ (1 + η) * qC * Real.sqrt (Real.log 2 * (S - 1 + hD) / 2) := by
      refine (Finset.sum_le_sum fun v _ => hpt v).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hJ.trans (Real.sqrt_le_sqrt hJ2)) (by positivity)
    linarith

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
