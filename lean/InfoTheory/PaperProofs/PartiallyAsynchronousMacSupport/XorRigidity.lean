import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.XorFormulas

open scoped BigOperators
open InfoTheory
open InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### Theorem 4(2), Direction `α > 1/4`: Discrete `L¹` Rigidity -/

/-- `z_xor(a, b) = binaryEntropy (a + b - 2 a b)`. -/
noncomputable def xorZ (a b : ℝ) : ℝ := binaryEntropy (a + b - 2 * a * b)

/-- Nonnegative defect `ψ(a, b) = 1 - 2 z(a, b) + h_2(a) + h_2(b)` on `[0, 1]²`. -/
noncomputable def xorPsi (a b : ℝ) : ℝ := 1 - 2 * xorZ a b + binaryEntropy a + binaryEntropy b

/-- Corner-distance proxy `φ(a, b) = |h_2(a) + h_2(b) - 1| + min(h_2(a), 1 - h_2(a)) + min(h_2(b), 1 - h_2(b))`. -/
noncomputable def xorPhi (a b : ℝ) : ℝ :=
  |binaryEntropy a + binaryEntropy b - 1| +
    min (binaryEntropy a) (1 - binaryEntropy a) +
    min (binaryEntropy b) (1 - binaryEntropy b)

lemma binaryEntropy_eq_one_iff {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    binaryEntropy r = 1 ↔ r = 1 / 2 := by
  constructor
  · intro h
    let P := ProbDist.bernoulli r hr0 hr1
    let U := ProbDist.uniform (α := Bool)
    have hkl : klDivergence P U = 1 - binaryEntropy r := by
      unfold klDivergence P U ProbDist.bernoulli ProbDist.uniform binaryEntropy
      rw [Fintype.sum_bool]
      have hlog : ∀ x : ℝ, 0 ≤ x → (if x ≤ 0 then (0 : ℝ) else x * log2 (x / (1 / 2))) =
          x - negPLogP x := fun x hx => by
        unfold negPLogP
        by_cases hx0 : x ≤ 0
        · have hx_eq : x = 0 := le_antisymm hx0 hx
          simp [hx0, hx_eq]
        · have hxpos : 0 < x := lt_of_not_ge hx0
          rw [if_neg hx0, if_neg hx0]
          have hdiv : log2 (x / (1 / 2)) = log2 x + 1 := by
            unfold log2
            have hmul : x / (1 / 2) = x * 2 := by ring
            rw [hmul, Real.log_mul hxpos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
            have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            field_simp [h2]
          rw [hdiv]; ring
      dsimp only
      have h1 := hlog (1 - r) (by linarith)
      have h2 := hlog r hr0
      simp only [Fintype.card_bool, Nat.cast_ofNat, ite_true, Bool.false_eq_true, ite_false]
      linarith
    have hkl0 : klDivergence P U = 0 := by linarith
    have heq := (klDivergence_eq_zero_iff P U (fun b => by simp [U, ProbDist.uniform])).mp hkl0
    have := congrArg (fun D : ProbDist Bool => D.pmf true) heq
    simpa [P, U, ProbDist.bernoulli, ProbDist.uniform] using this
  · rintro rfl
    unfold binaryEntropy negPLogP log2
    norm_num
    rw [Real.log_div one_ne_zero (by norm_num), Real.log_one]
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp [h2]; ring

lemma xorZ_le_add {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    xorZ a b ≤ binaryEntropy a + binaryEntropy b := by
  let p := ProbDist.bernoulli a ha0 ha1
  let q := ProbDist.bernoulli b hb0 hb1
  have hnn : 0 ≤ macCondDep xorMac p q := condMutualInfo_nonneg _
  rw [(xorMac_formulas p q).2.2.2, shannonEntropy_bool_eq_binaryEntropy, shannonEntropy_bool_eq_binaryEntropy] at hnn
  have hp : p.pmf true = a := rfl
  have hq : q.pmf true = b := rfl
  rw [hp, hq] at hnn
  unfold xorZ; linarith

lemma xorZ_le_one {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    xorZ a b ≤ 1 := by
  have h0 : 0 ≤ a + b - 2 * a * b := by nlinarith
  have h1 : a + b - 2 * a * b ≤ 1 := by nlinarith
  exact InfoTheory.Known.binaryEntropy_le_one h0 h1

lemma xorPsi_nonneg {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ xorPsi a b := by
  unfold xorPsi
  linarith [xorZ_le_add ha0 ha1 hb0 hb1, xorZ_le_one ha0 ha1 hb0 hb1]

lemma xorPsi_eq_zero_iff {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    xorPsi a b = 0 ↔
      (binaryEntropy a = 1 ∧ binaryEntropy b = 0) ∨ (binaryEntropy a = 0 ∧ binaryEntropy b = 1) := by
  have hz1 := xorZ_le_one ha0 ha1 hb0 hb1
  have hz2 := xorZ_le_add ha0 ha1 hb0 hb1
  have ha_le := InfoTheory.Known.binaryEntropy_le_one ha0 ha1
  have hb_le := InfoTheory.Known.binaryEntropy_le_one hb0 hb1
  have ha_nn := InfoTheory.Known.binaryEntropy_nonneg ha0 ha1
  have hb_nn := InfoTheory.Known.binaryEntropy_nonneg hb0 hb1
  constructor
  · intro hpsi
    have hz_eq1 : xorZ a b = 1 := by unfold xorPsi at hpsi; linarith
    have hab_eq1 : binaryEntropy a + binaryEntropy b = 1 := by unfold xorPsi at hpsi; linarith
    have hprod : a + b - 2 * a * b = 1 / 2 :=
      (binaryEntropy_eq_one_iff (by nlinarith) (by nlinarith)).mp hz_eq1
    have hfac : (2 * a - 1) * (2 * b - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with ha' | hb'
    · have ha_half : a = 1 / 2 := by linarith
      have hba : binaryEntropy a = 1 := (binaryEntropy_eq_one_iff ha0 ha1).mpr ha_half
      exact Or.inl ⟨hba, by linarith⟩
    · have hb_half : b = 1 / 2 := by linarith
      have hbb : binaryEntropy b = 1 := (binaryEntropy_eq_one_iff hb0 hb1).mpr hb_half
      exact Or.inr ⟨by linarith, hbb⟩
  · rintro (⟨h1, h0⟩ | ⟨h0, h1⟩)
    · have ha_half : a = 1 / 2 := (binaryEntropy_eq_one_iff ha0 ha1).mp h1
      have hz_eq1 : xorZ a b = 1 := by
        unfold xorZ; rw [ha_half]; ring_nf; exact (binaryEntropy_eq_one_iff (by norm_num) (by norm_num)).mpr rfl
      unfold xorPsi; linarith
    · have hb_half : b = 1 / 2 := (binaryEntropy_eq_one_iff hb0 hb1).mp h1
      have hz_eq1 : xorZ a b = 1 := by
        unfold xorZ; rw [hb_half]; ring_nf; exact (binaryEntropy_eq_one_iff (by norm_num) (by norm_num)).mpr rfl
      unfold xorPsi; linarith

/- `continuous_binaryEntropy` is provided by `SeparateConcavity.lean`. -/

/-- Compactness lemma on `[0, 1]²`: for every `ε > 0`, there exists `C > 0` such that
    `xorPhi a b ≤ ε + C * xorPsi a b` for all `(a, b) ∈ [0, 1]²`. -/
lemma xorPhi_le_eps_add_mul_xorPsi {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
      xorPhi a b ≤ ε + C * xorPsi a b := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let Kε : Set (ℝ × ℝ) := K ∩ { x | ε ≤ xorPhi x.1 x.2 }
  have hcont_phi : Continuous (fun x : ℝ × ℝ => xorPhi x.1 x.2) := by
    unfold xorPhi
    have hca : Continuous (fun x : ℝ × ℝ => binaryEntropy x.1) := continuous_binaryEntropy.comp continuous_fst
    have hcb : Continuous (fun x : ℝ × ℝ => binaryEntropy x.2) := continuous_binaryEntropy.comp continuous_snd
    exact (((hca.add hcb).sub continuous_const).abs.add (hca.min (continuous_const.sub hca))).add
      (hcb.min (continuous_const.sub hcb))
  have hcont_psi : Continuous (fun x : ℝ × ℝ => xorPsi x.1 x.2) := by
    unfold xorPsi xorZ
    have hca : Continuous (fun x : ℝ × ℝ => binaryEntropy x.1) := continuous_binaryEntropy.comp continuous_fst
    have hcb : Continuous (fun x : ℝ × ℝ => binaryEntropy x.2) := continuous_binaryEntropy.comp continuous_snd
    have hcz : Continuous (fun x : ℝ × ℝ => binaryEntropy (x.1 + x.2 - 2 * x.1 * x.2)) :=
      continuous_binaryEntropy.comp ((continuous_fst.add continuous_snd).sub
        ((continuous_const.mul continuous_fst).mul continuous_snd))
    exact ((continuous_const.sub (continuous_const.mul hcz)).add hca).add hcb
  have hKε_compact : IsCompact Kε :=
    hK_compact.inter_right (isClosed_le continuous_const hcont_phi)
  by_cases hne : Kε.Nonempty
  · obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hKε_compact.exists_isMinOn hne hcont_psi.continuousOn
    have hpsi_pos : 0 < xorPsi x₀.1 x₀.2 := by
      have hnn := xorPsi_nonneg hx₀_mem.1.1.1 hx₀_mem.1.1.2 hx₀_mem.1.2.1 hx₀_mem.1.2.2
      refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
      have hzero := (xorPsi_eq_zero_iff hx₀_mem.1.1.1 hx₀_mem.1.1.2 hx₀_mem.1.2.1 hx₀_mem.1.2.2).mp h0
      have hphi0 : xorPhi x₀.1 x₀.2 = 0 := by
        unfold xorPhi
        rcases hzero with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
      have : ε ≤ xorPhi x₀.1 x₀.2 := hx₀_mem.2
      linarith
    refine ⟨3 / xorPsi x₀.1 x₀.2, by positivity, fun a b ha0 ha1 hb0 hb1 => ?_⟩
    by_cases hphi_le : xorPhi a b ≤ ε
    · have := xorPsi_nonneg ha0 ha1 hb0 hb1
      have : 0 ≤ 3 / xorPsi x₀.1 x₀.2 * xorPsi a b := by positivity
      linarith
    · push_neg at hphi_le
      have hmem : (a, b) ∈ Kε := ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hphi_le.le⟩
      have hpsi_ge : xorPsi x₀.1 x₀.2 ≤ xorPsi a b := isMinOn_iff.mp hx₀_min (a, b) hmem
      have hphi_le3 : xorPhi a b ≤ 3 := by
        unfold xorPhi
        have ha_nn := InfoTheory.Known.binaryEntropy_nonneg ha0 ha1
        have ha_le := InfoTheory.Known.binaryEntropy_le_one ha0 ha1
        have hb_nn := InfoTheory.Known.binaryEntropy_nonneg hb0 hb1
        have hb_le := InfoTheory.Known.binaryEntropy_le_one hb0 hb1
        have h1 : |binaryEntropy a + binaryEntropy b - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h2 : min (binaryEntropy a) (1 - binaryEntropy a) ≤ 1 := le_trans (min_le_left _ _) ha_le
        have h3 : min (binaryEntropy b) (1 - binaryEntropy b) ≤ 1 := le_trans (min_le_left _ _) hb_le
        linarith
      have hmul : 3 ≤ 3 / xorPsi x₀.1 x₀.2 * xorPsi a b := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hpsi_pos]; linarith
      linarith
  · refine ⟨1, one_pos, fun a b ha0 ha1 hb0 hb1 => ?_⟩
    have hnot : (a, b) ∉ Kε := fun h => hne ⟨(a, b), h⟩
    have hlt : xorPhi a b < ε := by
      by_contra h; push_neg at h; exact hnot ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, h⟩
    have := xorPsi_nonneg ha0 ha1 hb0 hb1
    linarith

private lemma sum_comp_le_univ {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (hg : Function.Injective g) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ a : α, f (g a) ≤ ∑ b : β, f b := by
  rw [← Finset.sum_image (f := f) (g := g) (fun a _ b _ h => hg h)]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- Discrete triangle-to-`L¹` rigidity step:
    given `u, v : Fin d → ℝ` in `[0, 1]` with `d ≥ 6`, `0 < δ ≤ 1/6`, `2 ≤ δ * d`, and
    triangle-averaged `φ` bounded by `η * d²`, there exists `c ∈ {0, 1}` such that
    `(∑ j, |u j - c|) / d ≤ 24 * η / δ² + δ` and `(∑ k, |v k - (1 - c)|) / d ≤ 24 * η / δ² + δ`. -/
lemma discrete_triangle_rigidity {d : ℕ} (hd : 6 ≤ d)
    (u v : Fin d → ℝ) (hu : ∀ j, 0 ≤ u j ∧ u j ≤ 1) (hv : ∀ k, 0 ≤ v k ∧ v k ≤ 1)
    {η : ℝ} (hη : 0 ≤ η)
    (htri : ∑ j : Fin d, ∑ k : Fin d,
      (if j.val + k.val < d then |u j + v k - 1| + min (u j) (1 - u j) + min (v k) (1 - v k) else 0) ≤
      η * (d : ℝ) ^ 2)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 6) (hdδ : 2 ≤ δ * (d : ℝ)) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧
      ((∑ j : Fin d, |u j - c|) / (d : ℝ) ≤ 24 * η / δ ^ 2 + δ) ∧
      ((∑ k : Fin d, |v k - (1 - c)|) / (d : ℝ) ≤ 24 * η / δ ^ 2 + δ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let L : ℕ := Nat.floor (δ * (d : ℝ))
  have hL_ge2 : 2 ≤ L := Nat.le_floor hdδ
  have hL_pos : 1 ≤ L := by omega
  have hL_le_R : (L : ℝ) ≤ δ * (d : ℝ) := Nat.floor_le (by positivity)
  have hL_le : L ≤ d / 6 := by
    have h1 : (L : ℝ) ≤ (d : ℝ) / 6 := le_trans hL_le_R (by nlinarith)
    have h2 : (6 * L : ℝ) ≤ (d : ℝ) := by linarith
    have h3 : 6 * L ≤ d := by exact_mod_cast h2
    omega
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hL_ge_half : δ * (d : ℝ) / 2 ≤ (L : ℝ) := by
    have h1 : δ * (d : ℝ) - 1 < (L : ℝ) := by linarith [Nat.lt_floor_add_one (δ * (d : ℝ))]
    linarith
  have hdL_ratio : (d : ℝ) / (L : ℝ) ≤ 2 / δ := by
    rw [div_le_div_iff₀ hL_posR hδ0]; linarith
  have hLd_ratio : (L : ℝ) / (d : ℝ) ≤ δ := by
    rw [div_le_iff₀ hd_pos]; exact hL_le_R
  let vbar : ℝ := (∑ k : Fin L, v ⟨k.val, by omega⟩) / (L : ℝ)
  have hvbar0 : 0 ≤ vbar := div_nonneg (Finset.sum_nonneg fun k _ => (hv _).1) hL_posR.le
  have hvbar1 : vbar ≤ 1 := by
    rw [div_le_one hL_posR]
    calc ∑ k : Fin L, v ⟨k.val, by omega⟩ ≤ ∑ _k : Fin L, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hv _).2
      _ = (L : ℝ) := by simp
  let c : ℝ := if 1 - vbar ≤ 1 / 2 then 0 else 1
  have hc_01 : c = 0 ∨ c = 1 := by dsimp [c]; split_ifs <;> simp
  have hc_dist : |(1 - vbar) - c| = min (1 - vbar) vbar := by
    dsimp [c]; split_ifs with h
    · rw [sub_zero, abs_of_nonneg (by linarith), min_eq_left (by linarith)]
    · rw [abs_of_nonpos (by linarith), min_eq_right (by linarith)]; ring
  have hmin_lip : ∀ a b : ℝ, min a (1 - a) ≤ |a - b| + min b (1 - b) := fun a b => by
    rcases le_total b (1 - b) with hb | hb
    · rw [min_eq_left hb]
      exact le_trans (min_le_left _ _) (by linarith [le_abs_self (a - b)])
    · rw [min_eq_right hb]
      exact le_trans (min_le_right _ _) (by linarith [neg_le_abs (a - b)])
  have hnn_term : ∀ j k : Fin d,
      0 ≤ (if j.val + k.val < d then |u j + v k - 1| + min (u j) (1 - u j) + min (v k) (1 - v k) else 0) :=
    fun j k => by
      split_ifs
      · have h1 := abs_nonneg (u j + v k - 1)
        have h2 : 0 ≤ min (u j) (1 - u j) := le_min (hu j).1 (by linarith [(hu j).2])
        have h3 : 0 ≤ min (v k) (1 - v k) := le_min (hv k).1 (by linarith [(hv k).2])
        linarith
      · exact le_rfl
  have hsub1 : ∑ j : Fin (d - L), ∑ k : Fin L,
      (|u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1| +
        min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩) +
        min (v ⟨k.val, by omega⟩) (1 - v ⟨k.val, by omega⟩)) ≤ η * (d : ℝ) ^ 2 := by
    let fj : Fin (d - L) → Fin d := fun j => ⟨j.val, by omega⟩
    let fk : Fin L → Fin d := fun k => ⟨k.val, by omega⟩
    calc ∑ j : Fin (d - L), ∑ k : Fin L,
          (|u (fj j) + v (fk k) - 1| + min (u (fj j)) (1 - u (fj j)) + min (v (fk k)) (1 - v (fk k)))
        = ∑ j : Fin (d - L), ∑ k : Fin L,
          (if (fj j).val + (fk k).val < d then
            |u (fj j) + v (fk k) - 1| + min (u (fj j)) (1 - u (fj j)) + min (v (fk k)) (1 - v (fk k)) else 0) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [if_pos (by dsimp [fj, fk]; omega)]
      _ ≤ ∑ j : Fin (d - L), ∑ k : Fin d,
          (if (fj j).val + k.val < d then
            |u (fj j) + v k - 1| + min (u (fj j)) (1 - u (fj j)) + min (v k) (1 - v k) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact sum_comp_le_univ fk (fun a b h => Fin.ext (by simpa [fk] using congrArg Fin.val h))
            (fun k => if (fj j).val + k.val < d then
              |u (fj j) + v k - 1| + min (u (fj j)) (1 - u (fj j)) + min (v k) (1 - v k) else 0)
            (fun k => hnn_term (fj j) k)
      _ ≤ ∑ j : Fin d, ∑ k : Fin d,
          (if j.val + k.val < d then
            |u j + v k - 1| + min (u j) (1 - u j) + min (v k) (1 - v k) else 0) := by
          exact sum_comp_le_univ fj (fun a b h => Fin.ext (by simpa [fj] using congrArg Fin.val h))
            (fun j => ∑ k : Fin d, if j.val + k.val < d then
              |u j + v k - 1| + min (u j) (1 - u j) + min (v k) (1 - v k) else 0)
            (fun j => Finset.sum_nonneg fun k _ => hnn_term j k)
      _ ≤ η * (d : ℝ) ^ 2 := htri
  have hu_vbar : ∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - (1 - vbar)| ≤ η * (d : ℝ) ^ 2 / (L : ℝ) := by
    have hpt : ∀ j : Fin (d - L), |u ⟨j.val, by omega⟩ - (1 - vbar)| ≤
        (∑ k : Fin L, |u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1|) / (L : ℝ) := fun j => by
      have heq : u ⟨j.val, by omega⟩ - (1 - vbar) =
          (∑ k : Fin L, (u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1)) / (L : ℝ) := by
        dsimp only [vbar]
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
        simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hL_posR.ne']; ring
      rw [heq, abs_div, abs_of_pos hL_posR]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hL_posR.le
    calc ∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - (1 - vbar)|
        ≤ ∑ j : Fin (d - L), (∑ k : Fin L, |u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1|) / (L : ℝ) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = (∑ j : Fin (d - L), ∑ k : Fin L, |u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1|) / (L : ℝ) := by
          rw [Finset.sum_div]
      _ ≤ (η * (d : ℝ) ^ 2) / (L : ℝ) := by
          refine div_le_div_of_nonneg_right (le_trans ?_ hsub1) hL_posR.le
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          have hj := hu ⟨j.val, by omega⟩
          have hk := hv ⟨k.val, by omega⟩
          have h2 : 0 ≤ min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩) :=
            le_min hj.1 (by linarith [hj.2])
          have h3 : 0 ≤ min (v ⟨k.val, by omega⟩) (1 - v ⟨k.val, by omega⟩) :=
            le_min hk.1 (by linarith [hk.2])
          linarith
  have hu_min : ∑ j : Fin (d - L), min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩) ≤
      η * (d : ℝ) ^ 2 / (L : ℝ) := by
    rw [le_div_iff₀ hL_posR]
    calc (∑ j : Fin (d - L), min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩)) * (L : ℝ)
        = ∑ j : Fin (d - L), ∑ _k : Fin L, min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      _ ≤ η * (d : ℝ) ^ 2 := by
          refine le_trans (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_) hsub1
          have h1 := abs_nonneg (u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1)
          have hk := hv ⟨k.val, by omega⟩
          have h3 : 0 ≤ min (v ⟨k.val, by omega⟩) (1 - v ⟨k.val, by omega⟩) :=
            le_min hk.1 (by linarith [hk.2])
          linarith
  have hdL_ge : (d : ℝ) / 2 ≤ ((d - L : ℕ) : ℝ) := by
    have : d ≤ 2 * (d - L) := by omega
    have : (d : ℝ) ≤ 2 * ((d - L : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hc_bound : |(1 - vbar) - c| ≤ 4 * η * (d : ℝ) / (L : ℝ) := by
    rw [hc_dist]
    have havg : ((d - L : ℕ) : ℝ) * min (1 - vbar) vbar ≤
        ∑ j : Fin (d - L), (|u ⟨j.val, by omega⟩ - (1 - vbar)| +
          min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩)) := by
      calc ((d - L : ℕ) : ℝ) * min (1 - vbar) vbar
          = ∑ _j : Fin (d - L), min (1 - vbar) (1 - (1 - vbar)) := by simp [sub_sub_cancel]
        _ ≤ ∑ j : Fin (d - L), (|(1 - vbar) - u ⟨j.val, by omega⟩| +
              min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩)) :=
            Finset.sum_le_sum fun j _ => hmin_lip _ _
        _ = ∑ j : Fin (d - L), (|u ⟨j.val, by omega⟩ - (1 - vbar)| +
              min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩)) := by
            refine Finset.sum_congr rfl fun j _ => by rw [abs_sub_comm]
    rw [Finset.sum_add_distrib] at havg
    have hsum_le : ((d - L : ℕ) : ℝ) * min (1 - vbar) vbar ≤ 2 * (η * (d : ℝ) ^ 2 / (L : ℝ)) := by
      linarith
    have hmin_nn : 0 ≤ min (1 - vbar) vbar := le_min (by linarith) hvbar0
    have h1 : (d : ℝ) / 2 * min (1 - vbar) vbar ≤ 2 * (η * (d : ℝ) ^ 2 / (L : ℝ)) :=
      le_trans (mul_le_mul_of_nonneg_right hdL_ge hmin_nn) hsum_le
    have h2 : min (1 - vbar) vbar * (d : ℝ) ≤ (4 * η * (d : ℝ) / (L : ℝ)) * (d : ℝ) := by
      have h1' : min (1 - vbar) vbar * (d : ℝ) = 2 * ((d : ℝ) / 2 * min (1 - vbar) vbar) := by ring
      have : (4 * η * (d : ℝ) / (L : ℝ)) * (d : ℝ) = 2 * (2 * (η * (d : ℝ) ^ 2 / (L : ℝ))) := by ring
      linarith
    exact le_of_mul_le_mul_right h2 hd_pos
  -- Bound `∑_{j < d - L} |u j - c| ≤ 5 * η * d² / L`
  have hu_prefix : ∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - c| ≤ 5 * η * (d : ℝ) ^ 2 / (L : ℝ) := by
    have htri_u : ∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - c| ≤
        (∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - (1 - vbar)|) +
          ((d - L : ℕ) : ℝ) * |(1 - vbar) - c| := by
      calc ∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - c|
          ≤ ∑ j : Fin (d - L), (|u ⟨j.val, by omega⟩ - (1 - vbar)| + |(1 - vbar) - c|) :=
            Finset.sum_le_sum fun j _ => by
              have : u ⟨j.val, by omega⟩ - c = (u ⟨j.val, by omega⟩ - (1 - vbar)) + ((1 - vbar) - c) := by ring
              rw [this]; exact abs_add_le _ _
        _ = (∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - (1 - vbar)|) +
              ((d - L : ℕ) : ℝ) * |(1 - vbar) - c| := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hdL_le : ((d - L : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d L
    have h2 : ((d - L : ℕ) : ℝ) * |(1 - vbar) - c| ≤ (d : ℝ) * (4 * η * (d : ℝ) / (L : ℝ)) :=
      mul_le_mul hdL_le hc_bound (abs_nonneg _) hd_pos.le
    have hring : η * (d : ℝ) ^ 2 / (L : ℝ) + (d : ℝ) * (4 * η * (d : ℝ) / (L : ℝ)) =
        5 * η * (d : ℝ) ^ 2 / (L : ℝ) := by ring
    linarith
  -- Helper to split `Fin d` into `< d - L` and `≥ d - L`
  have hsplit_any : ∀ (f : Fin d → ℝ), (∀ i, 0 ≤ f i ∧ f i ≤ 1) →
      ∑ i : Fin d, f i ≤ (∑ i : Fin (d - L), f ⟨i.val, by omega⟩) + (L : ℝ) := by
    intro f hf
    have hpart : ∑ i : Fin d, f i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < d - L), f i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d - L), f i) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hpart]
    have hleft : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.val < d - L), f i =
        ∑ i : Fin (d - L), f ⟨i.val, by omega⟩ := by
      let fi : Fin (d - L) → Fin d := fun i => ⟨i.val, by omega⟩
      have himg : Finset.univ.filter (fun i : Fin d => i.val < d - L) = Finset.univ.image fi := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
        · rintro ⟨j, rfl⟩; exact j.isLt
      rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [fi] using congrArg Fin.val h))]
    have hright : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d - L), f i ≤ (L : ℝ) := by
      have hcard : (Finset.univ.filter (fun i : Fin d => ¬ i.val < d - L)).card = L := by
        let fr : Fin L → Fin d := fun i => ⟨d - L + i.val, by omega⟩
        have himg : Finset.univ.filter (fun i : Fin d => ¬ i.val < d - L) = Finset.univ.image fr := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hi; exact ⟨⟨i.val - (d - L), by omega⟩, Fin.ext (by dsimp [fr]; omega)⟩
          · rintro ⟨j, rfl⟩; dsimp [fr]; omega
        rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [fr] at this; omega)), Finset.card_fin]
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d - L), f i
          ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.val < d - L), (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => (hf i).2
        _ = (L : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
    linarith
  have hu_final : (∑ j : Fin d, |u j - c|) / (d : ℝ) ≤ 24 * η / δ ^ 2 + δ := by
    have h1 := hsplit_any (fun j => |u j - c|) (fun j => ⟨abs_nonneg _, by
      rw [abs_le]; rcases hc_01 with hc | hc <;> rw [hc] <;> constructor <;> linarith [(hu j).1, (hu j).2]⟩)
    have h2 : (∑ j : Fin d, |u j - c|) / (d : ℝ) ≤ 5 * η * ((d : ℝ) / (L : ℝ)) + (L : ℝ) / (d : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      have : (5 * η * ((d : ℝ) / (L : ℝ)) + (L : ℝ) / (d : ℝ)) * (d : ℝ) =
          5 * η * (d : ℝ) ^ 2 / (L : ℝ) + (L : ℝ) := by field_simp [hd_pos.ne', hL_posR.ne']
      linarith
    have h3 : 5 * η * ((d : ℝ) / (L : ℝ)) ≤ 10 * η / δ := by
      have := mul_le_mul_of_nonneg_left hdL_ratio (by positivity : 0 ≤ 5 * η)
      linarith [show 5 * η * (2 / δ) = 10 * η / δ by ring]
    have h4 : 10 * η / δ ≤ 24 * η / δ ^ 2 := by
      rw [div_le_div_iff₀ hδ0 (by positivity)]
      nlinarith [mul_nonneg hη hδ0.le]
    linarith
  -- Now bound `v` using `[0, L) × [0, d - L) ⊂ T_d` and `hu_prefix`!
  have hv_final : (∑ k : Fin d, |v k - (1 - c)|) / (d : ℝ) ≤ 24 * η / δ ^ 2 + δ := by
    have hsub2 : ∑ j : Fin L, ∑ k : Fin (d - L), |u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1| ≤
        η * (d : ℝ) ^ 2 := by
      let fj : Fin L → Fin d := fun j => ⟨j.val, by omega⟩
      let fk : Fin (d - L) → Fin d := fun k => ⟨k.val, by omega⟩
      calc ∑ j : Fin L, ∑ k : Fin (d - L), |u (fj j) + v (fk k) - 1|
          ≤ ∑ j : Fin L, ∑ k : Fin (d - L),
            (if (fj j).val + (fk k).val < d then
              |u (fj j) + v (fk k) - 1| + min (u (fj j)) (1 - u (fj j)) + min (v (fk k)) (1 - v (fk k)) else 0) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            rw [if_pos (by dsimp [fj, fk]; omega)]
            have hj := hu (fj j)
            have hk := hv (fk k)
            have h2 : 0 ≤ min (u (fj j)) (1 - u (fj j)) := le_min hj.1 (by linarith [hj.2])
            have h3 : 0 ≤ min (v (fk k)) (1 - v (fk k)) := le_min hk.1 (by linarith [hk.2])
            linarith
        _ ≤ ∑ j : Fin L, ∑ k : Fin d,
            (if (fj j).val + k.val < d then
              |u (fj j) + v k - 1| + min (u (fj j)) (1 - u (fj j)) + min (v k) (1 - v k) else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            exact sum_comp_le_univ fk (fun a b h => Fin.ext (by simpa [fk] using congrArg Fin.val h))
              (fun k => if (fj j).val + k.val < d then
                |u (fj j) + v k - 1| + min (u (fj j)) (1 - u (fj j)) + min (v k) (1 - v k) else 0)
              (fun k => hnn_term (fj j) k)
        _ ≤ ∑ j : Fin d, ∑ k : Fin d,
            (if j.val + k.val < d then
              |u j + v k - 1| + min (u j) (1 - u j) + min (v k) (1 - v k) else 0) := by
            exact sum_comp_le_univ fj (fun a b h => Fin.ext (by simpa [fj] using congrArg Fin.val h))
              (fun j => ∑ k : Fin d, if j.val + k.val < d then
                |u j + v k - 1| + min (u j) (1 - u j) + min (v k) (1 - v k) else 0)
              (fun j => Finset.sum_nonneg fun k _ => hnn_term j k)
        _ ≤ η * (d : ℝ) ^ 2 := htri
    have hu_L : ∑ j : Fin L, |u ⟨j.val, by omega⟩ - c| ≤ 5 * η * (d : ℝ) ^ 2 / (L : ℝ) := by
      let emb : Fin L → Fin (d - L) := fun j => ⟨j.val, by omega⟩
      have h1 : ∑ j : Fin L, |u ⟨j.val, by omega⟩ - c| ≤ ∑ j : Fin (d - L), |u ⟨j.val, by omega⟩ - c| :=
        sum_comp_le_univ emb (fun a b h => Fin.ext (by simpa [emb] using congrArg Fin.val h))
          (fun j : Fin (d - L) => |u ⟨j.val, by omega⟩ - c|) (fun _ => abs_nonneg _)
      exact le_trans h1 hu_prefix
    have hv_prefix_mul : (L : ℝ) * ∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)| ≤
        η * (d : ℝ) ^ 2 + (d : ℝ) * (5 * η * (d : ℝ) ^ 2 / (L : ℝ)) := by
      have h1 : (L : ℝ) * ∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)| =
          ∑ j : Fin L, ∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)| := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [h1]
      calc ∑ j : Fin L, ∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)|
          ≤ ∑ j : Fin L, ∑ k : Fin (d - L),
              (|u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1| + |u ⟨j.val, by omega⟩ - c|) := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            have : v ⟨k.val, by omega⟩ - (1 - c) =
                (u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1) - (u ⟨j.val, by omega⟩ - c) := by ring
            rw [this]; exact abs_sub _ _
        _ = (∑ j : Fin L, ∑ k : Fin (d - L), |u ⟨j.val, by omega⟩ + v ⟨k.val, by omega⟩ - 1|) +
            ((d - L : ℕ) : ℝ) * (∑ j : Fin L, |u ⟨j.val, by omega⟩ - c|) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            rw [← Finset.mul_sum]
        _ ≤ η * (d : ℝ) ^ 2 + (d : ℝ) * (5 * η * (d : ℝ) ^ 2 / (L : ℝ)) := by
            have hdL_le : ((d - L : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d L
            have h2 := mul_le_mul hdL_le hu_L (Finset.sum_nonneg fun _ _ => abs_nonneg _) hd_pos.le
            linarith
    have hL_le_d : (L : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : L ≤ d)
    have hv_prefix : ∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)| ≤
        6 * η * (d : ℝ) ^ 3 / (L : ℝ) ^ 2 := by
      have h1 : η * (d : ℝ) ^ 2 ≤ η * (d : ℝ) ^ 3 / (L : ℝ) := by
        rw [le_div_iff₀ hL_posR]
        have : η * (d : ℝ) ^ 2 * (L : ℝ) ≤ η * (d : ℝ) ^ 2 * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hL_le_d (by positivity)
        linarith
      have h2 : (L : ℝ) * ∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)| ≤
          6 * η * (d : ℝ) ^ 3 / (L : ℝ) := by
        have h3 : (d : ℝ) * (5 * η * (d : ℝ) ^ 2 / (L : ℝ)) = 5 * η * (d : ℝ) ^ 3 / (L : ℝ) := by ring
        have h4 : η * (d : ℝ) ^ 3 / (L : ℝ) + 5 * η * (d : ℝ) ^ 3 / (L : ℝ) = 6 * η * (d : ℝ) ^ 3 / (L : ℝ) := by ring
        linarith
      rw [le_div_iff₀ (by positivity)]
      have : (∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)|) * (L : ℝ) ^ 2 =
          ((L : ℝ) * ∑ k : Fin (d - L), |v ⟨k.val, by omega⟩ - (1 - c)|) * (L : ℝ) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_right h2 hL_posR.le
      rw [div_mul_cancel₀ _ hL_posR.ne'] at this
      exact this
    have h1 := hsplit_any (fun k => |v k - (1 - c)|) (fun k => ⟨abs_nonneg _, by
      rw [abs_le]; rcases hc_01 with hc | hc <;> rw [hc] <;> constructor <;> linarith [(hv k).1, (hv k).2]⟩)
    have h2 : (∑ k : Fin d, |v k - (1 - c)|) / (d : ℝ) ≤
        6 * η * ((d : ℝ) / (L : ℝ)) ^ 2 + (L : ℝ) / (d : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      have : (6 * η * ((d : ℝ) / (L : ℝ)) ^ 2 + (L : ℝ) / (d : ℝ)) * (d : ℝ) =
          6 * η * (d : ℝ) ^ 3 / (L : ℝ) ^ 2 + (L : ℝ) := by field_simp [hd_pos.ne', hL_posR.ne']
      linarith
    have h3 : ((d : ℝ) / (L : ℝ)) ^ 2 ≤ (2 / δ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdL_ratio 2
    have h4 : 6 * η * ((d : ℝ) / (L : ℝ)) ^ 2 ≤ 24 * η / δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 6 * η)
      have hring : 6 * η * (2 / δ) ^ 2 = 24 * η / δ ^ 2 := by ring
      linarith
    linarith
  exact ⟨c, hc_01, hu_final, hv_final⟩

private lemma shortMinJ_S_le_pair {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {m d : ℕ} (hd : d < m)
    (P₁ : ProbDist (Fin m → X₁)) (P₂ : ProbDist (Fin m → X₂))
    (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d) :
    shortMinJ_S W hd P₁ P₂ S ≤ shortJ_S W hd P₁ P₂ S e₁ e₂ he₁ he₂ := by
  let f : Fin (d + 1) × Fin (d + 1) → ℝ := fun e =>
    shortJ_S W hd P₁ P₂ S e.1.val e.2.val (Nat.lt_succ_iff.mp e.1.isLt) (Nat.lt_succ_iff.mp e.2.isLt)
  change Finset.univ.inf' Finset.univ_nonempty f ≤
    f (⟨e₁, Nat.lt_succ_of_le he₁⟩, ⟨e₂, Nat.lt_succ_of_le he₂⟩)
  exact Finset.inf'_le f (Finset.mem_univ _)

set_option maxHeartbeats 1600000 in
/-- Quantitative finite-`m` gap for `m` sufficiently large when `b < 4 * a`:
    there exists `γ > 0` and `K₀ : ℕ` such that for all `k ≥ K₀` and all product laws `p₁, p₂`,
    the symmetric product-law rate is at most `1 / 2 - γ`. -/
lemma xorProd_gap_large_k {a b : ℕ} (ha : 0 < a) (hab : a < b) (hgt : b < 4 * a) :
    ∃ (K₀ : ℕ) (γ : ℝ), 0 < γ ∧ ∀ (k : ℕ) (hk : K₀ ≤ k) (hk1 : 1 ≤ k)
      (p₁ p₂ : Fin (k * b) → ProbDist Bool),
      have hd : k * a < k * b := Nat.mul_lt_mul_of_pos_left hab (by omega)
      Finset.univ.inf' Finset.univ_nonempty (fun S : SubsetId =>
        (1 / ((k * b : ℕ) * (subsetCard S : ℝ))) *
          shortMinJ_S xorMac hd (prodBlockDist p₁) (prodBlockDist p₂) S) ≤ 1 / 2 - γ := by
  -- Set `β = min (a / b) (1 / 2) > 1 / 4`, `gap = 2 * β - 1 / 2 > 0`.
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  let β : ℝ := min ((a : ℝ) / (b : ℝ)) (1 / 2)
  have hβ_gt : 1 / 4 < β := by
    refine lt_min ?_ (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) hb_pos]
    have : (b : ℝ) < 4 * (a : ℝ) := by exact_mod_cast hgt
    linarith
  have hβ_le : β ≤ 1 / 2 := min_le_right _ _
  let gap : ℝ := 2 * β - 1 / 2
  have hgap : 0 < gap := by dsimp [gap]; linarith
  -- Choose `δ = min (1 / 6) (gap / 32) > 0`, `ε = δ² * gap / (24 * 32) > 0`.
  let δ : ℝ := min (1 / 6) (gap / 32)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ16 : δ ≤ 1 / 6 := min_le_left _ _
  have hδ_gap : δ ≤ gap / 32 := min_le_right _ _
  let ε : ℝ := δ ^ 2 * gap / 768
  have hε0 : 0 < ε := by positivity
  obtain ⟨C, hC0, hPhi⟩ := xorPhi_le_eps_add_mul_xorPsi hε0
  -- Choose `γ` small enough so that `C * (2 * γ / β²) ≤ δ² * gap / 768` and `γ ≤ gap / 32`!
  let γ : ℝ := min (gap / 32) (min (1 / 64) (δ ^ 2 * gap * β ^ 2 / (1536 * C)))
  have hγ0 : 0 < γ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  -- Choose `K₀` large enough so that `d' = min (k * a) ((k * b - 1) / 2)` satisfies:
  -- `6 ≤ d'`, `2 ≤ δ * d'`, and `(d' : ℝ) / (k * b : ℝ) ≥ β - gap / 32`.
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (max 6 (16 / δ)) (max (32 / gap) (12 / β)))
  refine ⟨max 1 K₀, γ, hγ0, fun k hk hk1 p₁ p₂ => ?_⟩
  dsimp only
  have hkK₀ : K₀ ≤ k := le_trans (le_max_right _ _) hk
  have hk_gt : max (max 6 (16 / δ)) (max (32 / gap) (12 / β)) < (k : ℝ) :=
    lt_of_lt_of_le hK₀ (by exact_mod_cast hkK₀)
  let m := k * b
  let d := k * a
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hd_lt : d < m := Nat.mul_lt_mul_of_pos_left hab (by omega)
  by_contra hcontra
  push_neg at hcontra
  rw [Finset.lt_inf'_iff] at hcontra
  have hshort_le : ∀ (S : SubsetId) (e₁ e₂ : ℕ) (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d),
      shortMinJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) S ≤
        shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) S e₁ e₂ he₁ he₂ :=
    fun S e₁ e₂ he₁ he₂ => shortMinJ_S_le_pair xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) S e₁ e₂ he₁ he₂
  have hS1 : (1 / 2 - γ) * (m : ℝ) < shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) .s1 0 0 (Nat.zero_le _) (Nat.zero_le _) := by
    have h1 := hcontra SubsetId.s1 (Finset.mem_univ SubsetId.s1)
    have h2 := hshort_le .s1 0 0 (Nat.zero_le _) (Nat.zero_le _)
    have hsc : (subsetCard .s1 : ℝ) = 1 := by norm_num [subsetCard]
    rw [hsc, mul_one, one_div_mul_eq_div, lt_div_iff₀ hm_pos] at h1
    linarith
  have hS2 : (1 / 2 - γ) * (m : ℝ) < shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) .s2 0 0 (Nat.zero_le _) (Nat.zero_le _) := by
    have h1 := hcontra SubsetId.s2 (Finset.mem_univ SubsetId.s2)
    have h2 := hshort_le .s2 0 0 (Nat.zero_le _) (Nat.zero_le _)
    have hsc : (subsetCard .s2 : ℝ) = 1 := by norm_num [subsetCard]
    rw [hsc, mul_one, one_div_mul_eq_div, lt_div_iff₀ hm_pos] at h1
    linarith
  have hS12 : ∀ e₁ e₂ (he₁ : e₁ ≤ d) (he₂ : e₂ ≤ d),
      (1 - 2 * γ) * (m : ℝ) < shortJ_S xorMac hd_lt (prodBlockDist p₁) (prodBlockDist p₂) .s12 e₁ e₂ he₁ he₂ := by
    intro e₁ e₂ he₁ he₂
    have h1 := hcontra SubsetId.s12 (Finset.mem_univ SubsetId.s12)
    have h2 := hshort_le .s12 e₁ e₂ he₁ he₂
    have hsc : (subsetCard .s12 : ℝ) = 2 := by norm_num [subsetCard]
    rw [hsc, one_div_mul_eq_div, lt_div_iff₀ (by positivity)] at h1
    linarith
  let d' : ℕ := min d ((m - 1) / 2)
  have hd'_le_d : d' ≤ d := min_le_left _ _
  have h2d'_lt_m : 2 * d' < m := by
    have : d' ≤ (m - 1) / 2 := min_le_right _ _
    have hm1 : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
    omega
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hkm' : (k : ℝ) ≤ (m : ℝ) := by dsimp [m]; rw [Nat.cast_mul]; exact le_mul_of_one_le_right (by positivity) hb1
  have hd'_ratio : β - gap / 32 ≤ (d' : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have h1 : (β - gap / 32) * (m : ℝ) ≤ (d : ℝ) := by
      have hβa : β ≤ (a : ℝ) / (b : ℝ) := min_le_left _ _
      have hdm : (d : ℝ) = ((a : ℝ) / (b : ℝ)) * (m : ℝ) := by
        dsimp [d, m]; push_cast; field_simp [hb_pos.ne']
      nlinarith
    have h2 : (β - gap / 32) * (m : ℝ) ≤ (((m - 1) / 2 : ℕ) : ℝ) := by
      have hfloor : (m : ℝ) / 2 - 1 ≤ (((m - 1) / 2 : ℕ) : ℝ) := by
        have : m ≤ 2 * ((m - 1) / 2) + 2 := by omega
        have : (m : ℝ) ≤ 2 * (((m - 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
        linarith
      have hkm : 32 / gap < (m : ℝ) :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hk_gt) hkm'
      have h1_lt : 1 < (gap / 32) * (m : ℝ) := by
        have := (div_lt_iff₀ hgap).mp hkm
        linarith
      nlinarith
    have hmin : (d' : ℝ) = min (d : ℝ) (((m - 1) / 2 : ℕ) : ℝ) := by
      dsimp [d']; push_cast; rfl
    rw [hmin]; exact le_min h1 h2
  have hd'_ratio_halfβ : β / 2 ≤ (d' : ℝ) / (m : ℝ) := by
    have : gap / 32 ≤ β / 2 := by dsimp [gap]; linarith
    linarith
  have hd'_ge6 : 6 ≤ d' := by
    have hk_12 : 12 / β < (m : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hk_gt) hkm'
    have h6 : 6 < (d' : ℝ) := by
      have h1 : (β / 2) * (m : ℝ) ≤ (d' : ℝ) := (le_div_iff₀ hm_pos).mp hd'_ratio_halfβ
      have h2 : 12 < (m : ℝ) * β := (div_lt_iff₀ (by linarith)).mp hk_12
      linarith
    have : (6 : ℝ) < (d' : ℝ) := h6
    exact_mod_cast this.le
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (by omega : 0 < d')
  have hd'_δ : 2 ≤ δ * (d' : ℝ) := by
    have hk_δ : 16 / δ < (m : ℝ) :=
      lt_of_lt_of_le (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hk_gt) hkm'
    have h1 : (β / 2) * (m : ℝ) ≤ (d' : ℝ) := (le_div_iff₀ hm_pos).mp hd'_ratio_halfβ
    have h2 : 16 < (m : ℝ) * δ := (div_lt_iff₀ hδ0).mp hk_δ
    have h3 : (1 / 8 : ℝ) < β / 2 := by linarith
    have h4 : (1 / 8) * (m : ℝ) ≤ (d' : ℝ) := by nlinarith
    nlinarith
  -- Let `x_t = (p₁ t).pmf true`, `y_t = (p₂ t).pmf true`, `u_t = h_2(x_t)`, `v_t = h_2(y_t)`.
  let x : Fin m → ℝ := fun t => (p₁ t).pmf true
  let y : Fin m → ℝ := fun t => (p₂ t).pmf true
  let u : Fin m → ℝ := fun t => binaryEntropy (x t)
  let v : Fin m → ℝ := fun t => binaryEntropy (y t)
  have hx01 : ∀ t, 0 ≤ x t ∧ x t ≤ 1 := fun t => ⟨(p₁ t).nonneg true, by
    have := (p₁ t).sum_one; rw [Fintype.sum_bool] at this; linarith [(p₁ t).nonneg false]⟩
  have hy01 : ∀ t, 0 ≤ y t ∧ y t ≤ 1 := fun t => ⟨(p₂ t).nonneg true, by
    have := (p₂ t).sum_one; rw [Fintype.sum_bool] at this; linarith [(p₂ t).nonneg false]⟩
  have hu01 : ∀ t, 0 ≤ u t ∧ u t ≤ 1 := fun t =>
    ⟨InfoTheory.Known.binaryEntropy_nonneg (hx01 t).1 (hx01 t).2,
     InfoTheory.Known.binaryEntropy_le_one (hx01 t).1 (hx01 t).2⟩
  have hv01 : ∀ t, 0 ≤ v t ∧ v t ≤ 1 := fun t =>
    ⟨InfoTheory.Known.binaryEntropy_nonneg (hy01 t).1 (hy01 t).2,
     InfoTheory.Known.binaryEntropy_le_one (hy01 t).1 (hy01 t).2⟩
  have hS1_sum : (1 / 2 - γ) * (m : ℝ) < ∑ k : Fin m, u k := by
    have h := hS1
    rw [five_interval_exact_le xorMac hd_lt p₁ p₂ .s1 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl] at h
    simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    have heq : ∑ k : Fin m, macF_S xorMac .s1 (p₁ k) (p₂ ⟨(k.val + m) % m, Nat.mod_lt _ (by omega)⟩) =
        ∑ k : Fin m, u k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(xorMac_formulas _ _).1, shannonEntropy_bool_eq_binaryEntropy]
    linarith
  have hS2_sum : (1 / 2 - γ) * (m : ℝ) < ∑ k : Fin m, v k := by
    have h := hS2
    rw [five_interval_exact_le xorMac hd_lt p₁ p₂ .s2 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl] at h
    simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    have heq : ∑ k : Fin m, macF_S xorMac .s2 (p₁ k) (p₂ ⟨(k.val + m) % m, Nat.mod_lt _ (by omega)⟩) =
        ∑ k : Fin m, v k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hmod : (⟨(k.val + m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k := by
        apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      rw [hmod, (xorMac_formulas _ _).2.1, shannonEntropy_bool_eq_binaryEntropy]
    linarith
  -- For each `1 ≤ s ≤ d'`, `five_interval_exact_le` at `(0, s)` gives:
  -- `∑_{j < s} xorPsi (x j) (y (m - s + j)) ≤ 2 * γ * m`!
  have hpsi_plus : ∀ s : ℕ, (hs : s ≤ d') →
      ∑ j : Fin s, xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩) ≤ 2 * γ * (m : ℝ) := by
    intro s hs
    have h12 := hS12 0 s (Nat.zero_le _) (le_trans hs hd'_le_d)
    rw [five_interval_exact_le xorMac hd_lt p₁ p₂ .s12 0 s (Nat.zero_le _) (le_trans hs hd'_le_d) (Nat.zero_le _)] at h12
    simp only [Nat.sub_zero] at h12
    -- Note `m - (∑_k f_{12}(k) - ∑_{j < s} condDep(j)) = ∑_{j < s} (1 - (2 z - u - v)) + ∑_{j ≥ s} (1 - z)`!
    -- Specifically, `∑_{k < m} f_{12} ≤ s` on `< s` + `(m - s)` on `≥ s`:
    have hsplit_f12 : ∑ k : Fin m, macF_S xorMac .s12 (p₁ k) (p₂ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) ≤
        (∑ j : Fin s, xorZ (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩)) + ((m - s : ℕ) : ℝ) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k.val < s)
        (fun k => macF_S xorMac .s12 (p₁ k) (p₂ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩))).symm
      rw [hpart]
      have hL : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < s),
          macF_S xorMac .s12 (p₁ k) (p₂ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) =
          ∑ j : Fin s, xorZ (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩) := by
        let fj : Fin s → Fin m := fun j => ⟨j.val, by omega⟩
        have himg : Finset.univ.filter (fun k : Fin m => k.val < s) = Finset.univ.image fj := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [fj] using congrArg Fin.val h))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(xorMac_formulas _ _).2.2.1]
        have hidx : (⟨(j.val + m - s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - s + j.val, by omega⟩ := by
          apply Fin.ext; dsimp only
          have : j.val + m - s = m - s + j.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hidx]; rfl
      have hR : ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ k.val < s),
          macF_S xorMac .s12 (p₁ k) (p₂ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) ≤ ((m - s : ℕ) : ℝ) := by
        have hcard : (Finset.univ.filter (fun k : Fin m => ¬ k.val < s)).card = m - s := by
          let fr : Fin (m - s) → Fin m := fun i => ⟨s + i.val, by omega⟩
          have himg : Finset.univ.filter (fun k : Fin m => ¬ k.val < s) = Finset.univ.image fr := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hk; exact ⟨⟨k.val - s, by omega⟩, Fin.ext (by dsimp [fr]; omega)⟩
            · rintro ⟨i, rfl⟩; dsimp [fr]; omega
          rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp [fr] at this; omega)), Finset.card_fin]
        calc _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin m => ¬ k.val < s), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => by
                rw [(xorMac_formulas _ _).2.2.1]
                exact xorZ_le_one (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2
          _ = ((m - s : ℕ) : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      linarith
    have hcd_eq : ∑ j : Fin s, macCondDep xorMac (p₁ ⟨j.val, by omega⟩) (p₂ ⟨m - s + j.val, by omega⟩) =
        ∑ j : Fin s, (u ⟨j.val, by omega⟩ + v ⟨m - s + j.val, by omega⟩ -
          xorZ (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(xorMac_formulas _ _).2.2.2, shannonEntropy_bool_eq_binaryEntropy, shannonEntropy_bool_eq_binaryEntropy]
      rfl
    have hpsi_sum : ∑ j : Fin s, xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩) =
        (s : ℝ) - (∑ j : Fin s, xorZ (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩)) +
        ∑ j : Fin s, (u ⟨j.val, by omega⟩ + v ⟨m - s + j.val, by omega⟩ -
          xorZ (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩)) := by
      have h1 : ∀ j : Fin s, xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩) =
          1 - xorZ (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩) +
          (u ⟨j.val, by omega⟩ + v ⟨m - s + j.val, by omega⟩ -
            xorZ (x ⟨j.val, by omega⟩) (y ⟨m - s + j.val, by omega⟩)) := fun j => by
        unfold xorPsi u v; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hms : ((m - s : ℕ) : ℝ) + (s : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ m)
    rw [hcd_eq] at h12
    linarith
  -- Sum `hpsi_plus` over `s = 1, ..., d'` to bound the triangle sum of `xorPsi` by `2 * γ * m * d'`!
  have htri_psi_plus : ∑ j : Fin d', ∑ k : Fin d',
      (if j.val + k.val < d' then xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - 1 - k.val, by omega⟩) else 0) ≤
      2 * γ * (m : ℝ) * (d' : ℝ) := by
    -- Bijection `(j, k)` with `j + k < d'` ↔ `(s, j)` with `s = j + k + 1 ∈ {1, ..., d'}` and `j < s`!
    -- Note `m - 1 - k = m - (j + k + 1) + j`!
    have hrew : ∑ j : Fin d', ∑ k : Fin d',
        (if j.val + k.val < d' then xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - 1 - k.val, by omega⟩) else 0) =
        ∑ s : Fin d', ∑ j : Fin (s.val + 1),
          xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - (s.val + 1) + j.val, by omega⟩) := by
      -- Prove via `Finset.sum_sigma'` and explicit bijection!
      let LHS := Finset.univ.filter (fun p : Fin d' × Fin d' => p.1.val + p.2.val < d')
      let RHS : Finset (Σ s : Fin d', Fin (s.val + 1)) := Finset.univ
      have hL : ∑ j : Fin d', ∑ k : Fin d',
          (if j.val + k.val < d' then xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - 1 - k.val, by omega⟩) else 0) =
          ∑ p ∈ LHS, xorPsi (x ⟨p.1.val, by omega⟩) (y ⟨m - 1 - p.2.val, by omega⟩) := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      have hR : ∑ s : Fin d', ∑ j : Fin (s.val + 1),
          xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - (s.val + 1) + j.val, by omega⟩) =
          ∑ q ∈ RHS, xorPsi (x ⟨q.2.val, by omega⟩) (y ⟨m - (q.1.val + 1) + q.2.val, by omega⟩) := by
        exact (Fintype.sum_sigma (fun q : Σ s : Fin d', Fin (s.val + 1) =>
          xorPsi (x ⟨q.2.val, by omega⟩) (y ⟨m - (q.1.val + 1) + q.2.val, by omega⟩))).symm
      rw [hL, hR]
      refine Finset.sum_bij (fun p hp => ⟨⟨p.1.val + p.2.val, (Finset.mem_filter.mp hp).2⟩, ⟨p.1.val, by dsimp only; omega⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1.val = p₂.1.val := by
            have := congrArg (fun q : Σ s : Fin d', Fin (s.val + 1) => q.2.val) heq; exact this
          have h2 : p₁.1.val + p₁.2.val = p₂.1.val + p₂.2.val := by
            have := congrArg (fun q : Σ s : Fin d', Fin (s.val + 1) => q.1.val) heq; exact this
          exact Prod.ext (Fin.ext h1) (Fin.ext (by omega)))
        (fun q _ => ⟨(⟨q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩,
                      ⟨q.1.val - q.2.val, by have := q.1.isLt; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := q.1.isLt; have := q.2.isLt; dsimp only; omega⟩,
          by
            rcases q with ⟨⟨s, hs⟩, ⟨j, hj⟩⟩
            dsimp only at hj
            refine Sigma.ext (Fin.ext (by dsimp only; omega)) ?_
            exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl⟩)
        (fun p hp => by
          dsimp only
          congr 2; apply Fin.ext; dsimp only; have := (Finset.mem_filter.mp hp).2; omega)
    rw [hrew]
    calc ∑ s : Fin d', ∑ j : Fin (s.val + 1),
          xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - (s.val + 1) + j.val, by omega⟩)
        ≤ ∑ _s : Fin d', (2 * γ * (m : ℝ)) :=
          Finset.sum_le_sum fun s _ => hpsi_plus (s.val + 1) (by omega)
      _ = 2 * γ * (m : ℝ) * (d' : ℝ) := by simp [mul_comm, mul_assoc, mul_left_comm]
  -- Convert `xorPsi` triangle sum to `xorPhi` triangle sum with `η = ε + C * (2 * γ * m / d')`!
  -- Wait: `2 * γ * m * d' = (2 * γ * m / d') * d'²` and `m / d' ≤ 2 / β`!
  -- Wait: we chose `γ ≤ δ² * gap * β² / (1536 * C)`, so `C * (2 * γ * (2 / β)) ≤ δ² * gap * β / 384 ≤ δ² * gap / 768`!
  -- YES!! `β ≤ 1/2` gives `β / 384 ≤ 1 / 768`, so `η ≤ 2 * ε = δ² * gap / 384`,
  -- and `24 * η / δ² + δ ≤ 24 * gap / 384 + gap / 32 = gap / 16 + gap / 32 = 3 * gap / 32`!
  let η : ℝ := ε + C * (2 * γ * (m : ℝ) / (d' : ℝ))
  have hη_nn : 0 ≤ η := by positivity
  have hη_le : η ≤ δ ^ 2 * gap / 384 := by
    have hmd' : (m : ℝ) / (d' : ℝ) ≤ 2 / β := by
      rw [div_le_div_iff₀ hd'_pos (by linarith)]
      have := (le_div_iff₀ hm_pos).mp hd'_ratio_halfβ
      linarith
    have hγC : γ ≤ δ ^ 2 * gap * β ^ 2 / (1536 * C) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hterm : C * (2 * γ * (m : ℝ) / (d' : ℝ)) ≤ δ ^ 2 * gap / 768 := by
      have h1 : 2 * γ * (m : ℝ) / (d' : ℝ) ≤ 2 * γ * (2 / β) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hmd' (by positivity)
      have h2 : C * (2 * γ * (2 / β)) = (4 * C / β) * γ := by ring
      have h3 : (4 * C / β) * γ ≤ (4 * C / β) * (δ ^ 2 * gap * β ^ 2 / (1536 * C)) :=
        mul_le_mul_of_nonneg_left hγC (by positivity)
      have h4 : (4 * C / β) * (δ ^ 2 * gap * β ^ 2 / (1536 * C)) = δ ^ 2 * gap * β / 384 := by
        field_simp [hC0.ne', (by linarith : β ≠ 0)]; ring
      have h5 : δ ^ 2 * gap * β / 384 ≤ δ ^ 2 * gap / 768 := by
        have : δ ^ 2 * gap * β ≤ δ ^ 2 * gap * (1 / 2) :=
          mul_le_mul_of_nonneg_left hβ_le (by positivity)
        linarith
      linarith [mul_le_mul_of_nonneg_left h1 hC0.le]
    dsimp only [η, ε]; linarith
  have htri_phi_plus : ∑ j : Fin d', ∑ k : Fin d',
      (if j.val + k.val < d' then
        |u ⟨j.val, by omega⟩ + v ⟨m - 1 - k.val, by omega⟩ - 1| +
          min (u ⟨j.val, by omega⟩) (1 - u ⟨j.val, by omega⟩) +
          min (v ⟨m - 1 - k.val, by omega⟩) (1 - v ⟨m - 1 - k.val, by omega⟩) else 0) ≤
      η * (d' : ℝ) ^ 2 := by
    calc _ ≤ ∑ j : Fin d', ∑ k : Fin d',
          (if j.val + k.val < d' then
            ε + C * xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - 1 - k.val, by omega⟩) else 0) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact hPhi _ _ (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2
          · exact le_rfl
      _ ≤ (∑ _j : Fin d', ∑ _k : Fin d', ε) +
          C * ∑ j : Fin d', ∑ k : Fin d',
            (if j.val + k.val < d' then xorPsi (x ⟨j.val, by omega⟩) (y ⟨m - 1 - k.val, by omega⟩) else 0) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact le_rfl
          · linarith
      _ ≤ ε * (d' : ℝ) ^ 2 + C * (2 * γ * (m : ℝ) * (d' : ℝ)) := by
          have h1 : (∑ _j : Fin d', ∑ _k : Fin d', ε) = ε * (d' : ℝ) ^ 2 := by
            simp [sq, mul_comm, mul_assoc]
          linarith [mul_le_mul_of_nonneg_left htri_psi_plus hC0.le]
      _ = η * (d' : ℝ) ^ 2 := by
          dsimp only [η]; field_simp [hd'_pos.ne']
  -- Apply `discrete_triangle_rigidity` to `(u_j, v_{m-1-k})`!
  obtain ⟨c₁, hc₁, hu1_L1, hv2_L1⟩ := discrete_triangle_rigidity hd'_ge6
    (fun j : Fin d' => u ⟨j.val, by omega⟩) (fun k : Fin d' => v ⟨m - 1 - k.val, by omega⟩)
    (fun j => hu01 _) (fun k => hv01 _) hη_nn htri_phi_plus δ hδ0 hδ16 hd'_δ
  -- Symmetrically, apply `five_interval_exact_ge` at `(s, 0)` for `1 ≤ s ≤ d'` to get `c₂ ∈ {0, 1}`!
  have hpsi_minus : ∀ s : ℕ, (hs : s ≤ d') →
      ∑ j : Fin s, xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩) ≤ 2 * γ * (m : ℝ) := by
    intro s hs
    have h12 := hS12 s 0 (le_trans hs hd'_le_d) (Nat.zero_le _)
    rw [five_interval_exact_ge xorMac hd_lt p₁ p₂ .s12 s 0 (le_trans hs hd'_le_d) (Nat.zero_le _) (Nat.zero_le _)] at h12
    simp only [Nat.sub_zero] at h12
    have hsplit_f12 : ∑ k : Fin m, macF_S xorMac .s12 (p₁ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) (p₂ k) ≤
        (∑ j : Fin s, xorZ (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩)) + ((m - s : ℕ) : ℝ) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m => k.val < s)
        (fun k => macF_S xorMac .s12 (p₁ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) (p₂ k))).symm
      rw [hpart]
      have hL : ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val < s),
          macF_S xorMac .s12 (p₁ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) (p₂ k) =
          ∑ j : Fin s, xorZ (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩) := by
        let fj : Fin s → Fin m := fun j => ⟨j.val, by omega⟩
        have himg : Finset.univ.filter (fun k : Fin m => k.val < s) = Finset.univ.image fj := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hk; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.isLt
        rw [himg, Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [fj] using congrArg Fin.val h))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [(xorMac_formulas _ _).2.2.1]
        have hidx : (⟨(j.val + m - s) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨m - s + j.val, by omega⟩ := by
          apply Fin.ext; dsimp only
          have : j.val + m - s = m - s + j.val := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hidx]; unfold xorZ; dsimp only [x, y]; congr 1; ring
      have hR : ∑ k ∈ Finset.univ.filter (fun k : Fin m => ¬ k.val < s),
          macF_S xorMac .s12 (p₁ ⟨(k.val + m - s) % m, Nat.mod_lt _ (by omega)⟩) (p₂ k) ≤ ((m - s : ℕ) : ℝ) := by
        have hcard : (Finset.univ.filter (fun k : Fin m => ¬ k.val < s)).card = m - s := by
          let fr : Fin (m - s) → Fin m := fun i => ⟨s + i.val, by omega⟩
          have himg : Finset.univ.filter (fun k : Fin m => ¬ k.val < s) = Finset.univ.image fr := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hk; exact ⟨⟨k.val - s, by omega⟩, Fin.ext (by dsimp [fr]; omega)⟩
            · rintro ⟨i, rfl⟩; dsimp [fr]; omega
          rw [himg, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
            have := congrArg Fin.val h; dsimp [fr] at this; omega)), Finset.card_fin]
        calc _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin m => ¬ k.val < s), (1 : ℝ) :=
              Finset.sum_le_sum fun k _ => by
                rw [(xorMac_formulas _ _).2.2.1]
                exact xorZ_le_one (hx01 _).1 (hx01 _).2 (hy01 _).1 (hy01 _).2
          _ = ((m - s : ℕ) : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      linarith
    have hcd_eq : ∑ j : Fin s, macCondDep xorMac (p₁ ⟨m - s + j.val, by omega⟩) (p₂ ⟨j.val, by omega⟩) =
        ∑ j : Fin s, (v ⟨j.val, by omega⟩ + u ⟨m - s + j.val, by omega⟩ -
          xorZ (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(xorMac_formulas _ _).2.2.2, shannonEntropy_bool_eq_binaryEntropy, shannonEntropy_bool_eq_binaryEntropy]
      unfold xorZ u v; dsimp only [x, y]; congr 1
      · ring
      · congr 1; ring
    have hpsi_sum : ∑ j : Fin s, xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩) =
        (s : ℝ) - (∑ j : Fin s, xorZ (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩)) +
        ∑ j : Fin s, (v ⟨j.val, by omega⟩ + u ⟨m - s + j.val, by omega⟩ -
          xorZ (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩)) := by
      have h1 : ∀ j : Fin s, xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩) =
          1 - xorZ (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩) +
          (v ⟨j.val, by omega⟩ + u ⟨m - s + j.val, by omega⟩ -
            xorZ (y ⟨j.val, by omega⟩) (x ⟨m - s + j.val, by omega⟩)) := fun j => by
        unfold xorPsi u v; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    have hms : ((m - s : ℕ) : ℝ) + (s : ℝ) = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : s ≤ m)
    rw [hcd_eq] at h12
    linarith
  have htri_psi_minus : ∑ j : Fin d', ∑ k : Fin d',
      (if j.val + k.val < d' then xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - 1 - k.val, by omega⟩) else 0) ≤
      2 * γ * (m : ℝ) * (d' : ℝ) := by
    have hrew : ∑ j : Fin d', ∑ k : Fin d',
        (if j.val + k.val < d' then xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - 1 - k.val, by omega⟩) else 0) =
        ∑ s : Fin d', ∑ j : Fin (s.val + 1),
          xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - (s.val + 1) + j.val, by omega⟩) := by
      let LHS := Finset.univ.filter (fun p : Fin d' × Fin d' => p.1.val + p.2.val < d')
      let RHS : Finset (Σ s : Fin d', Fin (s.val + 1)) := Finset.univ
      have hL : ∑ j : Fin d', ∑ k : Fin d',
          (if j.val + k.val < d' then xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - 1 - k.val, by omega⟩) else 0) =
          ∑ p ∈ LHS, xorPsi (y ⟨p.1.val, by omega⟩) (x ⟨m - 1 - p.2.val, by omega⟩) := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      have hR : ∑ s : Fin d', ∑ j : Fin (s.val + 1),
          xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - (s.val + 1) + j.val, by omega⟩) =
          ∑ q ∈ RHS, xorPsi (y ⟨q.2.val, by omega⟩) (x ⟨m - (q.1.val + 1) + q.2.val, by omega⟩) := by
        exact (Fintype.sum_sigma (fun q : Σ s : Fin d', Fin (s.val + 1) =>
          xorPsi (y ⟨q.2.val, by omega⟩) (x ⟨m - (q.1.val + 1) + q.2.val, by omega⟩))).symm
      rw [hL, hR]
      refine Finset.sum_bij (fun p hp => ⟨⟨p.1.val + p.2.val, (Finset.mem_filter.mp hp).2⟩, ⟨p.1.val, by dsimp only; omega⟩⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 : p₁.1.val = p₂.1.val := congrArg (fun q : Σ s : Fin d', Fin (s.val + 1) => q.2.val) heq
          have h2 : p₁.1.val + p₁.2.val = p₂.1.val + p₂.2.val := congrArg (fun q : Σ s : Fin d', Fin (s.val + 1) => q.1.val) heq
          exact Prod.ext (Fin.ext h1) (Fin.ext (by omega)))
        (fun q _ => ⟨(⟨q.2.val, by have := q.1.isLt; have := q.2.isLt; omega⟩,
                      ⟨q.1.val - q.2.val, by have := q.1.isLt; omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := q.1.isLt; have := q.2.isLt; dsimp only; omega⟩,
          by
            rcases q with ⟨⟨s, hs⟩, ⟨j, hj⟩⟩
            dsimp only at hj
            refine Sigma.ext (Fin.ext (by dsimp only; omega)) ?_
            exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr rfl⟩)
        (fun p hp => by dsimp only; congr 2; apply Fin.ext; dsimp only; have := (Finset.mem_filter.mp hp).2; omega)
    rw [hrew]
    calc _ ≤ ∑ _s : Fin d', (2 * γ * (m : ℝ)) := Finset.sum_le_sum fun s _ => hpsi_minus (s.val + 1) (by omega)
      _ = 2 * γ * (m : ℝ) * (d' : ℝ) := by simp [mul_comm, mul_assoc, mul_left_comm]
  have htri_phi_minus : ∑ j : Fin d', ∑ k : Fin d',
      (if j.val + k.val < d' then
        |v ⟨j.val, by omega⟩ + u ⟨m - 1 - k.val, by omega⟩ - 1| +
          min (v ⟨j.val, by omega⟩) (1 - v ⟨j.val, by omega⟩) +
          min (u ⟨m - 1 - k.val, by omega⟩) (1 - u ⟨m - 1 - k.val, by omega⟩) else 0) ≤
      η * (d' : ℝ) ^ 2 := by
    calc _ ≤ ∑ j : Fin d', ∑ k : Fin d',
          (if j.val + k.val < d' then
            ε + C * xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - 1 - k.val, by omega⟩) else 0) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs
          · exact hPhi _ _ (hy01 _).1 (hy01 _).2 (hx01 _).1 (hx01 _).2
          · exact le_rfl
      _ ≤ (∑ _j : Fin d', ∑ _k : Fin d', ε) +
          C * ∑ j : Fin d', ∑ k : Fin d',
            (if j.val + k.val < d' then xorPsi (y ⟨j.val, by omega⟩) (x ⟨m - 1 - k.val, by omega⟩) else 0) := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> linarith
      _ ≤ ε * (d' : ℝ) ^ 2 + C * (2 * γ * (m : ℝ) * (d' : ℝ)) := by
          have h1 : (∑ _j : Fin d', ∑ _k : Fin d', ε) = ε * (d' : ℝ) ^ 2 := by simp [sq, mul_comm, mul_assoc]
          linarith [mul_le_mul_of_nonneg_left htri_psi_minus hC0.le]
      _ = η * (d' : ℝ) ^ 2 := by dsimp only [η]; field_simp [hd'_pos.ne']
  obtain ⟨c₂, hc₂, hv1_L1, hu2_L1⟩ := discrete_triangle_rigidity hd'_ge6
    (fun j : Fin d' => v ⟨j.val, by omega⟩) (fun k : Fin d' => u ⟨m - 1 - k.val, by omega⟩)
    (fun j => hv01 _) (fun k => hu01 _) hη_nn htri_phi_minus δ hδ0 hδ16 hd'_δ
  -- Bound `24 * η / δ² + δ ≤ 3 * gap / 32`!
  have hL1_bound : 24 * η / δ ^ 2 + δ ≤ 3 * gap / 32 := by
    have h1 : 24 * η / δ ^ 2 ≤ gap / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hη_le (by norm_num : (0 : ℝ) ≤ 24)
      linarith
    linarith
  -- Zero-delay bound: `∑_{t < m} (1 - u_t - v_t) ≤ ∑_{t < m} (1 - z(x_t, y_t)) < 2 * γ * m`!
  have hzero_sum : ∀ S_idx : Finset (Fin m), ∑ t ∈ S_idx, (1 - u t - v t) ≤ 2 * γ * (m : ℝ) := by
    intro S_idx
    have h12 := hS12 0 0 (Nat.zero_le _) (Nat.zero_le _)
    rw [five_interval_exact_le xorMac hd_lt p₁ p₂ .s12 0 0 (Nat.zero_le _) (Nat.zero_le _) le_rfl] at h12
    simp only [Nat.sub_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h12
    have h0 : ∑ t : Fin m, (1 - xorZ (x t) (y t)) < 2 * γ * (m : ℝ) := by
      have heq : ∑ t : Fin m, macF_S xorMac .s12 (p₁ t) (p₂ ⟨(t.val + m) % m, Nat.mod_lt _ (by omega)⟩) =
          ∑ t : Fin m, xorZ (x t) (y t) := by
        refine Finset.sum_congr rfl fun t _ => ?_
        have hmod : (⟨(t.val + m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = t := by
          apply Fin.ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt t.isLt]
        rw [hmod, (xorMac_formulas _ _).2.2.1]; rfl
      rw [heq] at h12
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      linarith
    have hle1 : ∑ t ∈ S_idx, (1 - u t - v t) ≤ ∑ t ∈ S_idx, (1 - xorZ (x t) (y t)) :=
      Finset.sum_le_sum fun t _ => by linarith [xorZ_le_add (hx01 t).1 (hx01 t).2 (hy01 t).1 (hy01 t).2]
    have hle2 : ∑ t ∈ S_idx, (1 - xorZ (x t) (y t)) ≤ ∑ t : Fin m, (1 - xorZ (x t) (y t)) :=
      Finset.sum_le_univ_sum_of_nonneg (fun t => by linarith [xorZ_le_one (hx01 t).1 (hx01 t).2 (hy01 t).1 (hy01 t).2])
    linarith
  -- Apply `hzero_sum` on `[0, d')` and `[m - d', m)` to force `c₁ + c₂ = 1`!
  have h2γmd : 2 * γ * (m : ℝ) / (d' : ℝ) ≤ 1 / 4 := by
    have hmd' : (m : ℝ) / (d' : ℝ) ≤ 8 := by
      rw [div_le_iff₀ hd'_pos]
      have h1 := (le_div_iff₀ hm_pos).mp hd'_ratio_halfβ
      have h2 : 1 / 8 < β / 2 := by linarith
      nlinarith
    have hγ64 : γ ≤ 1 / 64 := le_trans (min_le_right _ _) (min_le_left _ _)
    rw [mul_div_assoc]
    nlinarith
  have hc_sum_ge : 1 ≤ c₁ + c₂ := by
    let fL : Fin d' → Fin m := fun j => ⟨j.val, by omega⟩
    have hz := hzero_sum (Finset.univ.image fL)
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [fL] using congrArg Fin.val h))] at hz
    have hdiff : (1 - c₁ - c₂) * (d' : ℝ) ≤
        (∑ j : Fin d', (1 - u (fL j) - v (fL j))) +
        (∑ j : Fin d', |u (fL j) - c₁|) + (∑ j : Fin d', |v (fL j) - c₂|) := by
      have h1 : (1 - c₁ - c₂) * (d' : ℝ) = ∑ _j : Fin d', (1 - c₁ - c₂) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
      rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      linarith [le_abs_self (u (fL j) - c₁), le_abs_self (v (fL j) - c₂)]
    have hdiv : 1 - c₁ - c₂ ≤ 2 * γ * (m : ℝ) / (d' : ℝ) + (3 * gap / 32) + (3 * gap / 32) := by
      have h1 : (∑ j : Fin d', |u (fL j) - c₁|) ≤ (3 * gap / 32) * (d' : ℝ) :=
        (div_le_iff₀ hd'_pos).mp (le_trans hu1_L1 hL1_bound)
      have h2 : (∑ j : Fin d', |v (fL j) - c₂|) ≤ (3 * gap / 32) * (d' : ℝ) :=
        (div_le_iff₀ hd'_pos).mp (le_trans hv1_L1 hL1_bound)
      have h3 : (1 - c₁ - c₂) * (d' : ℝ) ≤ (2 * γ * (m : ℝ) / (d' : ℝ) + 3 * gap / 32 + 3 * gap / 32) * (d' : ℝ) := by
        have hring : (2 * γ * (m : ℝ) / (d' : ℝ) + 3 * gap / 32 + 3 * gap / 32) * (d' : ℝ) =
            2 * γ * (m : ℝ) + (3 * gap / 32) * (d' : ℝ) + (3 * gap / 32) * (d' : ℝ) := by
          field_simp [hd'_pos.ne']
        linarith
      exact le_of_mul_le_mul_right h3 hd'_pos
    have hgap_le : gap ≤ 1 / 2 := by dsimp [gap]; linarith
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> linarith
  have hc_sum_le : c₁ + c₂ ≤ 1 := by
    let fR : Fin d' → Fin m := fun k => ⟨m - 1 - k.val, by omega⟩
    have hz := hzero_sum (Finset.univ.image fR)
    rw [Finset.sum_image (fun a _ b _ h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [fR] at this; omega))] at hz
    have hdiff : (c₁ + c₂ - 1) * (d' : ℝ) ≤
        (∑ k : Fin d', (1 - u (fR k) - v (fR k))) +
        (∑ k : Fin d', |u (fR k) - (1 - c₂)|) + (∑ k : Fin d', |v (fR k) - (1 - c₁)|) := by
      have h1 : (c₁ + c₂ - 1) * (d' : ℝ) = ∑ _k : Fin d', (c₁ + c₂ - 1) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm]
      rw [h1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      linarith [le_abs_self (u (fR k) - (1 - c₂)), le_abs_self (v (fR k) - (1 - c₁))]
    have hdiv : c₁ + c₂ - 1 ≤ 2 * γ * (m : ℝ) / (d' : ℝ) + (3 * gap / 32) + (3 * gap / 32) := by
      have h1 : (∑ k : Fin d', |u (fR k) - (1 - c₂)|) ≤ (3 * gap / 32) * (d' : ℝ) :=
        (div_le_iff₀ hd'_pos).mp (le_trans hu2_L1 hL1_bound)
      have h2 : (∑ k : Fin d', |v (fR k) - (1 - c₁)|) ≤ (3 * gap / 32) * (d' : ℝ) :=
        (div_le_iff₀ hd'_pos).mp (le_trans hv2_L1 hL1_bound)
      have h3 : (c₁ + c₂ - 1) * (d' : ℝ) ≤ (2 * γ * (m : ℝ) / (d' : ℝ) + 3 * gap / 32 + 3 * gap / 32) * (d' : ℝ) := by
        have hring : (2 * γ * (m : ℝ) / (d' : ℝ) + 3 * gap / 32 + 3 * gap / 32) * (d' : ℝ) =
            2 * γ * (m : ℝ) + (3 * gap / 32) * (d' : ℝ) + (3 * gap / 32) * (d' : ℝ) := by
          field_simp [hd'_pos.ne']
        linarith
      exact le_of_mul_le_mul_right h3 hd'_pos
    have hgap_le : gap ≤ 1 / 2 := by dsimp [gap]; linarith
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl <;> linarith
  -- Contradict `hS1` (if `c₁ = 0, c₂ = 1`) or `hS2` (if `c₁ = 1, c₂ = 0`)!
  let fL : Fin d' → Fin m := fun j => ⟨j.val, by omega⟩
  let fR : Fin d' → Fin m := fun k => ⟨m - 1 - k.val, by omega⟩
  have hdisj : Disjoint (Finset.univ.image fL) (Finset.univ.image fR) := by
    rw [Finset.disjoint_left]
    intro t htL htR
    rcases Finset.mem_image.mp htL with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp htR with ⟨k, _, hk⟩
    have := congrArg Fin.val hk; dsimp [fL, fR] at this; omega
  have hcardU : (Finset.univ.image fL ∪ Finset.univ.image fR).card = 2 * d' := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa [fL] using congrArg Fin.val h)),
      Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [fR] at this; omega)),
      Finset.card_fin]; ring
  have hsum_le_complement : ∀ (g : Fin m → ℝ), (∀ t, g t ≤ 1) →
      ∑ t : Fin m, g t ≤
        (∑ j : Fin d', g (fL j)) + (∑ k : Fin d', g (fR k)) + ((m - 2 * d' : ℕ) : ℝ) := by
    intro g hg
    let U := Finset.univ.image fL ∪ Finset.univ.image fR
    have hpart : ∑ t : Fin m, g t = (∑ t ∈ U, g t) + (∑ t ∈ Finset.univ \ U, g t) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    rw [hpart]
    have hU : ∑ t ∈ U, g t = (∑ j : Fin d', g (fL j)) + (∑ k : Fin d', g (fR k)) := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa [fL] using congrArg Fin.val h)),
        Finset.sum_image (fun a _ b _ h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [fR] at this; omega))]
    have hC : ∑ t ∈ Finset.univ \ U, g t ≤ ((m - 2 * d' : ℕ) : ℝ) := by
      have hcardC : (Finset.univ \ U).card = m - 2 * d' := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hcardU]
      calc ∑ t ∈ Finset.univ \ U, g t ≤ ∑ _t ∈ Finset.univ \ U, (1 : ℝ) := Finset.sum_le_sum fun t _ => hg t
        _ = ((m - 2 * d' : ℕ) : ℝ) := by rw [Finset.sum_const, hcardC, nsmul_eq_mul, mul_one]
    linarith
  have hm2d' : ((m - 2 * d' : ℕ) : ℝ) = (m : ℝ) - 2 * (d' : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * d' ≤ m)]; push_cast; ring
  have hd'_le_m : (d' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : d' ≤ m)
  have hγ_gap : γ ≤ gap / 32 := min_le_left _ _
  have h2d'_ge : (2 * β - gap / 16) * (m : ℝ) ≤ 2 * (d' : ℝ) := by
    have := (le_div_iff₀ hm_pos).mp hd'_ratio; linarith
  rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
  · linarith
  · -- `c₁ = 0, c₂ = 1`: `u ≈ 0` on both `[0, d')` and `[m - d', m)`, contradicting `hS1_sum`!
    have h1 := hsum_le_complement u (fun t => (hu01 t).2)
    have hL : ∑ j : Fin d', u (fL j) ≤ (3 * gap / 32) * (d' : ℝ) := by
      have := (div_le_iff₀ hd'_pos).mp (le_trans hu1_L1 hL1_bound)
      have heq : ∑ j : Fin d', u (fL j) = ∑ j : Fin d', |u (fL j) - 0| :=
        Finset.sum_congr rfl fun j _ => by rw [sub_zero, abs_of_nonneg (hu01 _).1]
      linarith
    have hR : ∑ k : Fin d', u (fR k) ≤ (3 * gap / 32) * (d' : ℝ) := by
      have htmp := (div_le_iff₀ hd'_pos).mp (le_trans hu2_L1 hL1_bound)
      have heq : ∑ k : Fin d', u (fR k) = ∑ k : Fin d', |u ⟨m - 1 - k.val, by omega⟩ - (1 - 1)| :=
        Finset.sum_congr rfl fun k _ => by dsimp only [fR]; rw [sub_self, sub_zero, abs_of_nonneg (hu01 _).1]
      rw [heq]; exact htmp
    have h2 : (3 * gap / 32) * (d' : ℝ) ≤ (3 * gap / 32) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hd'_le_m (by positivity)
    rw [hm2d'] at h1
    dsimp [gap] at h1 h2 hL hR hS1_sum h2d'_ge hγ_gap
    nlinarith
  · -- `c₁ = 1, c₂ = 0`: `v ≈ 0` on both `[0, d')` and `[m - d', m)`, contradicting `hS2_sum`!
    have h1 := hsum_le_complement v (fun t => (hv01 t).2)
    have hL : ∑ j : Fin d', v (fL j) ≤ (3 * gap / 32) * (d' : ℝ) := by
      have := (div_le_iff₀ hd'_pos).mp (le_trans hv1_L1 hL1_bound)
      have heq : ∑ j : Fin d', v (fL j) = ∑ j : Fin d', |v (fL j) - 0| :=
        Finset.sum_congr rfl fun j _ => by rw [sub_zero, abs_of_nonneg (hv01 _).1]
      linarith
    have hR : ∑ k : Fin d', v (fR k) ≤ (3 * gap / 32) * (d' : ℝ) := by
      have htmp := (div_le_iff₀ hd'_pos).mp (le_trans hv2_L1 hL1_bound)
      have heq : ∑ k : Fin d', v (fR k) = ∑ k : Fin d', |v ⟨m - 1 - k.val, by omega⟩ - (1 - 1)| :=
        Finset.sum_congr rfl fun k _ => by dsimp only [fR]; rw [sub_self, sub_zero, abs_of_nonneg (hv01 _).1]
      rw [heq]; exact htmp
    have h2 : (3 * gap / 32) * (d' : ℝ) ≤ (3 * gap / 32) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left hd'_le_m (by positivity)
    rw [hm2d'] at h1
    dsimp [gap] at h1 h2 hL hR hS2_sum h2d'_ge hγ_gap
    nlinarith
  · linarith


end InfoTheory.PaperProofs.PartiallyAsynchronousMac
