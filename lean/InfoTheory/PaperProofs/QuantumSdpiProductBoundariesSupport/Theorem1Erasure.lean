import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Theorem1QC

/-!
# Erasure-Product Sandwich, Equality, and Depolarizing Instantiation (Theorem 1(3))

This module closes **Handover Item 4** (Theorem 1(3)):
1. Defines the `d`-dimensional quantum erasure channel `quantumErasureChannel d e` (`E_e`) and
   classical `d`-ary erasure channel `classicalErasureChannel d e` (`BEC_e`).
2. Proves both upper bounds unconditionally:
   - `bec_product_upper`: `η_D(BEC_e ⊗ N) ≤ 1 - e + e · η_D(N)` (via Theorem 1(1)).
   - `erasure_product_upper`: `η_D(E_e ⊗ N) ≤ 1 - e + e · η_D(N)` (HRSF 2022, Lemma 3.9, proved
     directly via orthogonal 2-block decomposition and Uhlmann–Lindblad DPI).
3. Proves both lower bounds unconditionally (replacing the vacuous `erasure_product_lower_of_binary`):
   - `erasure_product_lower`: `1 - e + e · c(N) ≤ η_D(E_e ⊗ N)`.
   - `bec_product_lower`: `1 - e + e · c(N) ≤ η_D(BEC_e ⊗ N)`.
4. Proves exact equality whenever `c(N) = η_D(N)` (`theorem1_erasure_eq_of_commuting`,
   `theorem1_bec_eq_of_commuting`) and instantiates `D_p(ρ) = (1 - p) ρ + p (I / 2)` with the
   explicitly cited Hiai–Ruskai (2016, Thm. 6.1) hypothesis (`HiaiRuskaiThm61_Depolarizing`,
   with proved non-vacuity witness at `p = 1`) to obtain
   `η_D(E_e ⊗ D_p) = η_D(BEC_e ⊗ D_p) = 1 - e + e (1 - p)^2`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Quantum and Classical Erasure Channels -/

/-- `d`-dimensional quantum erasure channel `E_e : ℂ^d → ℂ^{d+1}` with erasure probability
`e ∈ [0, 1]`: `E_e(ρ) = (1 - e) ρ ⊕ e Tr(ρ) |*⟩⟨*|`. -/
def quantumErasureChannel (d : ℕ) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    QuantumChannel d (d + 1) where
  numKraus := d + 1
  kraus := Fin.cases
    (Matrix.of fun (a : Fin (d + 1)) (b : Fin d) => if a.1 = b.1 then (Real.sqrt (1 - e) : ℂ) else 0)
    (fun j => Matrix.of fun (a : Fin (d + 1)) (b : Fin d) =>
      if a.1 = d ∧ b = j then (Real.sqrt e : ℂ) else 0)
  tracePreserving := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    ext a b
    rw [Matrix.add_apply, Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_ofReal]
    have h0 : (∑ x : Fin (d + 1),
        (if x.1 = a.1 then (Real.sqrt (1 - e) : ℂ) else 0) *
        (if x.1 = b.1 then (Real.sqrt (1 - e) : ℂ) else 0)) =
        if a = b then ((1 - e : ℝ) : ℂ) else 0 := by
      rw [Finset.sum_eq_single (Fin.castSucc a)
        (fun x _ hx => by
          have : x.1 ≠ a.1 := fun h => hx (Fin.ext h)
          simp [this])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Fin.val_castSucc, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr he1)]
      · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        simp [hab, hne]
    have h1 : (∑ j : Fin d, ∑ x : Fin (d + 1),
        (if x.1 = d ∧ a = j then (Real.sqrt e : ℂ) else 0) *
        (if x.1 = d ∧ b = j then (Real.sqrt e : ℂ) else 0)) =
        if a = b then (e : ℂ) else 0 := by
      rw [Finset.sum_eq_single a (fun j _ hj => Finset.sum_eq_zero fun x _ => by simp [Ne.symm hj])
        (fun h => absurd (Finset.mem_univ a) h)]
      rw [Finset.sum_eq_single (Fin.last d)
        (fun x _ hx => by
          have : x.1 ≠ d := fun h => hx (Fin.ext h)
          simp [this])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Fin.val_last, true_and, ↓reduceIte]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, ← Complex.ofReal_mul, Real.mul_self_sqrt he0]
      · simp [hab, Ne.symm hab]
    have h0' : (∑ x : Fin (d + 1),
        starRingEnd ℂ (if x.1 = a.1 then (Real.sqrt (1 - e) : ℂ) else 0) *
        (if x.1 = b.1 then (Real.sqrt (1 - e) : ℂ) else 0)) =
        if a = b then ((1 - e : ℝ) : ℂ) else 0 := by
      convert h0 using 2 with x; split_ifs <;> simp
    have h1' : (∑ j : Fin d, ∑ x : Fin (d + 1),
        starRingEnd ℂ (if x.1 = d ∧ a = j then (Real.sqrt e : ℂ) else 0) *
        (if x.1 = d ∧ b = j then (Real.sqrt e : ℂ) else 0)) =
        if a = b then (e : ℂ) else 0 := by
      convert h1 using 3 with j x; split_ifs <;> simp
    rw [h0', h1']
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl, if_pos rfl, Matrix.one_apply_eq]; push_cast; ring
    · simp [Matrix.one_apply_ne hab, hab]

lemma quantumErasureChannel_applyMat {d : ℕ} {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (X : Matrix (Fin d) (Fin d) ℂ) (a b : Fin (d + 1)) :
    (quantumErasureChannel d e he0 he1).applyMat X a b =
      if ha : a.1 < d then
        if hb : b.1 < d then ((1 - e : ℝ) : ℂ) * X ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0
      else if b.1 = d then (e : ℂ) * X.trace else 0 := by
  unfold QuantumChannel.applyMat quantumErasureChannel
  dsimp only
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, Matrix.add_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases ha : a.1 < d
  · rw [dif_pos ha]
    have her : (∑ j : Fin d, ∑ r : Fin d, (∑ s : Fin d,
        (if a.1 = d ∧ s = j then (Real.sqrt e : ℂ) else 0) * X s r) *
        star (if b.1 = d ∧ r = j then (Real.sqrt e : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => by
        rw [Finset.sum_eq_zero fun s _ => by simp [ha.ne], zero_mul]
    rw [her, add_zero]
    by_cases hb : b.1 < d
    · rw [dif_pos hb]
      rw [Finset.sum_eq_single (⟨b.1, hb⟩ : Fin d)
        (fun r _ hr => by
          have : b.1 ≠ r.1 := fun h => hr (Fin.ext h.symm)
          simp [this])
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single (⟨a.1, ha⟩ : Fin d)
        (fun s _ hs => by
          have : a.1 ≠ s.1 := fun h => hs (Fin.ext h.symm)
          simp [this])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      have hsq : (Real.sqrt (1 - e) : ℂ) * (Real.sqrt (1 - e) : ℂ) = ((1 - e : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr he1)]
      calc (Real.sqrt (1 - e) : ℂ) * X ⟨a.1, ha⟩ ⟨b.1, hb⟩ * (Real.sqrt (1 - e) : ℂ)
          = ((Real.sqrt (1 - e) : ℂ) * (Real.sqrt (1 - e) : ℂ)) * X ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by ring
        _ = ((1 - e : ℝ) : ℂ) * X ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by rw [hsq]
    · rw [dif_neg hb]
      refine Finset.sum_eq_zero fun r _ => ?_
      have : b.1 ≠ r.1 := by omega
      simp [this]
  · rw [dif_neg ha]
    have ha_eq : a.1 = d := by omega
    have huner : (∑ r : Fin d, (∑ s : Fin d,
        (if a.1 = s.1 then (Real.sqrt (1 - e) : ℂ) else 0) * X s r) *
        star (if b.1 = r.1 then (Real.sqrt (1 - e) : ℂ) else 0)) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have hz : (∑ s : Fin d, (if a.1 = s.1 then (Real.sqrt (1 - e) : ℂ) else 0) * X s r) = 0 :=
          Finset.sum_eq_zero fun s _ => by
            have hne : a.1 ≠ s.1 := by omega
            rw [if_neg hne, zero_mul]
        rw [hz, zero_mul]
    rw [huner, zero_add]
    by_cases hb : b.1 = d
    · rw [if_pos hb]
      simp only [ha_eq, hb, true_and]
      have hterm : ∀ j : Fin d,
          (∑ r : Fin d, (∑ s : Fin d, (if s = j then (Real.sqrt e : ℂ) else 0) * X s r) *
            star (if r = j then (Real.sqrt e : ℂ) else 0)) = (e : ℂ) * X j j := fun j => by
        rw [Finset.sum_eq_single j (fun r _ hr => by simp [hr]) (fun h => absurd (Finset.mem_univ j) h),
          Finset.sum_eq_single j (fun s _ hs => by simp [hs]) (fun h => absurd (Finset.mem_univ j) h)]
        simp only [↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        have hsq : (Real.sqrt e : ℂ) * (Real.sqrt e : ℂ) = (e : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt he0]
        calc (Real.sqrt e : ℂ) * X j j * (Real.sqrt e : ℂ)
            = ((Real.sqrt e : ℂ) * (Real.sqrt e : ℂ)) * X j j := by ring
          _ = (e : ℂ) * X j j := by rw [hsq]
      simp_rw [hterm, ← Finset.mul_sum]; rfl
    · rw [if_neg hb]
      exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => by simp [hb]

/-- Classical `d`-ary erasure transition matrix `BEC_e : Fin d → Fin (d + 1) → ℝ`. -/
def classicalErasureMatrix (d : ℕ) (e : ℝ) (x : Fin d) (y : Fin (d + 1)) : ℝ :=
  if y.1 = x.1 then 1 - e else if y.1 = d then e else 0

/-- Classical `d`-ary erasure channel `BEC_e` embedded as a quantum–classical channel. -/
def classicalErasureChannel (d : ℕ) (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    QuantumChannel d (d + 1) :=
  embeddedClassicalChannel (classicalErasureMatrix d e)
    (fun x y => by unfold classicalErasureMatrix; split_ifs <;> linarith)
    (fun x => by
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ i : Fin d, classicalErasureMatrix d e x i.castSucc = 1 - e := by
        rw [Finset.sum_eq_single x (fun i _ hi => by
          unfold classicalErasureMatrix
          have hne : i.1 ≠ x.1 := fun h => hi (Fin.ext h)
          simp [hne, i.2.ne]) (fun h => absurd (Finset.mem_univ x) h)]
        simp [classicalErasureMatrix]
      have h2 : classicalErasureMatrix d e x (Fin.last d) = e := by
        unfold classicalErasureMatrix; simp [x.2.ne']
      rw [h1, h2]; ring)

lemma classicalErasureChannel_etaD {d : ℕ} (hd : 2 ≤ d) {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    etaD umegakiRelEntropy (classicalErasureChannel d e he0 he1) = 1 - e := by
  unfold classicalErasureChannel
  rw [embeddedClassical_etaD_eq_etaKL]
  -- Every classical KL divergence scales by exactly `1 - e`:
  have hkl_scale : ∀ (p q : Fin d → ℝ),
      (∀ x, 0 ≤ p x) → (∑ x, p x = 1) → (∀ x, 0 ≤ q x) → (∑ x, q x = 1) →
      klDivENN p q < ⊤ →
      (klDivENN (fun y => ∑ x, p x * classicalErasureMatrix d e x y)
                (fun y => ∑ x, q x * classicalErasureMatrix d e x y)).toReal =
        (1 - e) * (klDivENN p q).toReal := by
    intro p q hp0 hp1 hq0 hq1 hfin
    have hno_in : ¬ ∃ b : Fin d, 0 < p b ∧ q b ≤ 0 := by
      intro h; unfold klDivENN at hfin; rw [if_pos h] at hfin; exact lt_irrefl ⊤ hfin
    have hout_cast : ∀ (r : Fin d → ℝ) (i : Fin d),
        ∑ x : Fin d, r x * classicalErasureMatrix d e x i.castSucc = (1 - e) * r i := fun r i => by
      rw [Finset.sum_eq_single i (fun x _ hx => by
        unfold classicalErasureMatrix
        have hne : i.1 ≠ x.1 := fun h => hx (Fin.ext h.symm)
        simp [hne, i.2.ne]) (fun h => absurd (Finset.mem_univ i) h)]
      simp [classicalErasureMatrix, mul_comm]
    have hout_last : ∀ (r : Fin d → ℝ), ∑ x, r x = 1 →
        ∑ x : Fin d, r x * classicalErasureMatrix d e x (Fin.last d) = e := fun r hr => by
      have h1 : ∀ x : Fin d, r x * classicalErasureMatrix d e x (Fin.last d) = r x * e := fun x => by
        unfold classicalErasureMatrix; simp [x.2.ne']
      simp_rw [h1, ← Finset.sum_mul, hr, one_mul]
    have hno_out : ¬ ∃ b : Fin (d + 1),
        0 < (∑ x, p x * classicalErasureMatrix d e x b) ∧
        (∑ x, q x * classicalErasureMatrix d e x b) ≤ 0 := by
      rintro ⟨b, hbp, hbq⟩
      by_cases hb : b.1 < d
      · have hb_eq : b = (⟨b.1, hb⟩ : Fin d).castSucc := Fin.ext rfl
        rw [hb_eq] at hbp hbq
        rw [hout_cast p ⟨b.1, hb⟩] at hbp
        rw [hout_cast q ⟨b.1, hb⟩] at hbq
        have h1me : 0 < 1 - e := by
          by_contra h0; have : 1 - e = 0 := le_antisymm (not_lt.mp h0) (sub_nonneg.mpr he1)
          rw [this, zero_mul] at hbp; exact lt_irrefl 0 hbp
        have hpb : 0 < p ⟨b.1, hb⟩ := pos_of_mul_pos_right hbp h1me.le
        have hqb : q ⟨b.1, hb⟩ ≤ 0 := nonpos_of_mul_nonpos_right hbq h1me
        exact hno_in ⟨⟨b.1, hb⟩, hpb, hqb⟩
      · have hb_eq : b = Fin.last d := Fin.ext (by simp [Fin.last]; omega)
        rw [hb_eq] at hbp hbq
        rw [hout_last p hp1] at hbp
        rw [hout_last q hq1] at hbq
        linarith
    have hkl_in_nn : 0 ≤ ∑ b : Fin d, if 0 < p b then p b * Real.log (p b / q b) else 0 := by
      have hterm : ∀ b : Fin d, p b - q b ≤ if 0 < p b then p b * Real.log (p b / q b) else 0 := fun b => by
        by_cases hpb : 0 < p b
        · rw [if_pos hpb]
          have hqb : 0 < q b := by
            by_contra h; exact hno_in ⟨b, hpb, not_lt.mp h⟩
          have hlog := Real.add_one_le_exp (-Real.log (p b / q b))
          rw [Real.exp_neg, Real.exp_log (div_pos hpb hqb), inv_div] at hlog
          have := mul_le_mul_of_nonneg_left (by linarith : 1 - q b / p b ≤ Real.log (p b / q b)) hpb.le
          have hmul : p b * (1 - q b / p b) = p b - q b := by field_simp [hpb.ne']
          linarith
        · rw [if_neg hpb]
          have hpz : p b = 0 := le_antisymm (not_lt.mp hpb) (hp0 b)
          linarith [hq0 b]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun b _ => hterm b
      rw [Finset.sum_sub_distrib, hp1, hq1, sub_self] at hsum
      exact hsum
    unfold klDivENN
    rw [if_neg hno_in, if_neg hno_out, Fin.sum_univ_castSucc]
    simp_rw [hout_cast p, hout_cast q, hout_last p hp1, hout_last q hq1]
    have hlast0 : (if 0 < e then e * Real.log (e / e) else 0) = 0 := by
      split_ifs with he
      · rw [div_self he.ne', Real.log_one, mul_zero]
      · rfl
    rw [hlast0, add_zero]
    have hsum_eq : (∑ i : Fin d, if 0 < (1 - e) * p i then ((1 - e) * p i) * Real.log (((1 - e) * p i) / ((1 - e) * q i)) else 0) =
        (1 - e) * ∑ i : Fin d, if 0 < p i then p i * Real.log (p i / q i) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1me : 0 < 1 - e
      · by_cases hpi : 0 < p i
        · rw [if_pos (mul_pos h1me hpi), if_pos hpi, mul_div_mul_left _ _ h1me.ne']; ring
        · have hpz : p i = 0 := le_antisymm (not_lt.mp hpi) (hp0 i)
          simp [hpz]
      · have h0 : 1 - e = 0 := le_antisymm (not_lt.mp h1me) (sub_nonneg.mpr he1)
        simp [h0]
    rw [hsum_eq, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr he1) hkl_in_nn),
      ENNReal.toReal_ofReal hkl_in_nn]
  -- Every element of the `etaKL` set equals `1 - e`, and the set is nonempty:
  unfold etaKL
  have hne : { r : ℝ | ∃ p q : Fin d → ℝ,
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      0 < klDivENN p q ∧ klDivENN p q < ⊤ ∧
      r = (klDivENN (fun y => ∑ x, p x * classicalErasureMatrix d e x y)
            (fun y => ∑ x, q x * classicalErasureMatrix d e x y)).toReal /
          (klDivENN p q).toReal }.Nonempty := by
    let p : Fin d → ℝ := fun x => if x.1 = 0 then 1 else 0
    let q : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hkl : klDivENN p q = ENNReal.ofReal (Real.log d) := by
      unfold klDivENN
      have hno : ¬ ∃ b : Fin d, 0 < p b ∧ q b ≤ 0 := by
        rintro ⟨b, _, hle⟩; exact not_lt.mpr hle (inv_pos.mpr hd_pos)
      rw [if_neg hno]; congr 1
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)
        (fun x _ hx => by simp [p, Fin.ext_iff.not.mp hx])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [p, q]
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    refine ⟨_, p, q, fun x => by dsimp [p]; split_ifs <;> norm_num, ?_,
      fun _ => inv_nonneg.mpr hd_pos.le, ?_,
      by rw [hkl]; exact ENNReal.ofReal_pos.mpr hlog_pos,
      by rw [hkl]; exact ENNReal.ofReal_lt_top, rfl⟩
    · rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)
        (fun x _ hx => by simp [p, Fin.ext_iff.not.mp hx])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [p]
    · simp [q, hd_pos.ne']
  have hall : ∀ r ∈ { r : ℝ | ∃ p q : Fin d → ℝ,
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      0 < klDivENN p q ∧ klDivENN p q < ⊤ ∧
      r = (klDivENN (fun y => ∑ x, p x * classicalErasureMatrix d e x y)
            (fun y => ∑ x, q x * classicalErasureMatrix d e x y)).toReal /
          (klDivENN p q).toReal }, r = 1 - e := by
    rintro r ⟨p, q, hp0, hp1, hq0, hq1, hpos, hfin, rfl⟩
    rw [hkl_scale p q hp0 hp1 hq0 hq1 hfin]
    have hden : 0 < (klDivENN p q).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
    exact mul_div_cancel_right₀ (1 - e) hden.ne'
  refine le_antisymm (csSup_le hne fun r hr => (hall r hr).le) ?_
  obtain ⟨r₀, hr₀⟩ := hne
  rw [← hall r₀ hr₀]
  exact le_csSup ⟨1 - e, fun r hr => (hall r hr).le⟩ hr₀

/-! ### 2. Upper Bounds for `BEC_e ⊗ N` and `E_e ⊗ N` -/

/-- **Theorem 1(3) (upper bound for `BEC_e ⊗ N`):**
`η_D(BEC_e ⊗ N) ≤ 1 - e + e · η_D(N)`. -/
theorem bec_product_upper {d d₂ d₂' : ℕ} (hd : 2 ≤ d) (hd₂ : 2 ≤ d₂)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (N : QuantumChannel d₂ d₂') :
    etaD umegakiRelEntropy (channelTensor (classicalErasureChannel d e he0 he1) N) ≤
      1 - e + e * etaD umegakiRelEntropy N := by
  have h := qc_quantum_percolation umegakiRelEntropy
    (classicalErasureChannel d e he0 he1)
    (embeddedClassicalChannel_isQCChannel _ _ _) N
    (etaD_le_one umegakiRelEntropy N (etaD_set_nonempty hd₂ N))
    (etaD_set_nonempty (by nlinarith) _)
  rw [classicalErasureChannel_etaD hd he0 he1] at h
  linarith

/-- Partial trace over the first subsystem `A` of a bipartite matrix on `dA * dB`. -/
private def partialTraceA {dA dB : ℕ} (X : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    Matrix (Fin dB) (Fin dB) ℂ :=
  Matrix.of fun i j => ∑ a : Fin dA, X (finProdFinEquiv (a, i)) (finProdFinEquiv (a, j))

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

private def permU {m n : ℕ} (e : Fin m ≃ Fin n) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j => if e j = i then 1 else 0

private lemma permU_mul_self {m n : ℕ} (e : Fin m ≃ Fin n) : (permU e)ᴴ * permU e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permU, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i) (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.injective.ne (Ne.symm hij)]

private lemma permU_conj_apply {m n : ℕ} (e : Fin m ≃ Fin n) (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin n) :
    (permU e * A * (permU e)ᴴ) i j = A (e.symm i) (e.symm j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permU, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm j) (fun k _ hk => by
    have : e k ≠ j := fun h => hk (by rw [← h, e.symm_apply_apply]); simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (e.symm i) (fun k _ hk => by
    have : e k ≠ i := fun h => hk (by rw [← h, e.symm_apply_apply]); simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

private lemma partialTraceA_eq_swap_partialTraceB {dA dB : ℕ}
    (X : Matrix (Fin (dA * dB)) (Fin (dA * dB)) ℂ) :
    let eSwap : Fin (dA * dB) ≃ Fin (dB * dA) :=
      finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
    partialTraceA (dA := dA) (dB := dB) X =
      partialTraceB (dA := dB) (dB := dA) (permU eSwap * X * (permU eSwap)ᴴ) := by
  intro eSwap
  ext i j
  simp only [partialTraceA, partialTraceB, Matrix.of_apply, permU_conj_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : eSwap.symm ⟨i.val * dA + a.val, by nlinarith [i.isLt, a.isLt]⟩ =
      ⟨a.val * dB + i.val, by nlinarith [a.isLt, i.isLt]⟩ := by
    have ha : (⟨i.val * dA + a.val, by nlinarith [i.isLt, a.isLt]⟩ : Fin (dB * dA)) = finProdFinEquiv (i, a) :=
      Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
    rw [ha]; simp only [eSwap, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
  have h2 : eSwap.symm ⟨j.val * dA + a.val, by nlinarith [j.isLt, a.isLt]⟩ =
      ⟨a.val * dB + j.val, by nlinarith [a.isLt, j.isLt]⟩ := by
    have ha : (⟨j.val * dA + a.val, by nlinarith [j.isLt, a.isLt]⟩ : Fin (dB * dA)) = finProdFinEquiv (j, a) :=
      Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
    rw [ha]; simp only [eSwap, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
    exact Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
  rw [h1, h2]
  congr 1 <;> exact Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])

private lemma partialTraceA_dpi {dA dB : ℕ} (ρ σ : DensityMatrix (dA * dB))
    (ρB σB : DensityMatrix dB)
    (hρ : ρB.mat = partialTraceA (dA := dA) (dB := dB) ρ.mat)
    (hσ : σB.mat = partialTraceA (dA := dA) (dB := dB) σ.mat) :
    umegakiRelEntropy.D ρB σB ≤ umegakiRelEntropy.D ρ σ := by
  let eSwap : Fin (dA * dB) ≃ Fin (dB * dA) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  let U := permU eSwap
  let ρ' : DensityMatrix (dB * dA) :=
    { mat := U * ρ.mat * Uᴴ
      posSemidef := by simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj ρ.posSemidef Uᴴ
      trace_one := by
        calc (U * ρ.mat * Uᴴ).trace = (Uᴴ * (U * ρ.mat)).trace := Matrix.trace_mul_comm _ _
          _ = ((Uᴴ * U) * ρ.mat).trace := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [permU_mul_self, Matrix.one_mul, ρ.trace_one] }
  let σ' : DensityMatrix (dB * dA) :=
    { mat := U * σ.mat * Uᴴ
      posSemidef := by simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj σ.posSemidef Uᴴ
      trace_one := by
        calc (U * σ.mat * Uᴴ).trace = (Uᴴ * (U * σ.mat)).trace := Matrix.trace_mul_comm _ _
          _ = ((Uᴴ * U) * σ.mat).trace := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [permU_mul_self, Matrix.one_mul, σ.trace_one] }
  have hD_swap : umegakiRelEntropy.D ρ' σ' = umegakiRelEntropy.D ρ σ :=
    umegakiD_isometry_eq U (permU_mul_self eSwap) ρ σ ρ' σ' rfl rfl
  rw [← hD_swap]
  exact umegakiRelEntropy.partialTraceB_dpi ρ' σ' ρB σB
    (hρ.trans (partialTraceA_eq_swap_partialTraceB ρ.mat))
    (hσ.trans (partialTraceA_eq_swap_partialTraceB σ.mat))

/-- **Theorem 1(3) (upper bound for `E_e ⊗ N`, HRSF 2022 Lemma 3.9):**
`η_D(E_e ⊗ N) ≤ 1 - e + e · η_D(N)`. -/
theorem erasure_product_upper {d d₂ d₂' : ℕ} (hd : 1 ≤ d) (hd₂ : 2 ≤ d₂)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (N : QuantumChannel d₂ d₂') :
    etaD umegakiRelEntropy (channelTensor (quantumErasureChannel d e he0 he1) N) ≤
      1 - e + e * etaD umegakiRelEntropy N := by
  have hd_prod : 2 ≤ d * d₂ := by nlinarith
  refine csSup_le (etaD_set_nonempty hd_prod _) ?_
  rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
  -- Embed `(E_e ⊗ N)(ρ)` isometrically into `2 * (d * d₂')` as a 2-block diagonal matrix
  -- `cqBlockMat ![1 - e, e] ![(id ⊗ N)(ρ), |0⟩⟨0| ⊗ N(Tr_A ρ)]`.
  let V : Matrix (Fin (2 * (d * d₂'))) (Fin ((d + 1) * d₂')) ℂ :=
    Matrix.of fun r s =>
      let rp := finProdFinEquiv.symm r
      let sp := finProdFinEquiv.symm s
      let r2 := finProdFinEquiv.symm rp.2
      if rp.1 = 0 then
        if sp.1.1 = r2.1.1 ∧ sp.2 = r2.2 then 1 else 0
      else
        if r2.1.1 = 0 ∧ sp.1.1 = d ∧ sp.2 = r2.2 then 1 else 0
  have hV_iso : Vᴴ * V = 1 := by
    ext s₁ s₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Matrix.one_apply]
    set p₁ := finProdFinEquiv.symm s₁
    set p₂ := finProdFinEquiv.symm s₂
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin 2 × Fin (d * d₂') =>
      star (if q.1 = 0 then if p₁.1.1 = (finProdFinEquiv.symm q.2).1.1 ∧ p₁.2 = (finProdFinEquiv.symm q.2).2 then (1 : ℂ) else 0
            else if (finProdFinEquiv.symm q.2).1.1 = 0 ∧ p₁.1.1 = d ∧ p₁.2 = (finProdFinEquiv.symm q.2).2 then 1 else 0) *
      (if q.1 = 0 then if p₂.1.1 = (finProdFinEquiv.symm q.2).1.1 ∧ p₂.2 = (finProdFinEquiv.symm q.2).2 then 1 else 0
       else if (finProdFinEquiv.symm q.2).1.1 = 0 ∧ p₂.1.1 = d ∧ p₂.2 = (finProdFinEquiv.symm q.2).2 then 1 else 0))
      (fun _ => rfl), Fintype.sum_prod_type, Fin.sum_univ_two]
    by_cases h1 : p₁.1.1 < d
    · have hterm1 : (∑ x : Fin (d * d₂'),
          star (if (finProdFinEquiv.symm x).1.1 = 0 ∧ p₁.1.1 = d ∧ p₁.2 = (finProdFinEquiv.symm x).2 then (1 : ℂ) else 0) *
          (if (finProdFinEquiv.symm x).1.1 = 0 ∧ p₂.1.1 = d ∧ p₂.2 = (finProdFinEquiv.symm x).2 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => by simp [h1.ne]
      simp only [↓reduceIte, one_ne_zero]
      rw [hterm1, add_zero]
      rw [Finset.sum_eq_single (finProdFinEquiv (⟨p₁.1.1, h1⟩, p₁.2))
        (fun x _ hx => by
          have hne : ¬ (p₁.1.1 = (finProdFinEquiv.symm x).1.1 ∧ p₁.2 = (finProdFinEquiv.symm x).2) := fun ⟨ha, hb⟩ =>
            hx (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha.symm) hb.symm))
          rw [if_neg hne]; simp)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Equiv.symm_apply_apply, true_and, ↓reduceIte, star_one, one_mul]
      by_cases hs : s₁ = s₂
      · subst hs; simp [p₁, p₂]
      · have hne : ¬ (p₂.1.1 = p₁.1.1 ∧ p₂.2 = p₁.2) := fun ⟨ha, hb⟩ =>
          hs (finProdFinEquiv.symm.injective (Prod.ext (Fin.ext ha.symm) hb.symm))
        rw [if_neg hne, if_neg hs]
    · have hp1d : p₁.1.1 = d := by omega
      have hterm0 : (∑ x : Fin (d * d₂'),
          star (if p₁.1.1 = (finProdFinEquiv.symm x).1.1 ∧ p₁.2 = (finProdFinEquiv.symm x).2 then (1 : ℂ) else 0) *
          (if p₂.1.1 = (finProdFinEquiv.symm x).1.1 ∧ p₂.2 = (finProdFinEquiv.symm x).2 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun x _ => by
          have hne : ¬ (p₁.1.1 = (finProdFinEquiv.symm x).1.1 ∧ p₁.2 = (finProdFinEquiv.symm x).2) := fun ⟨h, _⟩ => by omega
          rw [if_neg hne]; simp
      simp only [↓reduceIte, one_ne_zero]
      rw [hterm0, zero_add]
      rw [Finset.sum_eq_single (finProdFinEquiv ((⟨0, hd⟩ : Fin d), p₁.2))
        (fun x _ hx => by
          have hne : ¬ ((finProdFinEquiv.symm x).1.1 = 0 ∧ p₁.1.1 = d ∧ p₁.2 = (finProdFinEquiv.symm x).2) :=
            fun ⟨ha, _, hb⟩ => hx (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb.symm))
          rw [if_neg hne]; simp)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [Equiv.symm_apply_apply, hp1d, true_and, ↓reduceIte, star_one, one_mul]
      by_cases hs : s₁ = s₂
      · subst hs
        rw [if_pos ⟨hp1d, rfl⟩, if_pos rfl]
      · have hne : ¬ (p₂.1.1 = d ∧ p₂.2 = p₁.2) := fun ⟨ha, hb⟩ =>
          hs (finProdFinEquiv.symm.injective (Prod.ext (Fin.ext (hp1d.trans ha.symm)) hb.symm))
        rw [if_neg hne, if_neg hs]
  -- Helper: `Tr_A ω` as a DensityMatrix on `d₂`:
  let mkTrA : DensityMatrix (d * d₂) → DensityMatrix d₂ := fun ω =>
    let eSwap : Fin (d * d₂) ≃ Fin (d₂ * d) :=
      finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
    { mat := partialTraceA (dA := d) (dB := d₂) ω.mat
      posSemidef := by
        rw [partialTraceA_eq_swap_partialTraceB]
        have hconj := posSemidef_conj ω.posSemidef ((permU eSwap)ᴴ)
        exact partialTraceB_posSemidef (by simpa [Matrix.conjTranspose_conjTranspose] using hconj)
      trace_one := by
        rw [partialTraceA_eq_swap_partialTraceB, partialTraceB_trace]
        calc (permU eSwap * ω.mat * (permU eSwap)ᴴ).trace
            = ((permU eSwap)ᴴ * (permU eSwap * ω.mat)).trace := Matrix.trace_mul_comm _ _
          _ = (((permU eSwap)ᴴ * permU eSwap) * ω.mat).trace := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [permU_mul_self, Matrix.one_mul, ω.trace_one] }
  -- Isometric lift `|0⟩⟨0| ⊗ τ` into `d * d₂'`:
  let W0 : Matrix (Fin (d * d₂')) (Fin d₂') ℂ :=
    Matrix.of fun r j => if (finProdFinEquiv.symm r).1.1 = 0 ∧ (finProdFinEquiv.symm r).2 = j then 1 else 0
  have hW0_iso : W0ᴴ * W0 = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W0, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (finProdFinEquiv (⟨0, hd⟩, i))
      (fun r _ hr => by
        have hne : ¬ ((finProdFinEquiv.symm r).1.1 = 0 ∧ (finProdFinEquiv.symm r).2 = i) := fun ⟨ha, hb⟩ =>
          hr (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb))
        rw [if_neg hne]; simp)
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  let lift0 : DensityMatrix d₂' → DensityMatrix (d * d₂') := fun τ =>
    { mat := W0 * τ.mat * W0ᴴ
      posSemidef := by simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj τ.posSemidef W0ᴴ
      trace_one := by
        calc (W0 * τ.mat * W0ᴴ).trace = (W0ᴴ * (W0 * τ.mat)).trace := Matrix.trace_mul_comm _ _
          _ = ((W0ᴴ * W0) * τ.mat).trace := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [hW0_iso, Matrix.one_mul, τ.trace_one] }
  -- Key identity: `V * (E_e ⊗ N)(ω) * Vᴴ = cqBlockMat ![1 - e, e] ![(id ⊗ N)(ω), lift0 (N (Tr_A ω))]`:
  have hV_conj : ∀ ω : DensityMatrix (d * d₂),
      V * (applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) ω).mat * Vᴴ =
        cqBlockMat ![1 - e, e]
          (fun b : Fin 2 => (![applyDensity (channelTensor (idQuantumChannel d) N) ω,
            lift0 (applyDensity N (mkTrA ω))] b).mat) := by
    intro ω
    -- Both sides are linear in `ω.mat`, so check on every Kronecker basis element `A ⊗ B`:
    have hmat_eq : ∀ X : Matrix (Fin (d * d₂)) (Fin (d * d₂)) ℂ,
        V * (channelTensor (quantumErasureChannel d e he0 he1) N).applyMat X * Vᴴ =
          cqBlockMat ![1 - e, e]
            ![(channelTensor (idQuantumChannel d) N).applyMat X,
              W0 * N.applyMat (partialTraceA (dA := d) (dB := d₂) X) * W0ᴴ] := by
      intro X
      have hbasis : X = ∑ r : Fin (d * d₂), ∑ s : Fin (d * d₂),
          X r s • kronMat (Matrix.single (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1 (1 : ℂ))
            (Matrix.single (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 (1 : ℂ)) := by
        ext i j
        obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finProdFinEquiv (m := d) (n := d₂)).surjective i
        obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finProdFinEquiv (m := d) (n := d₂)).surjective j
        rw [Matrix.sum_apply]
        simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat_finProdFinEquiv]
        rw [Finset.sum_eq_single (finProdFinEquiv (i₁, i₂)) _ (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single (finProdFinEquiv (j₁, j₂)) _ (fun h => absurd (Finset.mem_univ _) h)]
        · simp
        · intro s _ hs
          obtain ⟨⟨s₁, s₂⟩, rfl⟩ := (finProdFinEquiv (m := d) (n := d₂)).surjective s
          simp only [Equiv.symm_apply_apply, Matrix.single_apply]
          by_cases ha : s₁ = j₁
          · subst ha
            have hb : s₂ ≠ j₂ := fun hb => hs (by rw [hb])
            simp [hb]
          · simp [ha]
        · intro r _ hr
          obtain ⟨⟨r₁, r₂⟩, rfl⟩ := (finProdFinEquiv (m := d) (n := d₂)).surjective r
          refine Finset.sum_eq_zero fun s _ => ?_
          simp only [Equiv.symm_apply_apply, Matrix.single_apply]
          by_cases ha : r₁ = i₁
          · subst ha
            have hb : r₂ ≠ i₂ := fun hb => hr (by rw [hb])
            simp [hb]
          · simp [ha]
      -- Verify directly on Kronecker products `kronMat A B`:
      have hkron : ∀ (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d₂) (Fin d₂) ℂ),
          V * (channelTensor (quantumErasureChannel d e he0 he1) N).applyMat (kronMat A B) * Vᴴ =
            cqBlockMat ![1 - e, e]
              ![(channelTensor (idQuantumChannel d) N).applyMat (kronMat A B),
                W0 * N.applyMat (partialTraceA (dA := d) (dB := d₂) (kronMat A B)) * W0ᴴ] := by
        intro A B
        rw [channelTensor_applyMat_kron, channelTensor_applyMat_kron, idQuantumChannel_applyMat]
        have htrA : partialTraceA (dA := d) (dB := d₂) (kronMat A B) = A.trace • B := by
          ext i j; simp [partialTraceA, kronMat_finProdFinEquiv, Matrix.trace, Finset.sum_mul]
        rw [htrA]
        have hN_smul : N.applyMat (A.trace • B) = A.trace • N.applyMat B := by
          unfold QuantumChannel.applyMat; simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
        rw [hN_smul, Matrix.mul_smul, Matrix.smul_mul]
        ext r s
        obtain ⟨⟨rb, rp2⟩, rfl⟩ := finProdFinEquiv.surjective r
        obtain ⟨⟨sb, sp2⟩, rfl⟩ := finProdFinEquiv.surjective s
        obtain ⟨⟨r2a, r2b⟩, rfl⟩ := finProdFinEquiv.surjective rp2
        obtain ⟨⟨s2a, s2b⟩, rfl⟩ := finProdFinEquiv.surjective sp2
        simp only [cqBlockMat, Matrix.of_apply, Equiv.symm_apply_apply]
        -- Helper for `V * M * Vᴴ`:
        have hV_eval : ∀ M : Matrix (Fin ((d + 1) * d₂')) (Fin ((d + 1) * d₂')) ℂ,
            (V * M * Vᴴ) (finProdFinEquiv (rb, finProdFinEquiv (r2a, r2b)))
              (finProdFinEquiv (sb, finProdFinEquiv (s2a, s2b))) =
              (if rb = 0 then
                if sb = 0 then M (finProdFinEquiv (r2a.castSucc, r2b)) (finProdFinEquiv (s2a.castSucc, s2b))
                else if s2a.1 = 0 then M (finProdFinEquiv (r2a.castSucc, r2b)) (finProdFinEquiv (Fin.last d, s2b))
                else 0
              else if r2a.1 = 0 then
                if sb = 0 then M (finProdFinEquiv (Fin.last d, r2b)) (finProdFinEquiv (s2a.castSucc, s2b))
                else if s2a.1 = 0 then M (finProdFinEquiv (Fin.last d, r2b)) (finProdFinEquiv (Fin.last d, s2b))
                else 0
              else 0) := fun M => by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V, Matrix.of_apply, Equiv.symm_apply_apply]
          by_cases hr0 : rb = 0
          · simp only [hr0, ↓reduceIte]
            have hinner : ∀ u : Fin ((d + 1) * d₂'),
                (∑ v : Fin ((d + 1) * d₂'),
                  (if (finProdFinEquiv.symm v).1.1 = r2a.1 ∧ (finProdFinEquiv.symm v).2 = r2b then (1 : ℂ) else 0) * M v u) =
                M (finProdFinEquiv (r2a.castSucc, r2b)) u := fun u => by
              rw [Finset.sum_eq_single (finProdFinEquiv (r2a.castSucc, r2b))
                (fun v _ hv => by
                  have hne : ¬ ((finProdFinEquiv.symm v).1.1 = r2a.1 ∧ (finProdFinEquiv.symm v).2 = r2b) :=
                    fun ⟨ha, hb⟩ => hv (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb))
                  rw [if_neg hne]; simp)
                (fun h => absurd (Finset.mem_univ _) h)]
              simp only [Equiv.symm_apply_apply, Fin.val_castSucc, and_self, ↓reduceIte, one_mul]
            simp_rw [hinner]
            by_cases hs0 : sb = 0
            · simp only [hs0, ↓reduceIte]
              rw [Finset.sum_eq_single (finProdFinEquiv (s2a.castSucc, s2b))
                (fun u _ hu => by
                  have hne : ¬ ((finProdFinEquiv.symm u).1.1 = s2a.1 ∧ (finProdFinEquiv.symm u).2 = s2b) :=
                    fun ⟨ha, hb⟩ => hu (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb))
                  rw [if_neg hne]; simp)
                (fun h => absurd (Finset.mem_univ _) h)]
              simp only [Equiv.symm_apply_apply, Fin.val_castSucc, and_self, ↓reduceIte, star_one, mul_one]
            · simp only [hs0, ↓reduceIte]
              by_cases hs20 : s2a.1 = 0
              · simp only [hs20, true_and, ↓reduceIte]
                rw [Finset.sum_eq_single (finProdFinEquiv (Fin.last d, s2b))
                  (fun u _ hu => by
                    have hne : ¬ ((finProdFinEquiv.symm u).1.1 = d ∧ (finProdFinEquiv.symm u).2 = s2b) :=
                      fun ⟨ha, hb⟩ => hu (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb))
                    rw [if_neg hne]; simp)
                  (fun h => absurd (Finset.mem_univ _) h)]
                simp only [Equiv.symm_apply_apply, Fin.val_last, and_self, ↓reduceIte, star_one, mul_one]
              · simp only [hs20, false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
          · simp only [hr0, ↓reduceIte]
            by_cases hr20 : r2a.1 = 0
            · simp only [hr20, true_and, ↓reduceIte]
              have hinner : ∀ u : Fin ((d + 1) * d₂'),
                  (∑ v : Fin ((d + 1) * d₂'),
                    (if (finProdFinEquiv.symm v).1.1 = d ∧ (finProdFinEquiv.symm v).2 = r2b then (1 : ℂ) else 0) * M v u) =
                  M (finProdFinEquiv (Fin.last d, r2b)) u := fun u => by
                rw [Finset.sum_eq_single (finProdFinEquiv (Fin.last d, r2b))
                  (fun v _ hv => by
                    have hne : ¬ ((finProdFinEquiv.symm v).1.1 = d ∧ (finProdFinEquiv.symm v).2 = r2b) :=
                      fun ⟨ha, hb⟩ => hv (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb))
                    rw [if_neg hne]; simp)
                  (fun h => absurd (Finset.mem_univ _) h)]
                simp only [Equiv.symm_apply_apply, Fin.val_last, and_self, ↓reduceIte, one_mul]
              simp_rw [hinner]
              by_cases hs0 : sb = 0
              · simp only [hs0, ↓reduceIte]
                rw [Finset.sum_eq_single (finProdFinEquiv (s2a.castSucc, s2b))
                  (fun u _ hu => by
                    have hne : ¬ ((finProdFinEquiv.symm u).1.1 = s2a.1 ∧ (finProdFinEquiv.symm u).2 = s2b) :=
                      fun ⟨ha, hb⟩ => hu (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb))
                    rw [if_neg hne]; simp)
                  (fun h => absurd (Finset.mem_univ _) h)]
                simp only [Equiv.symm_apply_apply, Fin.val_castSucc, and_self, ↓reduceIte, star_one, mul_one]
              · simp only [hs0, ↓reduceIte]
                by_cases hs20 : s2a.1 = 0
                · simp only [hs20, true_and, ↓reduceIte]
                  rw [Finset.sum_eq_single (finProdFinEquiv (Fin.last d, s2b))
                    (fun u _ hu => by
                      have hne : ¬ ((finProdFinEquiv.symm u).1.1 = d ∧ (finProdFinEquiv.symm u).2 = s2b) :=
                        fun ⟨ha, hb⟩ => hu (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext (Fin.ext ha) hb))
                      rw [if_neg hne]; simp)
                    (fun h => absurd (Finset.mem_univ _) h)]
                  simp only [Equiv.symm_apply_apply, Fin.val_last, and_self, ↓reduceIte, star_one, mul_one]
                · simp only [hs20, false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
            · simp only [hr20, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        rw [hV_eval]
        have hW0_eval : ∀ Y : Matrix (Fin d₂') (Fin d₂') ℂ,
            (W0 * Y * W0ᴴ) (finProdFinEquiv (r2a, r2b)) (finProdFinEquiv (s2a, s2b)) =
              if r2a.1 = 0 ∧ s2a.1 = 0 then Y r2b s2b else 0 := fun Y => by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W0, Matrix.of_apply, Equiv.symm_apply_apply]
          by_cases hr20 : r2a.1 = 0
          · simp only [hr20, true_and]
            have h1 : ∀ u : Fin d₂', (∑ v : Fin d₂', (if r2b = v then (1 : ℂ) else 0) * Y v u) = Y r2b u := fun u => by
              rw [Finset.sum_eq_single r2b (fun v _ hv => by simp [Ne.symm hv]) (fun h => absurd (Finset.mem_univ _) h)]
              simp
            simp_rw [h1]
            by_cases hs20 : s2a.1 = 0
            · simp only [hs20, true_and, ↓reduceIte]
              rw [Finset.sum_eq_single s2b (fun u _ hu => by simp [Ne.symm hu]) (fun h => absurd (Finset.mem_univ _) h)]
              simp
            · simp only [hs20, false_and, ↓reduceIte, star_zero, mul_zero, Finset.sum_const_zero]
          · simp only [hr20, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        rcases fin2_cases rb with rfl | rfl <;>
          rcases fin2_cases sb with rfl | rfl
        · simp only [↓reduceIte, kronMat_finProdFinEquiv, quantumErasureChannel_applyMat,
            Fin.val_castSucc, r2a.2, s2a.2, ↓reduceDIte, Matrix.cons_val_zero]; ring
        · simp only [h10, h01, ↓reduceIte]
          split_ifs <;> simp [kronMat_finProdFinEquiv, quantumErasureChannel_applyMat, r2a.2, Fin.val_last]
        · simp only [h10, h01, ↓reduceIte]
          split_ifs <;> simp [kronMat_finProdFinEquiv, quantumErasureChannel_applyMat, s2a.2.ne, Fin.val_last]
        · simp only [h10, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero,
            Matrix.head_cons, Matrix.smul_apply, smul_eq_mul, hW0_eval]
          by_cases hr20 : r2a.1 = 0
          · by_cases hs20 : s2a.1 = 0
            · simp only [hr20, hs20, and_self, ↓reduceIte, kronMat_finProdFinEquiv,
                quantumErasureChannel_applyMat, Fin.val_last, lt_irrefl, ↓reduceDIte]; ring
            · simp [hr20, hs20]
          · simp [hr20]
      -- Linearly extend from `kronMat` to arbitrary `X`:
      have hlin_sum : ∀ {m₁ m₂ : ℕ} (Φ : QuantumChannel m₁ m₂) {ι : Type} (s : Finset ι)
          (f : ι → Matrix (Fin m₁) (Fin m₁) ℂ),
          Φ.applyMat (∑ i ∈ s, f i) = ∑ i ∈ s, Φ.applyMat (f i) := by
        intro m₁ m₂ Φ ι s f; unfold QuantumChannel.applyMat; simp_rw [Matrix.mul_sum, Matrix.sum_mul]; exact Finset.sum_comm
      have hlin_smul : ∀ {m₁ m₂ : ℕ} (Φ : QuantumChannel m₁ m₂) (a : ℂ) (M : Matrix (Fin m₁) (Fin m₁) ℂ),
          Φ.applyMat (a • M) = a • Φ.applyMat M := by
        intro m₁ m₂ Φ a M; unfold QuantumChannel.applyMat; simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      have htrA_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin (d * d₂)) (Fin (d * d₂)) ℂ),
          partialTraceA (dA := d) (dB := d₂) (∑ i ∈ s, f i) = ∑ i ∈ s, partialTraceA (dA := d) (dB := d₂) (f i) := by
        intro ι s f; ext i j; simp [partialTraceA, Matrix.sum_apply]; exact Finset.sum_comm
      have htrA_smul : ∀ (a : ℂ) (M : Matrix (Fin (d * d₂)) (Fin (d * d₂)) ℂ),
          partialTraceA (dA := d) (dB := d₂) (a • M) = a • partialTraceA (dA := d) (dB := d₂) M := by
        intro a M; ext i j; simp [partialTraceA, Finset.mul_sum]
      have hcq_sum : ∀ {ι : Type} (s : Finset ι) (f g : ι → Matrix (Fin (d * d₂')) (Fin (d * d₂')) ℂ),
          cqBlockMat ![1 - e, e] ![∑ i ∈ s, f i, ∑ i ∈ s, g i] =
            ∑ i ∈ s, cqBlockMat ![1 - e, e] ![f i, g i] := by
        intro ι s f g; ext r s'
        obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
        obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s'
        simp only [cqBlockMat, Matrix.of_apply, Matrix.sum_apply, Equiv.symm_apply_apply]
        by_cases h : r₁ = s₁
        · subst h
          rcases fin2_cases r₁ with rfl | rfl <;> simp [Matrix.sum_apply, Finset.mul_sum]
        · simp [h]
      have hcq_smul : ∀ (a : ℂ) (M₁ M₂ : Matrix (Fin (d * d₂')) (Fin (d * d₂')) ℂ),
          cqBlockMat ![1 - e, e] ![a • M₁, a • M₂] = a • cqBlockMat ![1 - e, e] ![M₁, M₂] := by
        intro a M₁ M₂; ext r s'
        obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
        obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s'
        simp only [cqBlockMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
        by_cases h : r₁ = s₁
        · subst h
          rcases fin2_cases r₁ with rfl | rfl <;> simp <;> ring
        · simp [h]
      conv_lhs => rw [hbasis]
      conv_rhs => rw [hbasis]
      rw [hlin_sum, hlin_sum, htrA_sum, hlin_sum, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.sum_mul, hcq_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hlin_sum, hlin_sum, htrA_sum, hlin_sum, Matrix.mul_sum, Matrix.sum_mul,
        Matrix.mul_sum, Matrix.sum_mul, hcq_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hlin_smul, hlin_smul, htrA_smul, hlin_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hcq_smul]
      exact congrArg (X r s • ·) (hkron _ _)
    have hfun : (fun b : Fin 2 => (![applyDensity (channelTensor (idQuantumChannel d) N) ω,
        lift0 (applyDensity N (mkTrA ω))] b).mat) =
        ![(channelTensor (idQuantumChannel d) N).applyMat ω.mat,
          W0 * N.applyMat (partialTraceA (dA := d) (dB := d₂) ω.mat) * W0ᴴ] := by
      funext b; rcases fin2_cases b with hb | hb <;> simp [hb, applyDensity, lift0, mkTrA]
    rw [hfun]
    exact hmat_eq ω.mat
  -- Now apply `umegakiD_isometry_eq` + `umegakiD_block_diag_eq`:
  let mkBlock : DensityMatrix (d * d₂) → DensityMatrix (2 * (d * d₂')) := fun ω =>
    let Y := applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) ω
    { mat := V * Y.mat * Vᴴ
      posSemidef := by
        simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj Y.posSemidef Vᴴ
      trace_one := by
        calc (V * Y.mat * Vᴴ).trace
            = (Vᴴ * (V * Y.mat)).trace := Matrix.trace_mul_comm _ _
          _ = ((Vᴴ * V) * Y.mat).trace := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [hV_iso, Matrix.one_mul, Y.trace_one] }
  have hD_iso := umegakiD_isometry_eq V hV_iso
    (applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) ρ)
    (applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) σ)
    (mkBlock ρ) (mkBlock σ) rfl rfl
  have hD_block := umegakiRelEntropy.block_diag_eq ![1 - e, e] ![1 - e, e]
    ![applyDensity (channelTensor (idQuantumChannel d) N) ρ, lift0 (applyDensity N (mkTrA ρ))]
    ![applyDensity (channelTensor (idQuantumChannel d) N) σ, lift0 (applyDensity N (mkTrA σ))]
    (mkBlock ρ) (mkBlock σ) (hV_conj ρ) (hV_conj σ)
  have hkl0 : klDivENN ![1 - e, e] ![1 - e, e] = 0 := by
    unfold klDivENN
    have hno : ¬ ∃ b : Fin 2, 0 < ![1 - e, e] b ∧ ![1 - e, e] b ≤ 0 := by
      rintro ⟨b, h1, h2⟩; linarith
    rw [if_neg hno, Fin.sum_univ_two]
    have ht : ∀ x : ℝ, (if 0 < x then x * Real.log (x / x) else 0) = 0 := fun x => by
      split_ifs with hx
      · rw [div_self hx.ne', Real.log_one, mul_zero]
      · rfl
    simp [ht]
  have hD_lift : umegakiRelEntropy.D (lift0 (applyDensity N (mkTrA ρ))) (lift0 (applyDensity N (mkTrA σ))) =
      umegakiRelEntropy.D (applyDensity N (mkTrA ρ)) (applyDensity N (mkTrA σ)) :=
    umegakiD_isometry_eq W0 hW0_iso (applyDensity N (mkTrA ρ)) (applyDensity N (mkTrA σ))
      (lift0 (applyDensity N (mkTrA ρ))) (lift0 (applyDensity N (mkTrA σ))) rfl rfl
  have hD_eq : umegakiRelEntropy.D
        (applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) ρ)
        (applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) σ) =
      ENNReal.ofReal (1 - e) * umegakiRelEntropy.D
        (applyDensity (channelTensor (idQuantumChannel d) N) ρ)
        (applyDensity (channelTensor (idQuantumChannel d) N) σ) +
      ENNReal.ofReal e * umegakiRelEntropy.D (applyDensity N (mkTrA ρ)) (applyDensity N (mkTrA σ)) := by
    change umegakiD _ _ = _
    rw [← hD_iso]
    change umegakiRelEntropy.D (mkBlock ρ) (mkBlock σ) = _
    rw [hD_block, hkl0, zero_add, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.cases_zero,
      Fin.cases_succ, hD_lift]
  have h1_fin : umegakiRelEntropy.D (applyDensity (channelTensor (idQuantumChannel d) N) ρ)
      (applyDensity (channelTensor (idQuantumChannel d) N) σ) < ⊤ :=
    lt_of_le_of_lt (umegakiRelEntropy.dpi _ ρ σ) hfin
  have hTrA_le : umegakiRelEntropy.D (mkTrA ρ) (mkTrA σ) ≤ umegakiRelEntropy.D ρ σ :=
    partialTraceA_dpi ρ σ (mkTrA ρ) (mkTrA σ) rfl rfl
  have hTrA_fin : umegakiRelEntropy.D (mkTrA ρ) (mkTrA σ) < ⊤ := lt_of_le_of_lt hTrA_le hfin
  have h2_fin : umegakiRelEntropy.D (applyDensity N (mkTrA ρ)) (applyDensity N (mkTrA σ)) < ⊤ :=
    lt_of_le_of_lt (umegakiRelEntropy.dpi N (mkTrA ρ) (mkTrA σ)) hTrA_fin
  have hreal : (umegakiRelEntropy.D
        (applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) ρ)
        (applyDensity (channelTensor (quantumErasureChannel d e he0 he1) N) σ)).toReal =
      (1 - e) * (umegakiRelEntropy.D
        (applyDensity (channelTensor (idQuantumChannel d) N) ρ)
        (applyDensity (channelTensor (idQuantumChannel d) N) σ)).toReal +
      e * (umegakiRelEntropy.D (applyDensity N (mkTrA ρ)) (applyDensity N (mkTrA σ))).toReal := by
    rw [hD_eq, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1_fin.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2_fin.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr he1), ENNReal.toReal_ofReal he0]
  have hden_pos : 0 < (umegakiRelEntropy.D ρ σ).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [div_le_iff₀ hden_pos, hreal]
  have hle1 : (umegakiRelEntropy.D (applyDensity (channelTensor (idQuantumChannel d) N) ρ)
      (applyDensity (channelTensor (idQuantumChannel d) N) σ)).toReal ≤ (umegakiRelEntropy.D ρ σ).toReal :=
    ENNReal.toReal_mono hfin.ne (umegakiRelEntropy.dpi _ ρ σ)
  have hηN_nn : 0 ≤ etaD umegakiRelEntropy N := by
    obtain ⟨r₀, ρ₀, σ₀, hpos₀, hfin₀, rfl⟩ := etaD_set_nonempty hd₂ N
    exact le_trans (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (le_csSup (etaD_bddAbove umegakiRelEntropy N) ⟨ρ₀, σ₀, hpos₀, hfin₀, rfl⟩)
  have hle2 : (umegakiRelEntropy.D (applyDensity N (mkTrA ρ)) (applyDensity N (mkTrA σ))).toReal ≤
      etaD umegakiRelEntropy N * (umegakiRelEntropy.D ρ σ).toReal := by
    calc (umegakiRelEntropy.D (applyDensity N (mkTrA ρ)) (applyDensity N (mkTrA σ))).toReal
        ≤ etaD umegakiRelEntropy N * (umegakiRelEntropy.D (mkTrA ρ) (mkTrA σ)).toReal :=
          etaD_apply_le umegakiRelEntropy N (mkTrA ρ) (mkTrA σ) hTrA_fin
      _ ≤ etaD umegakiRelEntropy N * (umegakiRelEntropy.D ρ σ).toReal :=
          mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin.ne hTrA_le) hηN_nn
  nlinarith [mul_le_mul_of_nonneg_left hle1 (sub_nonneg.mpr he1),
    mul_le_mul_of_nonneg_left hle2 he0]

/-! ### 3. Unconditional Lower Bounds for Both `E_e ⊗ N` and `BEC_e ⊗ N` -/

/-- Shared lower-bound proof for any erasure-like channel `E : QuantumChannel d (d + 1)` (`d ≥ 2`)
that acts on diagonal qubit inputs `p |0⟩⟨0| + (1-p) |1⟩⟨1|` by sending `|0⟩⟨0| ↦ (1-e)|0⟩⟨0| + e|d⟩⟨d|`
and `|1⟩⟨1| ↦ (1-e)|1⟩⟨1| + e|d⟩⟨d|`. -/
private theorem erasure_like_product_lower {d d₂ d₂' : ℕ} (hd : 2 ≤ d) (hd₂ : 2 ≤ d₂)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1)
    (E : QuantumChannel d (d + 1)) (N : QuantumChannel d₂ d₂')
    (hE_0 : E.applyMat (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) =
      ((1 - e : ℝ) : ℂ) • Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
      (e : ℂ) • Matrix.single (Fin.last d) (Fin.last d) 1)
    (hE_1 : E.applyMat (Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1) =
      ((1 - e : ℝ) : ℂ) • Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 +
      (e : ℂ) • Matrix.single (Fin.last d) (Fin.last d) 1) :
    1 - e + e * commutingEtaD umegakiRelEntropy N ≤
      etaD umegakiRelEntropy (channelTensor E N) := by
  rw [quantum_output_binary_reduction hd₂ N]
  -- Embed `3 * d₂'` isometrically into `(d + 1) * d₂'` via blocks `0 ↦ 0`, `1 ↦ 1`, `2 ↦ d`:
  let idxMap : Fin 3 → Fin (d + 1) := ![⟨0, by omega⟩, ⟨1, by omega⟩, Fin.last d]
  have hidx_inj : Function.Injective idxMap := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [idxMap, Fin.ext_iff] at hab ⊢ <;> omega
  let W : Matrix (Fin ((d + 1) * d₂')) (Fin (3 * d₂')) ℂ :=
    Matrix.of fun r s =>
      let rp := finProdFinEquiv.symm r
      let sp := finProdFinEquiv.symm s
      if rp.1 = idxMap sp.1 ∧ rp.2 = sp.2 then 1 else 0
  have hW_iso : Wᴴ * W = 1 := by
    ext s₁ s₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
    set p₁ := finProdFinEquiv.symm s₁
    set p₂ := finProdFinEquiv.symm s₂
    rw [Finset.sum_eq_single (finProdFinEquiv (idxMap p₁.1, p₁.2))
      (fun r _ hr => by
        have hne : ¬ ((finProdFinEquiv.symm r).1 = idxMap p₁.1 ∧ (finProdFinEquiv.symm r).2 = p₁.2) :=
          fun ⟨ha, hb⟩ => hr (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext ha hb))
        rw [if_neg hne]; simp)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Equiv.symm_apply_apply, and_self, ↓reduceIte, star_one, one_mul]
    by_cases hs : s₁ = s₂
    · subst hs; simp [p₁, p₂]
    · have hne : ¬ (idxMap p₁.1 = idxMap p₂.1 ∧ p₁.2 = p₂.2) := fun ⟨ha, hb⟩ =>
        hs (finProdFinEquiv.symm.injective (Prod.ext (hidx_inj ha) hb))
      rw [if_neg hne, if_neg hs]
  -- Embed `2` isometrically into `d * d₂` for a pair of pure states `|0⟩⊗|φ₀⟩, |1⟩⊗|φ₁⟩`:
  have hpoint : ∀ (φ₀ φ₁ : Fin d₂ → ℂ) (hφ₀ : ∑ i, ‖φ₀ i‖ ^ 2 = 1) (hφ₁ : ∑ i, ‖φ₁ i‖ ^ 2 = 1)
      (horth : star φ₀ ⬝ᵥ φ₁ = 0)
      (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) (hne : p ≠ q),
      1 - e + e * ((umegakiRelEntropy.D
        (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
        (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le))).toReal / bernKl p q) ≤
      etaD umegakiRelEntropy (channelTensor E N) := by
    intro φ₀ φ₁ hφ₀ hφ₁ horth p q hp0 hp1 hq0 hq1 hne
    let A := applyDensity N (pureState φ₀ hφ₀)
    let B := applyDensity N (pureState φ₁ hφ₁)
    let V0 : Matrix (Fin (d * d₂)) (Fin 2) ℂ :=
      Matrix.of fun r b =>
        let rp := finProdFinEquiv.symm r
        if b = 0 then (if rp.1.1 = 0 then φ₀ rp.2 else 0)
        else (if rp.1.1 = 1 then φ₁ rp.2 else 0)
    have hV0_iso : V0ᴴ * V0 = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, V0, Matrix.of_apply, Matrix.one_apply]
      rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin d × Fin d₂ =>
        star (if a = 0 then if q.1.1 = 0 then φ₀ q.2 else 0 else if q.1.1 = 1 then φ₁ q.2 else 0) *
        (if b = 0 then if q.1.1 = 0 then φ₀ q.2 else 0 else if q.1.1 = 1 then φ₁ q.2 else 0))
        (fun _ => rfl), Fintype.sum_prod_type]
      rcases fin2_cases a with ha | ha <;>
        rcases fin2_cases b with hb | hb <;>
        subst ha <;> subst hb
      · simp only [↓reduceIte]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d) (fun i _ hi => Finset.sum_eq_zero fun j _ => by
          have : i.1 ≠ 0 := fun h => hi (Fin.ext h)
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hφ₀, Complex.ofReal_one]
      · simp only [Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1] <;> omega
      · simp only [Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
          by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [h0, h1] <;> omega
      · simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d) (fun i _ hi => Finset.sum_eq_zero fun j _ => by
          have : i.1 ≠ 1 := fun h => hi (Fin.ext h)
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hφ₁]
    let mkIn : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → DensityMatrix (d * d₂) := fun t ht0 ht1 =>
      let D2 : DensityMatrix 2 :=
        { mat := diagProbMat ![t, 1 - t]
          posSemidef := Matrix.PosSemidef.diagonal fun b => by
            fin_cases b <;> exact Complex.zero_le_real.mpr (by simp; linarith)
          trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
      { mat := V0 * D2.mat * V0ᴴ
        posSemidef := by simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj D2.posSemidef V0ᴴ
        trace_one := by
          calc (V0 * D2.mat * V0ᴴ).trace = (V0ᴴ * (V0 * D2.mat)).trace := Matrix.trace_mul_comm _ _
            _ = ((V0ᴴ * V0) * D2.mat).trace := by rw [Matrix.mul_assoc]
            _ = 1 := by rw [hV0_iso, Matrix.one_mul, D2.trace_one] }
    have hmkIn_kron : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        (mkIn t ht0 ht1).mat =
          (t : ℂ) • kronMat (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) (pureState φ₀ hφ₀).mat +
          ((1 - t : ℝ) : ℂ) • kronMat (Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1) (pureState φ₁ hφ₁).mat := by
      intro t ht0 ht1
      ext r s
      obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
      simp only [mkIn, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, V0,
        diagProbMat, Matrix.diagonal_apply, Matrix.of_apply, Equiv.symm_apply_apply,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronMat_finProdFinEquiv,
        Matrix.single_apply, pureState]
      simp only [↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero,
        mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      by_cases hr0 : r₁.1 = 0 <;> by_cases hs0 : s₁.1 = 0 <;>
        by_cases hr1 : r₁.1 = 1 <;> by_cases hs1 : s₁.1 = 1 <;>
        simp [hr0, hs0, hr1, hs1, Fin.ext_iff, eq_comm] <;> try omega
      · ring
      · ring
    -- Input divergence is `bernKl p q`:
    let ρIn := mkIn p hp0.le hp1.le
    let σIn := mkIn q hq0.le hq1.le
    have hbk_pos : 0 < bernKl p q := bernKl_pos hp0.le hp1.le hq0 hq1 hne
    have hD_in : umegakiRelEntropy.D ρIn σIn = ENNReal.ofReal (bernKl p q) := by
      let ρ2 : DensityMatrix 2 :=
        { mat := diagProbMat ![p, 1 - p]
          posSemidef := Matrix.PosSemidef.diagonal fun b => by
            fin_cases b <;> exact Complex.zero_le_real.mpr (by simp; linarith)
          trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
      let σ2 : DensityMatrix 2 :=
        { mat := diagProbMat ![q, 1 - q]
          posSemidef := Matrix.PosSemidef.diagonal fun b => by
            fin_cases b <;> exact Complex.zero_le_real.mpr (by simp; linarith)
          trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
      have h1 := umegakiD_isometry_eq V0 hV0_iso ρ2 σ2 ρIn σIn rfl rfl
      change umegakiD ρIn σIn = _
      rw [h1]
      change umegakiRelEntropy.D ρ2 σ2 = _
      rw [umegakiRelEntropy.diag_eq_kl _ _ ρ2 σ2 rfl rfl]
      unfold klDivENN bernKl
      have hno : ¬ ∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0 := by
        rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
      rw [if_neg hno, Fin.sum_univ_two]; rfl
    -- Output `(E ⊗ N)(mkIn t)` equals `W * cqBlockMat ![(1-e)t, (1-e)(1-t), e] ![A, B, mix t A B] * Wᴴ`:
    have hout_eq : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        (applyDensity (channelTensor E N) (mkIn t ht0 ht1)).mat =
          W * cqBlockMat ![(1 - e) * t, (1 - e) * (1 - t), e]
            (fun b : Fin 3 => (![A, B, mixDensity t ht0 ht1 A B] b).mat) * Wᴴ := by
      intro t ht0 ht1
      change (channelTensor E N).applyMat (mkIn t ht0 ht1).mat = _
      rw [hmkIn_kron t ht0 ht1]
      have hlin_add : ∀ M₁ M₂, (channelTensor E N).applyMat (M₁ + M₂) =
          (channelTensor E N).applyMat M₁ + (channelTensor E N).applyMat M₂ := fun M₁ M₂ => by
        unfold QuantumChannel.applyMat; simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      have hlin_smul : ∀ (a : ℂ) M, (channelTensor E N).applyMat (a • M) =
          a • (channelTensor E N).applyMat M := fun a M => by
        unfold QuantumChannel.applyMat; simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
      rw [hlin_add, hlin_smul, hlin_smul, channelTensor_applyMat_kron, channelTensor_applyMat_kron, hE_0, hE_1]
      ext r s
      obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
      -- Evaluate RHS `W * cqBlockMat * Wᴴ`:
      have hW_rhs : ∀ (wt : Fin 3 → ℝ) (bl : Fin 3 → Matrix (Fin d₂') (Fin d₂') ℂ),
          (W * cqBlockMat wt bl * Wᴴ) (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv (s₁, s₂)) =
            if r₁.1 = 0 ∧ s₁.1 = 0 then (wt 0 : ℂ) * bl 0 r₂ s₂
            else if r₁.1 = 1 ∧ s₁.1 = 1 then (wt 1 : ℂ) * bl 1 r₂ s₂
            else if r₁.1 = d ∧ s₁.1 = d then (wt 2 : ℂ) * bl 2 r₂ s₂
            else 0 := fun wt bl => by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, cqBlockMat,
          Equiv.symm_apply_apply]
        rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin 3 × Fin d₂' =>
          (∑ v : Fin (3 * d₂'),
            (if r₁ = idxMap (finProdFinEquiv.symm v).1 ∧ r₂ = (finProdFinEquiv.symm v).2 then (1 : ℂ) else 0) *
            (if (finProdFinEquiv.symm v).1 = q.1 then (wt (finProdFinEquiv.symm v).1 : ℂ) * bl (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 q.2 else 0)) *
          star (if s₁ = idxMap q.1 ∧ s₂ = q.2 then 1 else 0)) (fun _ => rfl),
          Fintype.sum_prod_type]
        have hinner : ∀ k : Fin 3,
            (∑ c : Fin d₂',
              (∑ v : Fin (3 * d₂'),
                (if r₁ = idxMap (finProdFinEquiv.symm v).1 ∧ r₂ = (finProdFinEquiv.symm v).2 then (1 : ℂ) else 0) *
                (if (finProdFinEquiv.symm v).1 = k then (wt (finProdFinEquiv.symm v).1 : ℂ) * bl (finProdFinEquiv.symm v).1 (finProdFinEquiv.symm v).2 c else 0)) *
              star (if s₁ = idxMap k ∧ s₂ = c then 1 else 0)) =
            if r₁ = idxMap k ∧ s₁ = idxMap k then (wt k : ℂ) * bl k r₂ s₂ else 0 := fun k => by
          rw [Finset.sum_eq_single s₂ (fun c _ hc => by simp [Ne.symm hc]) (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single (finProdFinEquiv (k, r₂))
            (fun v _ hv => by
              by_cases hk : (finProdFinEquiv.symm v).1 = k
              · have hc : (finProdFinEquiv.symm v).2 ≠ r₂ := fun hc =>
                  hv (finProdFinEquiv.symm.injective (by rw [Equiv.symm_apply_apply]; exact Prod.ext hk hc))
                have hne : ¬ (r₁ = idxMap (finProdFinEquiv.symm v).1 ∧ r₂ = (finProdFinEquiv.symm v).2) :=
                  fun ⟨_, h⟩ => hc h.symm
                rw [if_neg hne]; simp
              · rw [if_neg hk]; simp)
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [Equiv.symm_apply_apply, and_true, ↓reduceIte]
          by_cases hrk : r₁ = idxMap k <;> by_cases hsk : s₁ = idxMap k <;> simp [hrk, hsk]
        simp_rw [hinner, Fin.sum_univ_three]
        simp only [idxMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Fin.ext_iff, Fin.val_last]
        have h0d : 0 ≠ d := by omega
        have h1d : 1 ≠ d := by omega
        by_cases h0 : r₁.1 = 0 ∧ s₁.1 = 0
        · have h1 : ¬ (r₁.1 = 1 ∧ s₁.1 = 1) := by omega
          have h2 : ¬ (r₁.1 = d ∧ s₁.1 = d) := by omega
          simp [h0, h1, h2, h0d, h1d]
        · by_cases h1 : r₁.1 = 1 ∧ s₁.1 = 1
          · have h2 : ¬ (r₁.1 = d ∧ s₁.1 = d) := by omega
            simp [h0, h1, h2, h0d, h1d]
          · by_cases h2 : r₁.1 = d ∧ s₁.1 = d
            · simp [h0, h1, h2, h0d, h1d, Ne.symm h0d, Ne.symm h1d]
            · simp [h0, h1, h2]
      rw [hW_rhs]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kronMat_finProdFinEquiv,
        Matrix.single_apply, Fin.ext_iff, Fin.val_last]
      have h0d : 0 ≠ d := by omega
      have h1d : 1 ≠ d := by omega
      by_cases h0 : r₁.1 = 0 ∧ s₁.1 = 0
      · have h1 : ¬ (r₁.1 = 1 ∧ s₁.1 = 1) := by omega
        have h2 : ¬ (r₁.1 = d ∧ s₁.1 = d) := by omega
        simp [h0, h1, h2, h0d, h1d, Ne.symm h0d, Ne.symm h1d, A, applyDensity]; push_cast; ring
      · by_cases h1 : r₁.1 = 1 ∧ s₁.1 = 1
        · have h2 : ¬ (r₁.1 = d ∧ s₁.1 = d) := by omega
          simp [h0, h1, h2, h0d, h1d, Ne.symm h0d, Ne.symm h1d, B, applyDensity]; push_cast; ring
        · by_cases h2 : r₁.1 = d ∧ s₁.1 = d
          · simp [h0, h1, h2, h0d, h1d, Ne.symm h0d, Ne.symm h1d, A, B, applyDensity, mixDensity]; push_cast; ring
          · have h0' : ¬ (0 = r₁.1 ∧ 0 = s₁.1) := by omega
            have h0'' : ¬ (r₁ = 0 ∧ s₁ = 0) := fun ⟨a, b⟩ => h0 ⟨congrArg Fin.val a, congrArg Fin.val b⟩
            have h1' : ¬ (1 = r₁.1 ∧ 1 = s₁.1) := by omega
            have h2' : ¬ (d = r₁.1 ∧ d = s₁.1) := by omega
            simp [h0, h1, h2, h0', h0'', h1', h2']
    -- Now compute output divergence via `umegakiD_isometry_eq` + `umegakiD_block_diag_eq`:
    let mkOutBlock : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → DensityMatrix (3 * d₂') := fun t ht0 ht1 =>
      { mat := cqBlockMat ![(1 - e) * t, (1 - e) * (1 - t), e]
          (fun b : Fin 3 => (![A, B, mixDensity t ht0 ht1 A B] b).mat)
        posSemidef := by
          let M := cqBlockMat ![(1 - e) * t, (1 - e) * (1 - t), e]
            (fun b : Fin 3 => (![A, B, mixDensity t ht0 ht1 A B] b).mat)
          have h := congrArg (fun X => Wᴴ * X * W) (hout_eq t ht0 ht1)
          have hsimp : Wᴴ * (W * M * Wᴴ) * W = M := by
            calc Wᴴ * (W * M * Wᴴ) * W = (Wᴴ * W) * M * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
              _ = M := by rw [hW_iso, Matrix.one_mul, Matrix.mul_one]
          change M.PosSemidef
          rw [← hsimp, ← h]
          exact posSemidef_conj (applyDensity (channelTensor E N) (mkIn t ht0 ht1)).posSemidef W
        trace_one := by
          let M := cqBlockMat ![(1 - e) * t, (1 - e) * (1 - t), e]
            (fun b : Fin 3 => (![A, B, mixDensity t ht0 ht1 A B] b).mat)
          have h := congrArg (fun X => (Wᴴ * X * W).trace) (hout_eq t ht0 ht1)
          have hsimp : Wᴴ * (W * M * Wᴴ) * W = M := by
            calc Wᴴ * (W * M * Wᴴ) * W = (Wᴴ * W) * M * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
              _ = M := by rw [hW_iso, Matrix.one_mul, Matrix.mul_one]
          change M.trace = 1
          rw [← hsimp, ← h]
          have htr : (Wᴴ * (applyDensity (channelTensor E N) (mkIn t ht0 ht1)).mat * W).trace =
              (applyDensity (channelTensor E N) (mkIn t ht0 ht1)).mat.trace := by
            rw [hout_eq t ht0 ht1]
            change (Wᴴ * (W * M * Wᴴ) * W).trace = (W * M * Wᴴ).trace
            calc (Wᴴ * (W * M * Wᴴ) * W).trace
                = (W * (Wᴴ * (W * M * Wᴴ))).trace := Matrix.trace_mul_comm _ _
              _ = ((W * (Wᴴ * W)) * M * Wᴴ).trace := by simp only [Matrix.mul_assoc]
              _ = (W * M * Wᴴ).trace := by rw [hW_iso, Matrix.mul_one]
          rw [htr, (applyDensity _ _).trace_one] }
    have hD_out_iso := umegakiD_isometry_eq W hW_iso
      (mkOutBlock p hp0.le hp1.le) (mkOutBlock q hq0.le hq1.le)
      (applyDensity (channelTensor E N) ρIn) (applyDensity (channelTensor E N) σIn)
      (hout_eq p hp0.le hp1.le) (hout_eq q hq0.le hq1.le)
    have hD_out_block := umegakiRelEntropy.block_diag_eq
      ![(1 - e) * p, (1 - e) * (1 - p), e] ![(1 - e) * q, (1 - e) * (1 - q), e]
      ![A, B, mixDensity p hp0.le hp1.le A B] ![A, B, mixDensity q hq0.le hq1.le A B]
      (mkOutBlock p hp0.le hp1.le) (mkOutBlock q hq0.le hq1.le) rfl rfl
    have hkl3 : klDivENN ![(1 - e) * p, (1 - e) * (1 - p), e] ![(1 - e) * q, (1 - e) * (1 - q), e] =
        ENNReal.ofReal ((1 - e) * bernKl p q) := by
      unfold klDivENN bernKl
      have hno : ¬ ∃ b : Fin 3, 0 < ![(1 - e) * p, (1 - e) * (1 - p), e] b ∧
          ![(1 - e) * q, (1 - e) * (1 - q), e] b ≤ 0 := by
        rintro ⟨b, h1, h2⟩
        fin_cases b
        · simp at h1 h2
          have h1me : 0 < 1 - e := pos_of_mul_pos_left h1 hp0.le
          linarith [mul_pos h1me hq0]
        · simp at h1 h2
          have h1me : 0 < 1 - e := pos_of_mul_pos_left h1 (by linarith)
          linarith [mul_pos h1me (sub_pos.mpr hq1)]
        · simp at h1 h2
          linarith
      rw [if_neg hno]; congr 1
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons]
      have hlast : (if 0 < e then e * Real.log (e / e) else 0) = 0 := by
        split_ifs with he
        · rw [div_self he.ne', Real.log_one, mul_zero]
        · rfl
      rw [hlast, add_zero]
      by_cases h1me : 0 < 1 - e
      · simp only [if_pos (mul_pos h1me hp0), if_pos (mul_pos h1me (sub_pos.mpr hp1)),
          if_pos hp0, if_pos (sub_pos.mpr hp1),
          mul_div_mul_left _ _ h1me.ne']; ring
      · have h0 : 1 - e = 0 := le_antisymm (not_lt.mp h1me) (sub_nonneg.mpr he1)
        simp [h0]
    have hmix_eq : ∀ (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
        mixDensity t ht0 ht1 A B = applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ t ht0 ht1) := fun t ht0 ht1 => by
      refine densityMatrix_ext ?_
      change (t : ℂ) • N.applyMat (pureState φ₀ hφ₀).mat +
          ((1 - t : ℝ) : ℂ) • N.applyMat (pureState φ₁ hφ₁).mat =
        N.applyMat ((t : ℂ) • (pureState φ₀ hφ₀).mat + ((1 - t : ℝ) : ℂ) • (pureState φ₁ hφ₁).mat)
      unfold QuantumChannel.applyMat
      simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum]
    have hD_out_eq : umegakiRelEntropy.D (applyDensity (channelTensor E N) ρIn)
          (applyDensity (channelTensor E N) σIn) =
        ENNReal.ofReal ((1 - e) * bernKl p q) +
        ENNReal.ofReal e * umegakiRelEntropy.D
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le)) := by
      change umegakiD _ _ = _
      rw [hD_out_iso]
      change umegakiRelEntropy.D (mkOutBlock p hp0.le hp1.le) (mkOutBlock q hq0.le hq1.le) = _
      rw [hD_out_block, hkl3, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, (umegakiRelEntropy.eq_zero_iff A A).mpr rfl,
        (umegakiRelEntropy.eq_zero_iff B B).mpr rfl, mul_zero, zero_add, hmix_eq]
    have hmix_fin : umegakiRelEntropy.D
        (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
        (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le)) < ⊤ := by
      have h1 := umegakiRelEntropy.dpi N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le)
        (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le)
      have h2 := umegakiD_binaryPureMix φ₀ φ₁ hφ₀ hφ₁ horth hp0.le hp1.le hq0 hq1
      exact lt_of_le_of_lt h1 (by change umegakiD _ _ < ⊤; rw [h2]; exact ENNReal.ofReal_lt_top)
    have hratio : (umegakiRelEntropy.D (applyDensity (channelTensor E N) ρIn)
          (applyDensity (channelTensor E N) σIn)).toReal / (umegakiRelEntropy.D ρIn σIn).toReal =
        1 - e + e * ((umegakiRelEntropy.D
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ p hp0.le hp1.le))
          (applyDensity N (binaryPureMix φ₀ φ₁ hφ₀ hφ₁ q hq0.le hq1.le))).toReal / bernKl p q) := by
      rw [hD_out_eq, hD_in, ENNReal.toReal_add ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmix_fin.ne),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr he1) hbk_pos.le),
        ENNReal.toReal_ofReal he0, ENNReal.toReal_ofReal hbk_pos.le]
      field_simp [hbk_pos.ne']
    rw [← hratio]
    exact le_csSup (etaD_bddAbove umegakiRelEntropy (channelTensor E N))
      ⟨ρIn, σIn, by rw [hD_in]; exact ENNReal.ofReal_pos.mpr hbk_pos,
        by rw [hD_in]; exact ENNReal.ofReal_lt_top, rfl⟩
  -- Take `sSup` over all binary witnesses:
  by_cases he_zero : e = 0
  · subst he_zero
    have hne := binaryEtaD_set_nonempty hd₂ N
    obtain ⟨r, φ₀, φ₁, hφ₀, hφ₁, horth, p, q, hp0, hp1, hq0, hq1, hne_pq, rfl⟩ := hne
    have h := hpoint φ₀ φ₁ hφ₀ hφ₁ horth p q hp0 hp1 hq0 hq1 hne_pq
    simpa using h
  · have he_pos : 0 < e := lt_of_le_of_ne he0 (Ne.symm he_zero)
    have hle : binaryEtaD N ≤ (etaD umegakiRelEntropy (channelTensor E N) - (1 - e)) / e := by
      refine csSup_le (binaryEtaD_set_nonempty hd₂ N) ?_
      rintro r ⟨φ₀, φ₁, hφ₀, hφ₁, horth, p, q, hp0, hp1, hq0, hq1, hne_pq, rfl⟩
      rw [le_div_iff₀ he_pos]
      linarith [hpoint φ₀ φ₁ hφ₀ hφ₁ horth p q hp0 hp1 hq0 hq1 hne_pq]
    rw [le_div_iff₀ he_pos] at hle
    linarith

/-- **Theorem 1(3) (lower bound for `E_e ⊗ N`):**
`1 - e + e · c(N) ≤ η_D(E_e ⊗ N)` for any `d ≥ 2`, `d₂ ≥ 2`, `e ∈ [0, 1]`, and any channel `N`. -/
theorem erasure_product_lower {d d₂ d₂' : ℕ} (hd : 2 ≤ d) (hd₂ : 2 ≤ d₂)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (N : QuantumChannel d₂ d₂') :
    1 - e + e * commutingEtaD umegakiRelEntropy N ≤
      etaD umegakiRelEntropy (channelTensor (quantumErasureChannel d e he0 he1) N) := by
  refine erasure_like_product_lower hd hd₂ he0 he1 (quantumErasureChannel d e he0 he1) N ?_ ?_
  · ext a b
    rw [quantumErasureChannel_applyMat]
    have htr : (Matrix.single (⟨0, by omega⟩ : Fin d) ⟨0, by omega⟩ (1 : ℂ)).trace = 1 := by
      simp [Matrix.trace, Matrix.single_apply]
    rw [htr]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Fin.ext_iff, Fin.val_last]
    split_ifs <;> simp_all <;> try omega
  · ext a b
    rw [quantumErasureChannel_applyMat]
    have htr : (Matrix.single (⟨1, by omega⟩ : Fin d) ⟨1, by omega⟩ (1 : ℂ)).trace = 1 := by
      simp [Matrix.trace, Matrix.single_apply]
    rw [htr]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, Fin.ext_iff, Fin.val_last]
    split_ifs <;> simp_all <;> try omega

/-- **Theorem 1(3) (lower bound for `BEC_e ⊗ N`):**
`1 - e + e · c(N) ≤ η_D(BEC_e ⊗ N)` for any `d ≥ 2`, `d₂ ≥ 2`, `e ∈ [0, 1]`, and any channel `N`. -/
theorem bec_product_lower {d d₂ d₂' : ℕ} (hd : 2 ≤ d) (hd₂ : 2 ≤ d₂)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (N : QuantumChannel d₂ d₂') :
    1 - e + e * commutingEtaD umegakiRelEntropy N ≤
      etaD umegakiRelEntropy (channelTensor (classicalErasureChannel d e he0 he1) N) := by
  refine erasure_like_product_lower hd hd₂ he0 he1 (classicalErasureChannel d e he0 he1) N ?_ ?_
  · unfold classicalErasureChannel
    rw [embeddedClassicalChannel_applyMat]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)
        (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [classicalErasureMatrix, Fin.ext_iff, Fin.val_last]
      by_cases ha0 : a.1 = 0
      · have had : a.1 ≠ d := by omega
        have h0d : 0 ≠ d := by omega
        simp [ha0, had, h0d, Ne.symm h0d]
      · by_cases had : a.1 = d
        · have h0d : 0 ≠ d := by omega
          simp [ha0, had, h0d, Ne.symm h0d]
        · simp [ha0, had, Ne.symm ha0, Ne.symm had]
    · rw [Matrix.diagonal_apply_ne _ hab]
      have h0 : ¬ ((0 : Fin (d + 1)) = a ∧ (0 : Fin (d + 1)) = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      have hd' : ¬ (Fin.last d = a ∧ Fin.last d = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      simp [h0, hd']
  · unfold classicalErasureChannel
    rw [embeddedClassicalChannel_applyMat]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin d)
        (fun x _ hx => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [classicalErasureMatrix, Fin.ext_iff, Fin.val_last]
      by_cases ha1 : a.1 = 1
      · have had : a.1 ≠ d := by omega
        have h1d : 1 ≠ d := by omega
        simp [ha1, had, h1d, Ne.symm h1d]
      · by_cases had : a.1 = d
        · have h1d : 1 ≠ d := by omega
          simp [ha1, had, h1d, Ne.symm h1d]
        · simp [ha1, had, Ne.symm ha1, Ne.symm had]
    · rw [Matrix.diagonal_apply_ne _ hab]
      have h1 : ¬ ((⟨1, by omega⟩ : Fin (d + 1)) = a ∧ (⟨1, by omega⟩ : Fin (d + 1)) = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      have hd' : ¬ (Fin.last d = a ∧ Fin.last d = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      simp [h1, hd']

/-! ### 4. Exact Equality When `c(N) = η_D(N)` and Depolarizing Channel Instantiation -/

/-- **Theorem 1(3) (exact attainment for `E_e ⊗ N`):**
Whenever `c(N) = η_D(N)`, `η_D(E_e ⊗ N) = 1 - e + e · η_D(N)`. -/
theorem theorem1_erasure_eq_of_commuting {d d₂ d₂' : ℕ} (hd : 2 ≤ d) (hd₂ : 2 ≤ d₂)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (N : QuantumChannel d₂ d₂')
    (heq : commutingEtaD umegakiRelEntropy N = etaD umegakiRelEntropy N) :
    etaD umegakiRelEntropy (channelTensor (quantumErasureChannel d e he0 he1) N) =
      1 - e + e * etaD umegakiRelEntropy N :=
  erasure_product_eq_of_commuting
    (erasure_product_lower hd hd₂ he0 he1 N)
    (erasure_product_upper (by omega) hd₂ he0 he1 N)
    heq

/-- **Theorem 1(3) (exact attainment for `BEC_e ⊗ N`):**
Whenever `c(N) = η_D(N)`, `η_D(BEC_e ⊗ N) = 1 - e + e · η_D(N)`. -/
theorem theorem1_bec_eq_of_commuting {d d₂ d₂' : ℕ} (hd : 2 ≤ d) (hd₂ : 2 ≤ d₂)
    {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (N : QuantumChannel d₂ d₂')
    (heq : commutingEtaD umegakiRelEntropy N = etaD umegakiRelEntropy N) :
    etaD umegakiRelEntropy (channelTensor (classicalErasureChannel d e he0 he1) N) =
      1 - e + e * etaD umegakiRelEntropy N :=
  erasure_product_eq_of_commuting
    (bec_product_lower hd hd₂ he0 he1 N)
    (bec_product_upper hd hd₂ he0 he1 N)
    heq

/-- Qubit depolarizing channel `D_p(ρ) = (1 - p) ρ + p (I / 2)` for `p ∈ [0, 1]`,
realized via `depolarizingChannel (3 * p / 4)` from `InfoTheory.Bridge.Quantum`. -/
def qubitDepolarizingChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : QuantumChannel 2 2 :=
  depolarizingChannel (3 * p / 4) (by linarith) (by linarith)

lemma qubitDepolarizingChannel_applyMat (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : DensityMatrix 2) :
    (qubitDepolarizingChannel p hp0 hp1).applyMat ρ.mat =
      ((1 - p : ℝ) : ℂ) • ρ.mat + ((p / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := depolarizingChannel_isDepolarizing (3 * p / 4) (by linarith) (by linarith) ρ.mat
  change (qubitDepolarizingChannel p hp0 hp1).applyMat ρ.mat = _ at h
  rw [h]
  unfold depolarizingApply
  have htr : ρ.mat 0 0 + ρ.mat 1 1 = 1 := by
    have := ρ.trace_one
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ring_nf; rw [Complex.I_sq]; linear_combination (p : ℂ) / 2 * htr
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; linear_combination (p : ℂ) / 2 * htr

/-- Cited published theorem (Hiai–Ruskai 2016, Thm. 6.1): for the qubit depolarizing channel
`D_p(ρ) = (1 - p) ρ + p (I / 2)`, `η_D(D_p) = c(D_p) = (1 - p)^2`. -/
def HiaiRuskaiThm61_Depolarizing (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : Prop :=
  etaD umegakiRelEntropy (qubitDepolarizingChannel p hp0 hp1) = (1 - p) ^ 2 ∧
  commutingEtaD umegakiRelEntropy (qubitDepolarizingChannel p hp0 hp1) = (1 - p) ^ 2

/-- Non-vacuity witness for `HiaiRuskaiThm61_Depolarizing`: at `p = 1`, `D_1(ρ) = I / 2`
is constant on all density matrices, so `η_D(D_1) = c(D_1) = 0 = (1 - 1)^2`. -/
theorem hiaiRuskaiThm61_depolarizing_nonvacuous :
    HiaiRuskaiThm61_Depolarizing 1 (by norm_num) le_rfl := by
  have hconst : ∀ ρ : DensityMatrix 2,
      applyDensity (qubitDepolarizingChannel 1 (by norm_num) le_rfl) ρ = maxMixedState 2 (by norm_num) := fun ρ => by
    refine densityMatrix_ext ?_
    change (qubitDepolarizingChannel 1 _ _).applyMat ρ.mat = (maxMixedState 2 _).mat
    rw [qubitDepolarizingChannel_applyMat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [maxMixedState]
  have hzero_eta : etaD umegakiRelEntropy (qubitDepolarizingChannel 1 (by norm_num) le_rfl) = 0 := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (etaD_set_nonempty (by norm_num) _) ?_
      rintro r ⟨ρ, σ, _, _, rfl⟩
      rw [hconst ρ, hconst σ, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl, ENNReal.toReal_zero, zero_div]
    · obtain ⟨r₀, ρ₀, σ₀, hpos₀, hfin₀, rfl⟩ := etaD_set_nonempty (by norm_num) (qubitDepolarizingChannel 1 (by norm_num) le_rfl)
      exact le_trans (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (le_csSup (etaD_bddAbove umegakiRelEntropy _) ⟨ρ₀, σ₀, hpos₀, hfin₀, rfl⟩)
  have hzero_comm : commutingEtaD umegakiRelEntropy (qubitDepolarizingChannel 1 (by norm_num) le_rfl) = 0 := by
    have hbdd_comm : BddAbove { r : ℝ | ∃ ρ σ : DensityMatrix 2,
        ρ.mat * σ.mat = σ.mat * ρ.mat ∧ 0 < umegakiRelEntropy.D ρ σ ∧ umegakiRelEntropy.D ρ σ < ⊤ ∧
        r = (umegakiRelEntropy.D (applyDensity (qubitDepolarizingChannel 1 (by norm_num) le_rfl) ρ)
              (applyDensity (qubitDepolarizingChannel 1 (by norm_num) le_rfl) σ)).toReal /
            (umegakiRelEntropy.D ρ σ).toReal } :=
      ⟨0, by rintro r ⟨ρ, σ, _, _, _, rfl⟩; rw [hconst ρ, hconst σ, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl, ENNReal.toReal_zero, zero_div]⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (commutingEtaD_set_nonempty (by norm_num) _) ?_
      rintro r ⟨ρ, σ, _, _, _, rfl⟩
      rw [hconst ρ, hconst σ, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl, ENNReal.toReal_zero, zero_div]
    · obtain ⟨r₀, ρ₀, σ₀, hcomm₀, hpos₀, hfin₀, rfl⟩ := commutingEtaD_set_nonempty (by norm_num) (qubitDepolarizingChannel 1 (by norm_num) le_rfl)
      exact le_trans (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        (le_csSup hbdd_comm ⟨ρ₀, σ₀, hcomm₀, hpos₀, hfin₀, rfl⟩)
  exact ⟨by rw [hzero_eta]; norm_num, by rw [hzero_comm]; norm_num⟩

/-- **Theorem 1(3) (exact erasure-depolarizing formula, eq. (5)):**
Assuming Hiai–Ruskai (2016, Thm. 6.1) for `D_p`,
`η_D(E_e ⊗ D_p) = η_D(BEC_e ⊗ D_p) = 1 - e + e (1 - p)^2`. -/
theorem theorem1_erasure_depol_exact {d : ℕ} (hd : 2 ≤ d)
    {e p : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hHR : HiaiRuskaiThm61_Depolarizing p hp0 hp1) :
    etaD umegakiRelEntropy (channelTensor (quantumErasureChannel d e he0 he1)
        (qubitDepolarizingChannel p hp0 hp1)) = 1 - e + e * (1 - p) ^ 2 ∧
    etaD umegakiRelEntropy (channelTensor (classicalErasureChannel d e he0 he1)
        (qubitDepolarizingChannel p hp0 hp1)) = 1 - e + e * (1 - p) ^ 2 := by
  have heq : commutingEtaD umegakiRelEntropy (qubitDepolarizingChannel p hp0 hp1) =
      etaD umegakiRelEntropy (qubitDepolarizingChannel p hp0 hp1) := hHR.2.trans hHR.1.symm
  constructor
  · rw [theorem1_erasure_eq_of_commuting hd (by norm_num) he0 he1 _ heq, hHR.1]
  · rw [theorem1_bec_eq_of_commuting hd (by norm_num) he0 he1 _ heq, hHR.1]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries