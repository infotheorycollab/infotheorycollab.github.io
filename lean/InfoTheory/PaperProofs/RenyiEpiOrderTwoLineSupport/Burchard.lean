import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.MainTheorems
import InfoTheory.PaperProofs.RenyiEpiDimensionSharpSupport.Riesz1D

/-!
# Lemma 4 (Set-Level Burchard) → Function-Level Equality (`BurchardEquality`)

Closes Handover Item 2:
- Defines `tripleSetI A B C = ∬ 1_A(y) 1_B(x - y) 1_C(x) dy dx` and the symmetric
  rearrangement `setSymmRearr A = Ioo (-vol(A)/2) (vol(A)/2)` matching Lemma 4 of the paper.
- States `BurchardSetEquality` (Burchard 1996, Thm. 1 in dimension 1; Lemma 4 in `main.tex`).
- States `RieszEquimeasurable riesz` (equimeasurability of superlevel sets
  `volume {x | t < riesz.rearr f x} = volume {x | t < f x}` for `t > 0`).
- Formally derives `BurchardEquality riesz` from `BurchardSetEquality` and
  `RieszEquimeasurable riesz`, following Section VII of `main.tex`.
-/

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

open MeasureTheory Set Filter

noncomputable section

/-- Triple set integral `I(A, B, C) = ∬ 1_A(y) 1_B(x - y) 1_C(x) dy dx` (Lemma 4). -/
def tripleSetI (A B C : Set ℝ) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ,
    A.indicator (fun _ => (1 : ℝ)) y *
    B.indicator (fun _ => (1 : ℝ)) (x - y) *
    C.indicator (fun _ => (1 : ℝ)) x

/-- Symmetric rearrangement of a finite-measure set `A ⊆ ℝ`: `A* = (-|A|/2, |A|/2)`. -/
def setSymmRearr (A : Set ℝ) : Set ℝ :=
  Ioo (-((volume A).toReal / 2)) ((volume A).toReal / 2)

/-- **Cited Set-Level Burchard Equality Theorem** (`Burchard [1996], Thm. 1`, Lemma 4 in `main.tex`):
If measurable `A, B, C ⊆ ℝ` have finite positive measures `2α, 2β, 2γ` with `|α - β| < γ < α + β`
and `tripleSetI A B C = tripleSetI A* B* C*`, then up to null sets `A = a + A*`, `B = b + B*`,
`C = c + C*` with `c = a + b`. -/
structure BurchardSetEquality : Prop where
  eq_implies_translates :
    ∀ {A B C : Set ℝ},
      MeasurableSet A → MeasurableSet B → MeasurableSet C →
      0 < volume A → volume A < ⊤ →
      0 < volume B → volume B < ⊤ →
      0 < volume C → volume C < ⊤ →
      let α := (volume A).toReal / 2
      let β := (volume B).toReal / 2
      let γ := (volume C).toReal / 2
      |α - β| < γ → γ < α + β →
      tripleSetI A B C = tripleSetI (setSymmRearr A) (setSymmRearr B) (setSymmRearr C) →
      ∃ a b c : ℝ, c = a + b ∧
        (A : Set ℝ) =ᵐ[volume] ((a + ·) '' setSymmRearr A) ∧
        (B : Set ℝ) =ᵐ[volume] ((b + ·) '' setSymmRearr B) ∧
        (C : Set ℝ) =ᵐ[volume] ((c + ·) '' setSymmRearr C)

/-- Equimeasurability of superlevel sets for a symmetric decreasing rearrangement `riesz`. -/
structure RieszEquimeasurable (riesz : RieszRearrangement) : Prop where
  rearr_superlevel_vol :
    ∀ {f : ℝ → ℝ}, IsDensity f → ∀ t : ℝ, 0 < t →
      volume {x : ℝ | t < riesz.rearr f x} = volume {x : ℝ | t < f x}

/-- `tripleSetI A B C` equals `RenyiEpiDimensionSharp.tripleSet C A B`. -/
lemma tripleSetI_eq_tripleSet (A B C : Set ℝ) :
    tripleSetI A B C = RenyiEpiDimensionSharp.tripleSet C A B := by
  unfold tripleSetI RenyiEpiDimensionSharp.tripleSet
  congr 1; ext x; congr 1; ext y; ring

lemma tripleSetI_nonneg (A B C : Set ℝ) : 0 ≤ tripleSetI A B C := by
  unfold tripleSetI
  refine integral_nonneg fun x => integral_nonneg fun y => ?_
  by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> by_cases hx : x ∈ C <;> simp [hy, hxy, hx]

/-- Fast preimage `=ᵐ` transfer under a measure-preserving map (avoids unfolding `ae_eq_set`). -/
private lemma preimage_ae_eq_of_measurePreserving {g : ℝ → ℝ}
    (hg : MeasurePreserving g volume volume) {A B : Set ℝ} (h : A =ᵐ[volume] B) :
    (g ⁻¹' A : Set ℝ) =ᵐ[volume] (g ⁻¹' B) := by
  rw [MeasureTheory.ae_eq_set] at h ⊢
  have h1 : g ⁻¹' A \ g ⁻¹' B = g ⁻¹' (A \ B) := rfl
  have h2 : g ⁻¹' B \ g ⁻¹' A = g ⁻¹' (B \ A) := rfl
  rw [h1, h2, hg.quasiMeasurePreserving.preimage_null h.1, hg.quasiMeasurePreserving.preimage_null h.2]
  exact ⟨rfl, rfl⟩

/-- `tripleSetI` is invariant under a.e. equality of sets. -/
lemma tripleSetI_congr_ae {A A' B B' C C' : Set ℝ}
    (hA : A =ᵐ[volume] A') (hB : B =ᵐ[volume] B') (hC : C =ᵐ[volume] C') :
    tripleSetI A B C = tripleSetI A' B' C' := by
  unfold tripleSetI
  refine integral_congr_ae (hC.mono fun x hx => ?_)
  have hBx : ((fun y : ℝ => x - y) ⁻¹' B : Set ℝ) =ᵐ[volume] ((fun y : ℝ => x - y) ⁻¹' B') :=
    preimage_ae_eq_of_measurePreserving (measurePreserving_sub_left_vol x) hB
  refine integral_congr_ae (hA.mp (hBx.mono fun y hyB hyA => ?_))
  have h1 : A.indicator (fun _ => (1 : ℝ)) y = A'.indicator (fun _ => (1 : ℝ)) y := by
    by_cases h : y ∈ A
    · have h' : y ∈ A' := hyA.mp h; simp [h, h']
    · have h' : y ∉ A' := fun hm => h (hyA.mpr hm); simp [h, h']
  have h2 : B.indicator (fun _ => (1 : ℝ)) (x - y) = B'.indicator (fun _ => (1 : ℝ)) (x - y) := by
    by_cases h : x - y ∈ B
    · have h' : x - y ∈ B' := hyB.mp h; simp [h, h']
    · have h' : x - y ∉ B' := fun hm => h (hyB.mpr hm); simp [h, h']
  have h3 : C.indicator (fun _ => (1 : ℝ)) x = C'.indicator (fun _ => (1 : ℝ)) x := by
    by_cases h : x ∈ C
    · have h' : x ∈ C' := hx.mp h; simp [h, h']
    · have h' : x ∉ C' := fun hm => h (hx.mpr hm); simp [h, h']
  dsimp only; rw [h1, h2, h3]

/-- **Riesz rearrangement inequality on sets** (from `RenyiEpiDimensionSharp.riesz_1d_sets`):
`tripleSetI A B C ≤ tripleSetI (setSymmRearr A) (setSymmRearr B) (setSymmRearr C)`. -/
lemma tripleSetI_le_rearr {A B C : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hCm : MeasurableSet C)
    (hAfin : volume A < ⊤) (hBfin : volume B < ⊤) (hCfin : volume C < ⊤) :
    tripleSetI A B C ≤ tripleSetI (setSymmRearr A) (setSymmRearr B) (setSymmRearr C) := by
  have h := RenyiEpiDimensionSharp.riesz_1d_sets hCm hAm hBm hCfin hAfin hBfin
  rw [← tripleSetI_eq_tripleSet] at h
  have hIoo_ae : ∀ a : ℝ, (Ioo (-a) a : Set ℝ) =ᵐ[volume] Icc (-a) a := fun a => by
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : Ioo (-a) a \ Icc (-a) a = ∅ := by ext x; simp; intro h1 h2; exact ⟨h1.le, h2.le⟩
      rw [hsub, measure_empty]
    · have hsub : Icc (-a) a \ Ioo (-a) a ⊆ ({-a, a} : Set ℝ) := by
        intro x hx; simp only [mem_diff, mem_Icc, mem_Ioo, not_and_or, not_lt] at hx
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases hx.2 with h1 | h2
        · exact Or.inl (le_antisymm h1 hx.1.1)
        · exact Or.inr (le_antisymm hx.1.2 h2)
      exact measure_mono_null hsub ((Set.toFinite _).measure_zero volume)
  have hrhs : RenyiEpiDimensionSharp.tripleInterval 0 ((volume C).toReal / 2)
      0 ((volume A).toReal / 2) 0 ((volume B).toReal / 2) =
      tripleSetI (setSymmRearr A) (setSymmRearr B) (setSymmRearr C) := by
    have h1 : RenyiEpiDimensionSharp.tripleInterval 0 ((volume C).toReal / 2)
        0 ((volume A).toReal / 2) 0 ((volume B).toReal / 2) =
        tripleSetI (Icc (-((volume A).toReal / 2)) ((volume A).toReal / 2))
          (Icc (-((volume B).toReal / 2)) ((volume B).toReal / 2))
          (Icc (-((volume C).toReal / 2)) ((volume C).toReal / 2)) := by
      unfold RenyiEpiDimensionSharp.tripleInterval tripleSetI
      simp only [zero_sub, zero_add]
      congr 1; ext x; congr 1; ext y; ring
    rw [h1]
    exact (tripleSetI_congr_ae (hIoo_ae _) (hIoo_ae _) (hIoo_ae _)).symm
  rwa [hrhs] at h

/-- Translating an open interval `Ioo (-a) a` by `c` yields `Ioo (c - a) (c + a)`. -/
private lemma image_add_Ioo (c a : ℝ) :
    (c + ·) '' Ioo (-a) a = Ioo (c - a) (c + a) := by
  ext x; simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  · intro ⟨h1, h2⟩; exact ⟨x - c, ⟨by linarith, by linarith⟩, by ring⟩

/-- Uniqueness of center: if `Ioo (a₁ - r) (a₁ + r) =ᵐ Ioo (a₂ - r) (a₂ + r)` with `r > 0`,
then `a₁ = a₂`. -/
private lemma center_eq_of_Ioo_ae_eq {a₁ a₂ r : ℝ} (hr : 0 < r)
    (hae : (Ioo (a₁ - r) (a₁ + r) : Set ℝ) =ᵐ[volume] Ioo (a₂ - r) (a₂ + r)) :
    a₁ = a₂ := by
  by_contra hne
  wlog hlt : a₁ < a₂ generalizing a₁ a₂
  · exact this hae.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hsub : Ioo (a₁ - r) (min (a₁ + r) (a₂ - r)) ⊆
      Ioo (a₁ - r) (a₁ + r) \ Ioo (a₂ - r) (a₂ + r) := by
    intro x hx
    refine ⟨⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩, fun h2 => ?_⟩
    have : x < a₂ - r := hx.2.trans_le (min_le_right _ _)
    linarith [h2.1]
  have hpos : 0 < volume (Ioo (a₁ - r) (min (a₁ + r) (a₂ - r))) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by rw [sub_pos, lt_min_iff]; constructor <;> linarith)
  have hzero : volume (Ioo (a₁ - r) (a₁ + r) \ Ioo (a₂ - r) (a₂ + r)) = 0 :=
    (MeasureTheory.ae_eq_set.mp hae).1
  exact not_lt_of_ge (hzero ▸ measure_mono hsub) hpos

/-- For any symmetric decreasing function `w` with `vol {w > t} < ⊤`,
`{x | t < w x} =ᵐ setSymmRearr {x | t < w x}`. -/
private lemma symmDecr_superlevel_ae_eq {w : ℝ → ℝ} (hw_sd : IsSymmDecr w) {t : ℝ}
    (hfin : volume {x : ℝ | t < w x} < ⊤) :
    {x : ℝ | t < w x} =ᵐ[volume] setSymmRearr {x : ℝ | t < w x} := by
  set S := {x : ℝ | t < w x}
  set a := (volume S).toReal / 2
  by_cases hne : ({x : ℝ | 0 ≤ x ∧ t < w x}).Nonempty
  · have hbdd : BddAbove {x : ℝ | 0 ≤ x ∧ t < w x} := by
      by_contra hnot
      rw [not_bddAbove_iff] at hnot
      obtain ⟨M, hM_mem, hM_gt⟩ := hnot ((volume S).toReal + 1)
      have hsub : Icc (-M) M ⊆ S := by
        intro x hx
        have hx_abs : |x| ≤ M := abs_le.mpr hx
        have hwx : w x = w |x| := by
          rcases le_or_gt 0 x with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hw_sd.1 x]
        show t < w x; rw [hwx]
        exact hM_mem.2.trans_le (hw_sd.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr hM_mem.1) hx_abs)
      have htoReal := ENNReal.toReal_mono hfin.ne (measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [hM_mem.1])] at htoReal
      linarith [hM_mem.1]
    set r := sSup {x : ℝ | 0 ≤ x ∧ t < w x}
    have hr_nn : 0 ≤ r := by rcases hne with ⟨x, hx⟩; exact hx.1.trans (le_csSup hbdd hx)
    have hsub1 : Ioo (-r) r ⊆ S := fun x hx => by
      have hlt : |x| < r := abs_lt.mpr hx
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hlt
      have hwx : w x = w |x| := by
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, hw_sd.1 x]
      show t < w x; rw [hwx]
      exact hy.2.trans_le (hw_sd.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr hy.1) hxy.le)
    have hsub2 : S ⊆ Icc (-r) r := fun x hx => by
      apply abs_le.mp
      have hx_abs : t < w |x| := by
        rcases le_or_gt 0 x with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h, hw_sd.1 x]; exact hx
      exact le_csSup hbdd ⟨abs_nonneg x, hx_abs⟩
    have hvol_eq : (volume S).toReal = 2 * r := by
      have h1 := ENNReal.toReal_mono hfin.ne (measure_mono hsub1)
      have h2 := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub2)
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at h1
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at h2
      linarith
    have ha_eq : a = r := by dsimp [a]; linarith
    unfold setSymmRearr
    change S =ᵐ[volume] Ioo (-a) a
    rw [ha_eq, MeasureTheory.ae_eq_set]
    constructor
    · have hdiff : S \ Ioo (-r) r ⊆ ({-r, r} : Set ℝ) := fun x hx => by
        have hmem := hsub2 hx.1
        simp only [mem_Icc] at hmem
        simp only [Set.mem_diff, mem_Ioo, not_and_or, not_lt] at hx
        simp only [mem_insert_iff, mem_singleton_iff]
        rcases hx.2 with h1 | h2
        · exact Or.inl (le_antisymm h1 hmem.1)
        · exact Or.inr (le_antisymm hmem.2 h2)
      exact measure_mono_null hdiff ((Set.toFinite _).measure_zero volume)
    · rw [Set.diff_eq_empty.mpr hsub1, measure_empty]
  · have hS_empty : S = ∅ := by
      ext x; simp only [mem_empty_iff_false, iff_false]
      intro hx
      have hx_abs : t < w |x| := by
        rcases le_or_gt 0 x with h | h
        · rwa [abs_of_nonneg h]
        · rw [abs_of_neg h, hw_sd.1 x]; exact hx
      exact hne ⟨|x|, abs_nonneg x, hx_abs⟩
    unfold setSymmRearr
    change S =ᵐ[volume] Ioo (-a) a
    have ha0 : a = 0 := by dsimp [a]; rw [hS_empty, measure_empty, ENNReal.toReal_zero, zero_div]
    rw [hS_empty, ha0, neg_zero, Ioo_self]

/-- Finite measure of `{x | t < p x}` for `p ∈ L¹` and `t > 0`. -/
private lemma superlevel_vol_lt_top {p : ℝ → ℝ} (hp_m : Measurable p) (hp_nn : ∀ x, 0 ≤ p x)
    (hp_l1 : Integrable p volume) {t : ℝ} (ht : 0 < t) :
    volume {x : ℝ | t < p x} < ⊤ := by
  have hle : ENNReal.ofReal t * volume {x : ℝ | t < p x} ≤ ∫⁻ y, ENNReal.ofReal (p y) := by
    calc ENNReal.ofReal t * volume {x : ℝ | t < p x}
        = ∫⁻ y in {x : ℝ | t < p x}, ENNReal.ofReal t := by rw [setLIntegral_const]
      _ ≤ ∫⁻ y in {x : ℝ | t < p x}, ENNReal.ofReal (p y) :=
          setLIntegral_mono' (measurableSet_lt measurable_const hp_m) fun y hy =>
            ENNReal.ofReal_le_ofReal (le_of_lt hy)
      _ ≤ ∫⁻ y, ENNReal.ofReal (p y) := setLIntegral_le_lintegral _ _
  have htop : ∫⁻ y, ENNReal.ofReal (p y) < ⊤ :=
    (lintegral_congr fun y => (Real.enorm_eq_ofReal (hp_nn y)).symm).trans_lt hp_l1.hasFiniteIntegral
  by_contra hinf
  rw [not_lt, top_le_iff] at hinf
  rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne'] at hle
  exact not_lt_of_ge hle htop

/-- Express `ENNReal.ofReal (tripleSetI A B C)` as an iterated `lintegral`. -/
private lemma tripleSetI_ofReal_eq_lintegral {A B C : Set ℝ}
    (hAm : MeasurableSet A) (hBm : MeasurableSet B) (hCm : MeasurableSet C)
    (hAfin : volume A < ⊤) (hCfin : volume C < ⊤) :
    ENNReal.ofReal (tripleSetI A B C) =
      ∫⁻ x : ℝ, ∫⁻ y : ℝ,
        A.indicator (fun _ => (1 : ENNReal)) y *
        B.indicator (fun _ => (1 : ENNReal)) (x - y) *
        C.indicator (fun _ => (1 : ENNReal)) x := by
  have hint_y : ∀ x, Integrable (fun y =>
      A.indicator (fun _ => (1 : ℝ)) y * B.indicator (fun _ => (1 : ℝ)) (x - y) *
      C.indicator (fun _ => (1 : ℝ)) x) volume := fun x => by
    refine ((integrableOn_const (C := (1 : ℝ)) (hs := hAfin.ne)).integrable_indicator hAm).mono' ?_ (ae_of_all _ fun y => ?_)
    · exact ((measurable_const.indicator hAm).mul
        ((measurable_const.indicator hBm).comp (measurable_const.sub measurable_id)) |>.mul
        measurable_const).aestronglyMeasurable
    · by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> by_cases hx : x ∈ C <;> simp [hy, hxy, hx]
  have hint_x : Integrable (fun x => ∫ y,
      A.indicator (fun _ => (1 : ℝ)) y * B.indicator (fun _ => (1 : ℝ)) (x - y) *
      C.indicator (fun _ => (1 : ℝ)) x) volume := by
    refine (((integrableOn_const (C := (1 : ℝ)) (hs := hCfin.ne)).integrable_indicator hCm).const_mul (volume A).toReal).mono'
      ?_ (ae_of_all _ fun x => ?_)
    · exact (((measurable_const.indicator hAm).comp measurable_snd).mul
        ((measurable_const.indicator hBm).comp (measurable_fst.sub measurable_snd)) |>.mul
        ((measurable_const.indicator hCm).comp measurable_fst)).aestronglyMeasurable.integral_prod_right'
    · rw [Real.norm_of_nonneg (integral_nonneg fun y => by
        by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> by_cases hx : x ∈ C <;> simp [hy, hxy, hx])]
      by_cases hx : x ∈ C
      · rw [Set.indicator_of_mem hx, mul_one]
        calc ∫ y, A.indicator (fun _ => (1 : ℝ)) y * B.indicator (fun _ => (1 : ℝ)) (x - y) * 1
            ≤ ∫ y, A.indicator (fun _ => (1 : ℝ)) y :=
              integral_mono (by simpa [hx] using hint_y x)
                ((integrableOn_const (C := (1 : ℝ)) (hs := hAfin.ne)).integrable_indicator hAm) fun y => by
                by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> simp [hy, hxy]
          _ = (volume A).toReal := by
              rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_one, Measure.real]
      · rw [Set.indicator_of_notMem hx, mul_zero]; simp [hx]
  unfold tripleSetI
  rw [ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun x => integral_nonneg fun y => by
    by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> by_cases hx : x ∈ C <;> simp [hy, hxy, hx])]
  refine lintegral_congr fun x => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint_y x) (ae_of_all _ fun y => by
    by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> by_cases hx : x ∈ C <;> simp [hy, hxy, hx])]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A <;> by_cases hxy : x - y ∈ B <;> by_cases hx : x ∈ C <;> simp [hy, hxy, hx]

/-- Joint `AEMeasurable` and layer-cake integral of `(α, β, γ) ↦ ofReal (tripleSetI {p > α} {q > β} {r > γ})`. -/
private lemma layer_cake_prod {p q r : ℝ → ℝ}
    (hp_m : Measurable p) (hq_m : Measurable q) (hr_m : Measurable r)
    (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x) (hr_nn : ∀ x, 0 ≤ r x)
    (hp_l1 : Integrable p volume) (hp_l2 : HasFiniteL2 p)
    (hq_l2 : HasFiniteL2 q) (hr_l1 : Integrable r volume) (hr_l2 : HasFiniteL2 r) :
    let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
    let F : ℝ × ℝ × ℝ → ENNReal := fun ⟨α, β, γ⟩ =>
      ENNReal.ofReal (tripleSetI {y | α < p y} {z | β < q z} {x | γ < r x})
    AEMeasurable F (μ.prod (μ.prod μ)) ∧
    ∫⁻ u, F u ∂(μ.prod (μ.prod μ)) = ENNReal.ofReal (l2Inner r (conv p q)) := by
  intro μ F
  let K : (ℝ × ℝ × ℝ) × (ℝ × ℝ) → ENNReal := fun ⟨⟨α, β, γ⟩, ⟨x, y⟩⟩ =>
    (if α < p y then 1 else 0) * (if β < q (x - y) then 1 else 0) * (if γ < r x then 1 else 0)
  have hKm : Measurable K := by
    have m1 : Measurable (fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => if u.1.1 < p u.2.2 then (1 : ENNReal) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_fst.comp measurable_fst) (hp_m.comp (measurable_snd.comp measurable_snd)))
        measurable_const measurable_const
    have m2 : Measurable (fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => if u.1.2.1 < q (u.2.1 - u.2.2) then (1 : ENNReal) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (hq_m.comp ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd))))
        measurable_const measurable_const
    have m3 : Measurable (fun u : (ℝ × ℝ × ℝ) × (ℝ × ℝ) => if u.1.2.2 < r u.2.1 then (1 : ENNReal) else 0) :=
      Measurable.ite (measurableSet_lt (measurable_snd.comp (measurable_snd.comp measurable_fst))
        (hr_m.comp (measurable_fst.comp measurable_snd)))
        measurable_const measurable_const
    exact (m1.mul m2).mul m3
  have hae_eq : (fun u => ∫⁻ xy, K (u, xy) ∂(volume.prod volume)) =ᵐ[μ.prod (μ.prod μ)] F := by
    have hmem : ∀ᵐ u ∂(μ.prod (μ.prod μ)), u.1 ∈ Ioi (0 : ℝ) ∧ u.2.1 ∈ Ioi (0 : ℝ) ∧ u.2.2 ∈ Ioi (0 : ℝ) := by
      have hprod_eq : μ.prod (μ.prod μ) =
          (volume.prod (volume.prod volume)).restrict (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
        unfold μ; rw [Measure.prod_restrict, Measure.prod_restrict]
      rw [hprod_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))] with u hu
      exact ⟨hu.1, hu.2.1, hu.2.2⟩
    filter_upwards [hmem] with ⟨α, β, γ⟩ ⟨hα, hβ, hγ⟩
    dsimp only [F]
    have hK_xy : Measurable (fun xy : ℝ × ℝ => K ((α, β, γ), xy)) :=
      hKm.comp (Measurable.prodMk (f := fun _ : ℝ × ℝ => (α, β, γ)) measurable_const measurable_id)
    rw [tripleSetI_ofReal_eq_lintegral (measurableSet_lt measurable_const hp_m)
      (measurableSet_lt measurable_const hq_m) (measurableSet_lt measurable_const hr_m)
      (superlevel_vol_lt_top hp_m hp_nn hp_l1 hα) (superlevel_vol_lt_top hr_m hr_nn hr_l1 hγ),
      lintegral_prod _ hK_xy.aemeasurable]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    simp only [K, Set.indicator, mem_setOf_eq]
  refine ⟨hKm.lintegral_prod_right'.aemeasurable.congr hae_eq, ?_⟩
  rw [← lintegral_congr_ae hae_eq, lintegral_lintegral_swap hKm.aemeasurable]
  -- Evaluate `∫⁻ xy, ∫⁻ abg, K (abg, xy) = ofReal (l2Inner r (conv p q))`
  have hlayer : ∀ a : ℝ, 0 ≤ a →
      ENNReal.ofReal a = ∫⁻ t, (if t < a then 1 else 0) ∂μ := by
    intro a ha
    have heq : (fun t => if t < a then (1 : ENNReal) else 0) =
        (Iio a).indicator (fun _ => (1 : ENNReal)) := by
      ext t; simp [Set.indicator]
    rw [heq, lintegral_indicator measurableSet_Iio,
        setLIntegral_const, one_mul, Measure.restrict_apply measurableSet_Iio]
    have hinter : Iio a ∩ Ioi (0 : ℝ) = Ioo 0 a := by ext t; simp [and_comm]
    rw [hinter, Real.volume_Ioo, sub_zero]
  have hinner : ∀ xy : ℝ × ℝ, ∫⁻ u, K (u, xy) ∂(μ.prod (μ.prod μ)) =
      ENNReal.ofReal (p xy.2) * ENNReal.ofReal (q (xy.1 - xy.2)) * ENNReal.ofReal (r xy.1) := by
    rintro ⟨x, y⟩
    have hK_u : Measurable (fun u : ℝ × ℝ × ℝ => K (u, (x, y))) :=
      hKm.comp (Measurable.prodMk (g := fun _ : ℝ × ℝ × ℝ => (x, y)) measurable_id measurable_const)
    rw [lintegral_prod _ hK_u.aemeasurable]
    have hstep : ∀ α : ℝ, ∫⁻ bc, K ((α, bc), (x, y)) ∂(μ.prod μ) =
        (if α < p y then 1 else 0) * ENNReal.ofReal (q (x - y)) * ENNReal.ofReal (r x) := by
      intro α
      have hK_bc : Measurable (fun bc : ℝ × ℝ => K ((α, bc), (x, y))) :=
        hKm.comp (Measurable.prodMk (g := fun _ : ℝ × ℝ => (x, y))
          (Measurable.prodMk (f := fun _ : ℝ × ℝ => α) measurable_const measurable_id) measurable_const)
      rw [lintegral_prod _ hK_bc.aemeasurable]
      have hite : ∀ c : ℝ, Measurable (fun t : ℝ => if t < c then (1 : ENNReal) else 0) := fun c =>
        Measurable.ite measurableSet_Iio measurable_const measurable_const
      have h2 : ∀ β : ℝ, ∫⁻ γ, K ((α, β, γ), (x, y)) ∂μ =
          (if α < p y then 1 else 0) * (if β < q (x - y) then 1 else 0) * ENNReal.ofReal (r x) := by
        intro β
        dsimp only [K]
        rw [lintegral_const_mul ((if α < p y then (1 : ENNReal) else 0) * (if β < q (x - y) then 1 else 0)) (hite (r x)),
            hlayer (r x) (hr_nn x)]
      simp_rw [h2]
      have hm1 : Measurable (fun β : ℝ => (if α < p y then (1 : ENNReal) else 0) * (if β < q (x - y) then 1 else 0)) :=
        measurable_const.mul (hite (q (x - y)))
      rw [lintegral_mul_const _ hm1, lintegral_const_mul _ (hite (q (x - y))), hlayer (q (x - y)) (hq_nn (x - y))]
    simp_rw [hstep]
    have hm2 : Measurable (fun α : ℝ => (if α < p y then (1 : ENNReal) else 0) * ENNReal.ofReal (q (x - y))) :=
      (Measurable.ite measurableSet_Iio measurable_const measurable_const).mul measurable_const
    have hm3 : Measurable (fun α : ℝ => if α < p y then (1 : ENNReal) else 0) :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    rw [lintegral_mul_const _ hm2, lintegral_mul_const _ hm3, hlayer (p y) (hp_nn y)]
  simp_rw [hinner]
  have hprod_m : Measurable (fun xy : ℝ × ℝ =>
      ENNReal.ofReal (p xy.2) * ENNReal.ofReal (q (xy.1 - xy.2)) * ENNReal.ofReal (r xy.1)) :=
    ((ENNReal.measurable_ofReal.comp (hp_m.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (hq_m.comp (measurable_fst.sub measurable_snd)))).mul
      (ENNReal.measurable_ofReal.comp (hr_m.comp measurable_fst))
  rw [lintegral_prod _ hprod_m.aemeasurable]
  have hconv_l2 : HasFiniteL2 (conv p q) := hasFiniteL2_conv hp_l1 hq_l2
  have hconv_nn : ∀ x, 0 ≤ conv p q x := fun x =>
    integral_nonneg fun y => mul_nonneg (hp_nn y) (hq_nn (x - y))
  unfold l2Inner
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_fun_mul hr_l2 hconv_l2)
    (ae_of_all _ fun x => mul_nonneg (hr_nn x) (hconv_nn x))]
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (hr_nn x), mul_comm]
  unfold conv
  have hm_y : Measurable (fun y => ENNReal.ofReal (p y * q (x - y))) :=
    ENNReal.measurable_ofReal.comp (hp_m.mul (hq_m.comp (measurable_const.sub measurable_id)))
  rw [ofReal_integral_eq_lintegral_ofReal
    (integrable_fun_mul hp_l2 (hasFiniteL2_comp_sub_left hq_l2 x))
    (ae_of_all _ fun y => mul_nonneg (hp_nn y) (hq_nn (x - y))),
    ← lintegral_mul_const _ hm_y]
  refine lintegral_congr fun y => ?_
  rw [ENNReal.ofReal_mul (hp_nn y)]

/-- Recover `p =ᵐ q` from `∀ᵐ α ∈ Ioi 0, {p > α} =ᵐ {q > α}` for nonnegative measurable `p, q`. -/
private lemma ae_eq_of_ae_superlevel_ae_eq {p q : ℝ → ℝ}
    (hp_m : Measurable p) (hq_m : Measurable q) (hp_nn : ∀ x, 0 ≤ p x) (hq_nn : ∀ x, 0 ≤ q x)
    (hlev : ∀ᵐ α ∂(volume.restrict (Ioi (0 : ℝ))), {x : ℝ | α < p x} =ᵐ[volume] {x : ℝ | α < q x}) :
    p =ᵐ[volume] q := by
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let E : Set (ℝ × ℝ) := {u : ℝ × ℝ | (u.2 < p u.1) ≠ (u.2 < q u.1)}
  have hEm : MeasurableSet E := by
    have h1 : MeasurableSet {u : ℝ × ℝ | u.2 < p u.1} := measurableSet_lt measurable_snd (hp_m.comp measurable_fst)
    have h2 : MeasurableSet {u : ℝ × ℝ | u.2 < q u.1} := measurableSet_lt measurable_snd (hq_m.comp measurable_fst)
    have heq : E = ({u : ℝ × ℝ | u.2 < p u.1} \ {u : ℝ × ℝ | u.2 < q u.1}) ∪
        ({u : ℝ × ℝ | u.2 < q u.1} \ {u : ℝ × ℝ | u.2 < p u.1}) := by
      ext u; simp only [E, mem_setOf_eq, mem_union, mem_diff]; tauto
    rw [heq]; exact (h1.diff h2).union (h2.diff h1)
  have hzero1 : ∫⁻ x : ℝ, ∫⁻ α, E.indicator (fun _ => (1 : ENNReal)) (x, α) ∂μ = 0 := by
    rw [lintegral_lintegral_swap (f := fun x α => E.indicator (fun _ => (1 : ENNReal)) (x, α))
      (measurable_const.indicator hEm).aemeasurable]
    refine (lintegral_eq_zero_iff (measurable_const.indicator hEm).lintegral_prod_left').mpr ?_
    filter_upwards [hlev] with α hα
    change ∫⁻ x : ℝ, E.indicator (fun _ => (1 : ENNReal)) (x, α) = 0
    have hm_x : Measurable (fun x : ℝ => E.indicator (fun _ => (1 : ENNReal)) (x, α)) :=
      (measurable_const.indicator hEm).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_eq_zero_iff hm_x]
    filter_upwards [hα] with x hx
    have hnot : (x, α) ∉ E := by
      simp only [E, mem_setOf_eq, not_not]
      exact propext hx
    simp [hnot]
  have hae_x : ∀ᵐ x ∂volume, ∫⁻ α, E.indicator (fun _ => (1 : ENNReal)) (x, α) ∂μ = 0 :=
    (lintegral_eq_zero_iff (measurable_const.indicator hEm).lintegral_prod_right').mp hzero1
  filter_upwards [hae_x] with x hx
  have heq_abs : ∫⁻ α, E.indicator (fun _ => (1 : ENNReal)) (x, α) ∂μ = ENNReal.ofReal |p x - q x| := by
    have hslice : {α : ℝ | (x, α) ∈ E} ∩ Ioi (0 : ℝ) = Ico (min (p x) (q x)) (max (p x) (q x)) \ {0} := by
      ext α; simp only [E, mem_inter_iff, mem_setOf_eq, mem_Ioi, mem_diff, mem_Ico, mem_singleton_iff]
      rcases le_total (p x) (q x) with h | h
      · rw [min_eq_left h, max_eq_right h]
        constructor
        · rintro ⟨hne, h0⟩
          have h1 : p x ≤ α ∧ α < q x := by
            by_contra hc; push Not at hc
            by_cases hlt : α < p x
            · exact hne (propext ⟨fun _ => lt_of_lt_of_le hlt h, fun _ => hlt⟩)
            · have hge : p x ≤ α := not_lt.mp hlt
              have hge2 : q x ≤ α := hc hge
              exact hne (propext ⟨fun h' => absurd h' (not_lt.mpr hge), fun h' => absurd h' (not_lt.mpr hge2)⟩)
          exact ⟨h1, h0.ne'⟩
        · rintro ⟨⟨h1, h2⟩, h0⟩
          exact ⟨fun heq => by have : α < p x := heq ▸ h2; linarith,
                 lt_of_le_of_ne (le_trans (hp_nn x) h1) (Ne.symm h0)⟩
      · rw [min_eq_right h, max_eq_left h]
        constructor
        · rintro ⟨hne, h0⟩
          have h1 : q x ≤ α ∧ α < p x := by
            by_contra hc; push Not at hc
            by_cases hlt : α < q x
            · exact hne (propext ⟨fun _ => hlt, fun _ => lt_of_lt_of_le hlt h⟩)
            · have hge : q x ≤ α := not_lt.mp hlt
              have hge2 : p x ≤ α := hc hge
              exact hne (propext ⟨fun h' => absurd h' (not_lt.mpr hge2), fun h' => absurd h' (not_lt.mpr hge)⟩)
          exact ⟨h1, h0.ne'⟩
        · rintro ⟨⟨h1, h2⟩, h0⟩
          exact ⟨fun heq => by have : α < q x := heq.symm ▸ h2; linarith,
                 lt_of_le_of_ne (le_trans (hq_nn x) h1) (Ne.symm h0)⟩
    have hsm : MeasurableSet {α : ℝ | (x, α) ∈ E} := hEm.preimage (measurable_const.prodMk measurable_id)
    have hrew : (fun α => E.indicator (fun _ => (1 : ENNReal)) (x, α)) =
        {α : ℝ | (x, α) ∈ E}.indicator (fun _ => (1 : ENNReal)) := by
      ext α; by_cases h : (x, α) ∈ E <;> simp [h]
    rw [hrew, lintegral_indicator hsm, setLIntegral_const, one_mul, Measure.restrict_apply hsm, hslice,
        measure_diff_null (measure_singleton (0 : ℝ)), Real.volume_Ico, max_sub_min_eq_abs, abs_sub_comm]
  rw [heq_abs, ENNReal.ofReal_eq_zero] at hx
  have h0 : |p x - q x| = 0 := le_antisymm hx (abs_nonneg _)
  linarith [abs_eq_zero.mp h0]

set_option maxHeartbeats 600000 in
/-- **One-sided derivation** from set-level Burchard (`BurchardSetEquality`) + equimeasurability
(`RieszEquimeasurable`) to `∃ a, f =ᵐ translate a u`. -/
private lemma exists_translate_of_burchard_set
    {riesz : RieszRearrangement} (heq : RieszEquimeasurable riesz) (burch : BurchardSetEquality)
    {f g u : ℝ → ℝ}
    (hf : IsDensity f) (hf2 : HasFiniteL2 f)
    (hg : IsDensity g) (hg2 : HasFiniteL2 g)
    (hu : IsDensity u) (hu2 : HasFiniteL2 u) (hu_sd : IsSymmDecr u) (hu_cont : Continuous u)
    (hρ_pos : 0 < radius u) (hu_bdd : BddAbove {x : ℝ | 0 ≤ x ∧ 0 < u x})
    (huu_strict : ∀ x y, 0 ≤ x → x < y → y < 2 * radius u → conv u u y < conv u u x)
    (hfr : riesz.rearr f =ᵐ[volume] u) (hgr : riesz.rearr g =ᵐ[volume] u)
    (hM_eq : l2Sq (conv f g) = l2Sq (conv u u)) :
    ∃ a : ℝ, f =ᵐ[volume] translate a u := by
  set H := conv f g
  set ρ := radius u
  have hH_dens : IsDensity H := isDensity_conv hf hg
  have hH_l2 : HasFiniteL2 H := hasFiniteL2_conv hf.2.2.1 hg2
  have hH_cont : Continuous H := continuous_conv_of_hasFiniteL2 hf2 hg2
  have huu_dens : IsDensity (conv u u) := isDensity_conv hu hu
  have huu_l2 : HasFiniteL2 (conv u u) := hasFiniteL2_conv hu.2.2.1 hu2
  have huu_sd : IsSymmDecr (conv u u) :=
    (lemma3_conv_strict_decr hu hu2 hu_sd.offZero hρ_pos hu_bdd).2.1
  have huu_cont : Continuous (conv u u) := continuous_conv_of_hasFiniteL2 hu2 hu2
  -- Step 1: `riesz.rearr H =ᵐ conv u u`
  have hconv_r : conv (riesz.rearr f) (riesz.rearr g) = conv u u := by
    ext x; unfold conv
    have hgsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hgr
    exact integral_congr_ae (hfr.mp (hgsub.mono fun y hy1 hy2 => by
      simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))
  have hHr_ae : riesz.rearr H =ᵐ[volume] conv u u := by
    have hR := riesz.riesz_ineq hf hf2 hg hg2 hH_dens hH_l2
    rw [hconv_r, l2Inner_self] at hR
    have hsub := l2Sq_sub (riesz.rearr_l2 hH_l2) huu_l2
    rw [riesz.rearr_l2Sq hH_l2, hM_eq] at hsub
    have hsq0 : l2Sq (fun x => riesz.rearr H x - conv u u x) = 0 :=
      le_antisymm (by linarith) (l2Sq_nonneg _)
    have hnorm0 : l2Norm (fun x => riesz.rearr H x - conv u u x) = 0 := by
      unfold l2Norm; rw [hsq0, Real.sqrt_zero]
    exact ae_eq_of_l2Norm_sub_eq_zero (riesz.rearr_l2 hH_l2) huu_l2 hnorm0
  -- Replace `f, g` by measurable nonnegative representatives `fm, gm`
  let fm : ℝ → ℝ := fun x => max 0 (hf.1.mk f x)
  let gm : ℝ → ℝ := fun x => max 0 (hg.1.mk g x)
  have hfm_m : Measurable fm := measurable_const.max hf.1.measurable_mk
  have hgm_m : Measurable gm := measurable_const.max hg.1.measurable_mk
  have hfm_nn : ∀ x, 0 ≤ fm x := fun x => le_max_left _ _
  have hgm_nn : ∀ x, 0 ≤ gm x := fun x => le_max_left _ _
  have hfm_ae : fm =ᵐ[volume] f :=
    hf.1.ae_eq_mk.symm.mono fun x hx => by dsimp [fm]; rw [hx, max_eq_right (hf.2.1 x)]
  have hgm_ae : gm =ᵐ[volume] g :=
    hg.1.ae_eq_mk.symm.mono fun x hx => by dsimp [gm]; rw [hx, max_eq_right (hg.2.1 x)]
  have hfm_l1 : Integrable fm volume := hf.2.2.1.congr hfm_ae.symm
  have hfm_l2 : HasFiniteL2 fm := hf2.ae_eq hfm_ae.symm
  have hgm_l1 : Integrable gm volume := hg.2.2.1.congr hgm_ae.symm
  have hgm_l2 : HasFiniteL2 gm := hg2.ae_eq hgm_ae.symm
  have hconv_fg : conv fm gm = H := by
    ext x; unfold conv H
    have hgsub := (measurePreserving_sub_left_vol x).quasiMeasurePreserving.ae_eq_comp hgm_ae
    exact integral_congr_ae (hfm_ae.mp (hgsub.mono fun y hy1 hy2 => by
      simp only [Function.comp_apply] at hy1; dsimp only; rw [hy1, hy2]))
  -- Step 2: Equimeasurability of superlevel sets
  have hvol_f : ∀ α > 0, volume {y : ℝ | α < fm y} = volume {y : ℝ | α < u y} := fun α hα => by
    have h1 : volume {y : ℝ | α < fm y} = volume {y : ℝ | α < f y} :=
      measure_congr (hfm_ae.mono fun y hy => by show (α < fm y) ↔ (α < f y); rw [hy])
    have h2 : volume {y : ℝ | α < riesz.rearr f y} = volume {y : ℝ | α < u y} :=
      measure_congr (hfr.mono fun y hy => by show (α < riesz.rearr f y) ↔ (α < u y); rw [hy])
    rw [h1, ← heq.rearr_superlevel_vol hf α hα, h2]
  have hvol_g : ∀ β > 0, volume {y : ℝ | β < gm y} = volume {y : ℝ | β < u y} := fun β hβ => by
    have h1 : volume {y : ℝ | β < gm y} = volume {y : ℝ | β < g y} :=
      measure_congr (hgm_ae.mono fun y hy => by show (β < gm y) ↔ (β < g y); rw [hy])
    have h2 : volume {y : ℝ | β < riesz.rearr g y} = volume {y : ℝ | β < u y} :=
      measure_congr (hgr.mono fun y hy => by show (β < riesz.rearr g y) ↔ (β < u y); rw [hy])
    rw [h1, ← heq.rearr_superlevel_vol hg β hβ, h2]
  have hvol_H : ∀ γ > 0, volume {x : ℝ | γ < H x} = volume {x : ℝ | γ < conv u u x} := fun γ hγ => by
    have h2 : volume {x : ℝ | γ < riesz.rearr H x} = volume {x : ℝ | γ < conv u u x} :=
      measure_congr (hHr_ae.mono fun x hx => by show (γ < riesz.rearr H x) ↔ (γ < conv u u x); rw [hx])
    rw [← heq.rearr_superlevel_vol hH_dens γ hγ, h2]
  -- Step 3: Layer-cake equality forces `tripleSetI A_α B_β C_γ = tripleSetI A_α* B_β* C_γ*` a.e.
  set μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  obtain ⟨hlhs_m, hlhs_int⟩ := layer_cake_prod hfm_m hgm_m hH_cont.measurable
    hfm_nn hgm_nn hH_dens.2.1 hfm_l1 hfm_l2 hgm_l2 hH_dens.2.2.1 hH_l2
  obtain ⟨hrhs_m0, hrhs_int0⟩ := layer_cake_prod hu_cont.measurable hu_cont.measurable huu_cont.measurable
    hu.2.1 hu.2.1 huu_dens.2.1 hu.2.2.1 hu2 hu2 huu_dens.2.2.1 huu_l2
  rw [hconv_fg, l2Inner_self, hM_eq] at hlhs_int
  rw [l2Inner_self] at hrhs_int0
  let lhsF : ℝ × ℝ × ℝ → ENNReal := fun ⟨α, β, γ⟩ =>
    ENNReal.ofReal (tripleSetI {y | α < fm y} {z | β < gm z} {x | γ < H x})
  let rhsF : ℝ × ℝ × ℝ → ENNReal := fun ⟨α, β, γ⟩ =>
    ENNReal.ofReal (tripleSetI (setSymmRearr {y | α < fm y}) (setSymmRearr {z | β < gm z}) (setSymmRearr {x | γ < H x}))
  have hmem3 : ∀ᵐ p ∂(μ.prod (μ.prod μ)), p.1 ∈ Ioi (0 : ℝ) ∧ p.2.1 ∈ Ioi (0 : ℝ) ∧ p.2.2 ∈ Ioi (0 : ℝ) := by
    have hprod_eq : μ.prod (μ.prod μ) =
        (volume.prod (volume.prod volume)).restrict (Ioi (0 : ℝ) ×ˢ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
      unfold μ; rw [Measure.prod_restrict, Measure.prod_restrict]
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))] with p hp
    exact ⟨hp.1, hp.2.1, hp.2.2⟩
  have hrhs_ae_eq : (fun p : ℝ × ℝ × ℝ => ENNReal.ofReal (tripleSetI {y | p.1 < u y} {z | p.2.1 < u z} {x | p.2.2 < conv u u x}))
      =ᵐ[μ.prod (μ.prod μ)] rhsF := by
    filter_upwards [hmem3] with ⟨α, β, γ⟩ ⟨hα, hβ, hγ⟩
    dsimp only [rhsF]
    congr 1
    have h1 := symmDecr_superlevel_ae_eq hu_sd (superlevel_vol_lt_top hu_cont.measurable hu.2.1 hu.2.2.1 hα)
    have h2 := symmDecr_superlevel_ae_eq hu_sd (superlevel_vol_lt_top hu_cont.measurable hu.2.1 hu.2.2.1 hβ)
    have h3 := symmDecr_superlevel_ae_eq huu_sd (superlevel_vol_lt_top huu_cont.measurable huu_dens.2.1 huu_dens.2.2.1 hγ)
    rw [tripleSetI_congr_ae h1 h2 h3]
    unfold setSymmRearr
    rw [hvol_f α hα, hvol_g β hβ, hvol_H γ hγ]
  have hrhs_m : AEMeasurable rhsF (μ.prod (μ.prod μ)) := hrhs_m0.congr hrhs_ae_eq
  have hrhs_int : ∫⁻ p, rhsF p ∂(μ.prod (μ.prod μ)) = ENNReal.ofReal (l2Sq (conv u u)) := by
    rw [← lintegral_congr_ae hrhs_ae_eq]; exact hrhs_int0
  have hle_ae : ∀ᵐ p ∂(μ.prod (μ.prod μ)), lhsF p ≤ rhsF p := by
    filter_upwards [hmem3] with ⟨α, β, γ⟩ ⟨hα, hβ, hγ⟩
    exact ENNReal.ofReal_le_ofReal (tripleSetI_le_rearr
      (measurableSet_lt measurable_const hfm_m) (measurableSet_lt measurable_const hgm_m)
      (measurableSet_lt measurable_const hH_cont.measurable)
      (superlevel_vol_lt_top hfm_m hfm_nn hfm_l1 hα)
      (superlevel_vol_lt_top hgm_m hgm_nn hgm_l1 hβ)
      (superlevel_vol_lt_top hH_cont.measurable hH_dens.2.1 hH_dens.2.2.1 hγ))
  have hdiff_zero : ∫⁻ p, (rhsF p - lhsF p) ∂(μ.prod (μ.prod μ)) = 0 := by
    have hsub_m : AEMeasurable (fun p => rhsF p - lhsF p) (μ.prod (μ.prod μ)) := hrhs_m.sub hlhs_m
    have hadd : ∫⁻ p, (rhsF p - lhsF p) ∂(μ.prod (μ.prod μ)) + ∫⁻ p, lhsF p ∂(μ.prod (μ.prod μ)) =
        ∫⁻ p, rhsF p ∂(μ.prod (μ.prod μ)) := by
      rw [← lintegral_add_left' hsub_m]
      refine lintegral_congr_ae (hle_ae.mono fun p hp => tsub_add_cancel_of_le hp)
    have hlhs_int' : ∫⁻ p, lhsF p ∂(μ.prod (μ.prod μ)) = ENNReal.ofReal (l2Sq (conv u u)) := hlhs_int
    rw [hlhs_int', hrhs_int] at hadd
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (hadd.trans (zero_add _).symm)
  have hae_eq3 : ∀ᵐ p ∂(μ.prod (μ.prod μ)), lhsF p = rhsF p := by
    have hz : (fun p => rhsF p - lhsF p) =ᵐ[μ.prod (μ.prod μ)] 0 :=
      (lintegral_eq_zero_iff' (hrhs_m.sub hlhs_m)).mp hdiff_zero
    filter_upwards [hle_ae, hz] with p hle hsub
    exact le_antisymm hle (tsub_eq_zero_iff_le.mp hsub)
  -- Swap to `∀ᵐ (β, γ) ∂(μ.prod μ), ∀ᵐ α ∂μ, tripleSetI A_α B_β C_γ = tripleSetI A_α* B_β* C_γ*`
  have hae_bc_a : ∀ᵐ bc ∂(μ.prod μ), ∀ᵐ α ∂μ,
      tripleSetI {y | α < fm y} {z | bc.1 < gm z} {x | bc.2 < H x} =
      tripleSetI (setSymmRearr {y | α < fm y}) (setSymmRearr {z | bc.1 < gm z}) (setSymmRearr {x | bc.2 < H x}) := by
    have hswap := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ.prod μ) (ν := μ)).quasiMeasurePreserving.ae hae_eq3)
    filter_upwards [hswap] with ⟨β, γ⟩ hα_ae
    filter_upwards [hα_ae] with α hα
    exact (ENNReal.ofReal_eq_ofReal_iff (tripleSetI_nonneg _ _ _) (tripleSetI_nonneg _ _ _)).mp hα
  -- Step 4: Properties of `u` and `u * u` superlevel volumes
  have hu_pos_on : ∀ x, |x| < ρ → 0 < u x := fun x hx => by
    have hne : ({y : ℝ | 0 ≤ y ∧ 0 < u y}).Nonempty := by
      by_contra h
      have h0 : ρ = 0 := by unfold ρ radius; rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
      linarith
    obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hx
    have hux : u x = u |x| := by
      rcases le_or_gt 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, hu_sd.1 x]
    rw [hux]
    exact hy.2.trans_le (hu_sd.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr hy.1) hxy.le)
  have hu_zero_out : ∀ x, ρ < |x| → u x = 0 := fun x hx => by
    by_contra hne
    have hpos : 0 < u x := lt_of_le_of_ne (hu.2.1 x) (Ne.symm hne)
    have hpos_abs : 0 < u |x| := by
      rcases le_or_gt 0 x with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_neg h, hu_sd.1 x]; exact hpos
    have hle : |x| ≤ ρ := le_csSup hu_bdd ⟨abs_nonneg x, hpos_abs⟩
    linarith
  have hvol_u_le : ∀ α > 0, (volume {y : ℝ | α < u y}).toReal ≤ 2 * ρ := fun α hα => by
    have hsub : {y : ℝ | α < u y} ⊆ Icc (-ρ) ρ := fun y hy => by
      apply abs_le.mp; by_contra hgt; push Not at hgt
      have := hu_zero_out y hgt; linarith [show α < u y from hy]
    have hle := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
  -- For any `δ ∈ (0, ρ)`, there exists `a_δ : ℝ` such that for a.e. `α ∈ Ioi 0` with
  -- `2 * δ < (volume {y | α < u y}).toReal`, `{y | α < fm y} =ᵐ (a_δ + ·) '' setSymmRearr {y | α < fm y}`!
  have hdelta_center : ∀ δ : ℝ, 0 < δ → δ < ρ →
      ∃ a : ℝ, ∀ᵐ α ∂μ, 2 * δ < (volume {y : ℝ | α < u y}).toReal →
        {y : ℝ | α < fm y} =ᵐ[volume] ((a + ·) '' setSymmRearr {y : ℝ | α < fm y}) := by
    intro δ hδ0 hδρ
    -- Choose `β₀ = u (ρ - δ / 4) > 0`: for `β ∈ Ioo 0 β₀`, `2ρ - δ < vol {u > β} ≤ 2ρ`
    set β₀ := u (ρ - δ / 4)
    have hβ₀_pos : 0 < β₀ := hu_pos_on (ρ - δ / 4) (by rw [abs_of_pos (by linarith)]; linarith)
    -- Choose `γ₁ = conv u u ρ`, `γ₂ = conv u u (ρ - δ / 4)`: `0 < γ₁ < γ₂`
    set γ₁ := conv u u ρ
    set γ₂ := conv u u (ρ - δ / 4)
    have hγ₁_pos : 0 < γ₁ := by
      have h2 := huu_strict ρ (3 * ρ / 2) hρ_pos.le (by linarith) (by linarith)
      linarith [huu_dens.2.1 (3 * ρ / 2)]
    have hγ₁_lt_γ₂ : γ₁ < γ₂ := huu_strict (ρ - δ / 4) ρ (by linarith) (by linarith) (by linarith)
    -- `Ioo 0 β₀ ×ˢ Ioo γ₁ γ₂` has positive `(μ.prod μ)` measure!
    have hbox_pos : 0 < (μ.prod μ) (Ioo 0 β₀ ×ˢ Ioo γ₁ γ₂) := by
      rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]
      have h1 : Ioo 0 β₀ ∩ Ioi 0 = Ioo 0 β₀ := inter_eq_left.mpr fun x hx => hx.1
      have h2 : Ioo γ₁ γ₂ ∩ Ioi 0 = Ioo γ₁ γ₂ := inter_eq_left.mpr fun x hx => hγ₁_pos.trans hx.1
      rw [h1, h2, Real.volume_Ioo, Real.volume_Ioo]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    -- Pick `(β, γ) ∈ Ioo 0 β₀ ×ˢ Ioo γ₁ γ₂` satisfying `hae_bc_a`!
    have hex_bc : ∃ bc ∈ Ioo 0 β₀ ×ˢ Ioo γ₁ γ₂, ∀ᵐ α ∂μ,
        tripleSetI {y | α < fm y} {z | bc.1 < gm z} {x | bc.2 < H x} =
        tripleSetI (setSymmRearr {y | α < fm y}) (setSymmRearr {z | bc.1 < gm z}) (setSymmRearr {x | bc.2 < H x}) := by
      by_contra hnone
      have hsub : Ioo 0 β₀ ×ˢ Ioo γ₁ γ₂ ⊆
          {bc : ℝ × ℝ | ¬ ∀ᵐ α ∂μ,
            tripleSetI {y | α < fm y} {z | bc.1 < gm z} {x | bc.2 < H x} =
            tripleSetI (setSymmRearr {y | α < fm y}) (setSymmRearr {z | bc.1 < gm z}) (setSymmRearr {x | bc.2 < H x})} :=
        fun bc hbc h => hnone ⟨bc, hbc, h⟩
      have hzero : (μ.prod μ) {bc : ℝ × ℝ | ¬ ∀ᵐ α ∂μ,
          tripleSetI {y | α < fm y} {z | bc.1 < gm z} {x | bc.2 < H x} =
          tripleSetI (setSymmRearr {y | α < fm y}) (setSymmRearr {z | bc.1 < gm z}) (setSymmRearr {x | bc.2 < H x})} = 0 :=
        ae_iff.mp hae_bc_a
      exact not_lt_of_ge (hzero ▸ measure_mono hsub) hbox_pos
    obtain ⟨⟨β, γ⟩, ⟨hβ_mem, hγ_mem⟩, hα_ae⟩ := hex_bc
    have hβ_pos : 0 < β := hβ_mem.1
    have hγ_pos : 0 < γ := hγ₁_pos.trans hγ_mem.1
    -- Measure bounds on `B_β = {gm > β}` and `C_γ = {H > γ}`
    have hB_fin : volume {z : ℝ | β < gm z} < ⊤ := superlevel_vol_lt_top hgm_m hgm_nn hgm_l1 hβ_pos
    have hC_fin : volume {x : ℝ | γ < H x} < ⊤ := superlevel_vol_lt_top hH_cont.measurable hH_dens.2.1 hH_dens.2.2.1 hγ_pos
    have hB_gt : 2 * ρ - δ < (volume {z : ℝ | β < gm z}).toReal := by
      rw [hvol_g β hβ_pos]
      have hsub : Ioo (-(ρ - δ / 4)) (ρ - δ / 4) ⊆ {z : ℝ | β < u z} := fun z hz => by
        have hlt : |z| < ρ - δ / 4 := abs_lt.mpr hz
        have huz : u z = u |z| := by
          rcases le_or_gt 0 z with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hu_sd.1 z]
        show β < u z; rw [huz]
        exact hβ_mem.2.trans_le (hu_sd.2 (Set.mem_Ici.mpr (abs_nonneg z)) (Set.mem_Ici.mpr (by linarith)) hlt.le)
      have hle := ENNReal.toReal_mono (superlevel_vol_lt_top hu_cont.measurable hu.2.1 hu.2.2.1 hβ_pos).ne (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
    have hB_le : (volume {z : ℝ | β < gm z}).toReal ≤ 2 * ρ := by
      rw [hvol_g β hβ_pos]; exact hvol_u_le β hβ_pos
    have hC_gt : 2 * ρ - δ < (volume {x : ℝ | γ < H x}).toReal := by
      rw [hvol_H γ hγ_pos]
      have hsub : Ioo (-(ρ - δ / 4)) (ρ - δ / 4) ⊆ {x : ℝ | γ < conv u u x} := fun x hx => by
        have hlt : |x| < ρ - δ / 4 := abs_lt.mpr hx
        have hux : conv u u x = conv u u |x| := by
          rcases le_or_gt 0 x with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, huu_sd.1 x]
        show γ < conv u u x; rw [hux]
        exact hγ_mem.2.trans_le (huu_sd.2 (Set.mem_Ici.mpr (abs_nonneg x)) (Set.mem_Ici.mpr (by linarith)) hlt.le)
      have hle := ENNReal.toReal_mono (superlevel_vol_lt_top huu_cont.measurable huu_dens.2.1 huu_dens.2.2.1 hγ_pos).ne (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
    have hC_le : (volume {x : ℝ | γ < H x}).toReal ≤ 2 * ρ := by
      rw [hvol_H γ hγ_pos]
      have hsub : {x : ℝ | γ < conv u u x} ⊆ Icc (-ρ) ρ := fun x hx => by
        apply abs_le.mp; by_contra hgt; push Not at hgt
        have hux : conv u u x = conv u u |x| := by
          rcases le_or_gt 0 x with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, huu_sd.1 x]
        have hle : conv u u x ≤ γ₁ := by
          rw [hux]; exact huu_sd.2 (Set.mem_Ici.mpr hρ_pos.le) (Set.mem_Ici.mpr (abs_nonneg x)) hgt.le
        linarith [hγ_mem.1, show γ < conv u u x from hx]
      have hle := ENNReal.toReal_mono (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono hsub)
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
    have hB_pos : 0 < volume {z : ℝ | β < gm z} := by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, ENNReal.toReal_zero] at hB_gt; linarith
    have hC_pos : 0 < volume {x : ℝ | γ < H x} := by
      by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
      rw [h0, ENNReal.toReal_zero] at hC_gt; linarith
    -- For every `α` in `hα_ae` with `2δ < vol {u > α}`, Burchard gives `(a, b, c)` with `c = a + b`!
    -- Pick one witness `α₀` with `2δ < vol {u > α₀}` to fix `(b₀, c₀)` and set `a₀ = c₀ - b₀`.
    -- Actually, since `Ioo 0 β₀` has positive `μ`-measure and every `α ∈ Ioo 0 β₀` has `vol {u > α} > 2ρ - δ > 2δ`?
    -- Wait: `2ρ - δ > 2δ` needs `3δ < 2ρ`, which might not hold for `δ` close to `ρ`!
    -- Instead, just pick `α_cut := u ((δ + ρ) / 2) > 0`! Every `α ∈ Ioo 0 α_cut` has `vol {u > α} ≥ δ + ρ > 2δ`!
    set α_cut := u ((δ + ρ) / 2)
    have hα_cut_pos : 0 < α_cut := hu_pos_on ((δ + ρ) / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    have hα_vol_gt : ∀ α ∈ Ioo 0 α_cut, 2 * δ < (volume {y : ℝ | α < u y}).toReal := fun α hα => by
      have hsub : Ioo (-((δ + ρ) / 2)) ((δ + ρ) / 2) ⊆ {y : ℝ | α < u y} := fun y hy => by
        have hlt : |y| < (δ + ρ) / 2 := abs_lt.mpr hy
        have huy : u y = u |y| := by
          rcases le_or_gt 0 y with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hu_sd.1 y]
        show α < u y; rw [huy]
        exact hα.2.trans_le (hu_sd.2 (Set.mem_Ici.mpr (abs_nonneg y)) (Set.mem_Ici.mpr (by linarith)) hlt.le)
      have hle := ENNReal.toReal_mono (superlevel_vol_lt_top hu_cont.measurable hu.2.1 hu.2.2.1 hα.1).ne (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
    have hex_α0 : ∃ α₀ ∈ Ioo 0 α_cut,
        tripleSetI {y | α₀ < fm y} {z | β < gm z} {x | γ < H x} =
        tripleSetI (setSymmRearr {y | α₀ < fm y}) (setSymmRearr {z | β < gm z}) (setSymmRearr {x | γ < H x}) := by
      by_contra hnone
      have hsub : Ioo 0 α_cut ⊆ {α : ℝ |
          tripleSetI {y | α < fm y} {z | β < gm z} {x | γ < H x} ≠
          tripleSetI (setSymmRearr {y | α < fm y}) (setSymmRearr {z | β < gm z}) (setSymmRearr {x | γ < H x})} :=
        fun α hα h => hnone ⟨α, hα, h⟩
      have hpos : 0 < μ (Ioo 0 α_cut) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.mpr (fun (x : ℝ) (hx : x ∈ Ioo 0 α_cut) => hx.1), Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact not_lt_of_ge ((ae_iff.mp hα_ae) ▸ measure_mono hsub) hpos
    obtain ⟨α₀, hα₀_mem, hα₀_eq⟩ := hex_α0
    have happly : ∀ α > 0, 2 * δ < (volume {y : ℝ | α < u y}).toReal →
        tripleSetI {y | α < fm y} {z | β < gm z} {x | γ < H x} =
        tripleSetI (setSymmRearr {y | α < fm y}) (setSymmRearr {z | β < gm z}) (setSymmRearr {x | γ < H x}) →
        ∃ a b c : ℝ, c = a + b ∧
          ({y : ℝ | α < fm y} : Set ℝ) =ᵐ[volume] ((a + ·) '' setSymmRearr {y : ℝ | α < fm y}) ∧
          ({z : ℝ | β < gm z} : Set ℝ) =ᵐ[volume] ((b + ·) '' setSymmRearr {z : ℝ | β < gm z}) ∧
          ({x : ℝ | γ < H x} : Set ℝ) =ᵐ[volume] ((c + ·) '' setSymmRearr {x : ℝ | γ < H x}) := by
      intro α hα hvol_gt htri
      have hA_fin : volume {y : ℝ | α < fm y} < ⊤ := superlevel_vol_lt_top hfm_m hfm_nn hfm_l1 hα
      have hA_gt : 2 * δ < (volume {y : ℝ | α < fm y}).toReal := by rwa [hvol_f α hα]
      have hA_le : (volume {y : ℝ | α < fm y}).toReal ≤ 2 * ρ := by rw [hvol_f α hα]; exact hvol_u_le α hα
      have hA_pos : 0 < volume {y : ℝ | α < fm y} := by
        by_contra h0; rw [not_lt, nonpos_iff_eq_zero] at h0
        rw [h0, ENNReal.toReal_zero] at hA_gt; linarith
      refine burch.eq_implies_translates
        (measurableSet_lt measurable_const hfm_m) (measurableSet_lt measurable_const hgm_m)
        (measurableSet_lt measurable_const hH_cont.measurable)
        hA_pos hA_fin hB_pos hB_fin hC_pos hC_fin ?_ ?_ htri
      · rw [abs_lt]; constructor <;> linarith
      · linarith
    obtain ⟨a₀, b₀, c₀, hc₀_eq, _, hB₀_ae, hC₀_ae⟩ := happly α₀ hα₀_mem.1 (hα_vol_gt α₀ hα₀_mem) hα₀_eq
    refine ⟨a₀, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hα_ae] with α hα htri hvol_gt
    obtain ⟨a, b, c, hc_eq, hA_ae, hB_ae, hC_ae⟩ := happly α hα hvol_gt htri
    -- By uniqueness of interval center, `b = b₀` and `c = c₀`, so `a = a₀`!
    have hb_eq : b = b₀ := by
      have h1 : ((b + ·) '' setSymmRearr {z : ℝ | β < gm z}) =ᵐ[volume]
          ((b₀ + ·) '' setSymmRearr {z : ℝ | β < gm z}) := hB_ae.symm.trans hB₀_ae
      unfold setSymmRearr at h1
      rw [image_add_Ioo, image_add_Ioo] at h1
      exact center_eq_of_Ioo_ae_eq (by linarith) h1
    have hc_eq' : c = c₀ := by
      have h1 : ((c + ·) '' setSymmRearr {x : ℝ | γ < H x}) =ᵐ[volume]
          ((c₀ + ·) '' setSymmRearr {x : ℝ | γ < H x}) := hC_ae.symm.trans hC₀_ae
      unfold setSymmRearr at h1
      rw [image_add_Ioo, image_add_Ioo] at h1
      exact center_eq_of_Ioo_ae_eq (by linarith) h1
    have ha_eq : a = a₀ := by linarith
    rwa [ha_eq] at hA_ae
  -- Step 5: Take `δ_n = ρ / (n + 2) ↓ 0`, show all centers `a_n` equal `a_0`, and recover `fm =ᵐ translate a_0 u`!
  have hseq : ∀ n : ℕ, ∃ a : ℝ, ∀ᵐ α ∂μ, 2 * (ρ / ((n : ℝ) + 2)) < (volume {y : ℝ | α < u y}).toReal →
      {y : ℝ | α < fm y} =ᵐ[volume] ((a + ·) '' setSymmRearr {y : ℝ | α < fm y}) := fun n =>
    hdelta_center (ρ / ((n : ℝ) + 2)) (by positivity) (by
      rw [div_lt_iff₀ (by positivity)]; nlinarith)
  choose a_seq ha_seq using hseq
  set a := a_seq 0
  have ha_const : ∀ n : ℕ, a_seq n = a := fun n => by
    -- Overlap on `Ioo 0 (u (3 * ρ / 4))`: every `α` there has `vol {u > α} ≥ 3ρ/2 > ρ = 2 * δ_0 ≥ 2 * δ_n`!
    set α_ov := u (3 * ρ / 4)
    have hα_ov_pos : 0 < α_ov := hu_pos_on (3 * ρ / 4) (by rw [abs_of_pos (by linarith)]; linarith)
    have hboth : ∀ᵐ α ∂μ,
        (2 * (ρ / ((0 : ℕ) + 2 : ℝ)) < (volume {y : ℝ | α < u y}).toReal →
          {y : ℝ | α < fm y} =ᵐ[volume] ((a + ·) '' setSymmRearr {y : ℝ | α < fm y})) ∧
        (2 * (ρ / ((n : ℝ) + 2)) < (volume {y : ℝ | α < u y}).toReal →
          {y : ℝ | α < fm y} =ᵐ[volume] ((a_seq n + ·) '' setSymmRearr {y : ℝ | α < fm y})) :=
      (ha_seq 0).and (ha_seq n)
    have hex : ∃ α ∈ Ioo 0 α_ov,
        (2 * (ρ / ((0 : ℕ) + 2 : ℝ)) < (volume {y : ℝ | α < u y}).toReal →
          {y : ℝ | α < fm y} =ᵐ[volume] ((a + ·) '' setSymmRearr {y : ℝ | α < fm y})) ∧
        (2 * (ρ / ((n : ℝ) + 2)) < (volume {y : ℝ | α < u y}).toReal →
          {y : ℝ | α < fm y} =ᵐ[volume] ((a_seq n + ·) '' setSymmRearr {y : ℝ | α < fm y})) := by
      by_contra hnone
      have hsub : Ioo 0 α_ov ⊆ {α : ℝ |
          ¬ ((2 * (ρ / ((0 : ℕ) + 2 : ℝ)) < (volume {y : ℝ | α < u y}).toReal →
              {y : ℝ | α < fm y} =ᵐ[volume] ((a + ·) '' setSymmRearr {y : ℝ | α < fm y})) ∧
            (2 * (ρ / ((n : ℝ) + 2)) < (volume {y : ℝ | α < u y}).toReal →
              {y : ℝ | α < fm y} =ᵐ[volume] ((a_seq n + ·) '' setSymmRearr {y : ℝ | α < fm y})))} :=
        fun α hα h => hnone ⟨α, hα, h⟩
      have hpos : 0 < μ (Ioo 0 α_ov) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
            inter_eq_left.mpr (fun (x : ℝ) (hx : x ∈ Ioo 0 α_ov) => hx.1), Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      exact not_lt_of_ge ((ae_iff.mp hboth) ▸ measure_mono hsub) hpos
    obtain ⟨α, hα_mem, h0, hn⟩ := hex
    have hvol_gt : 3 * ρ / 2 ≤ (volume {y : ℝ | α < u y}).toReal := by
      have hsub : Ioo (-(3 * ρ / 4)) (3 * ρ / 4) ⊆ {y : ℝ | α < u y} := fun y hy => by
        have hlt : |y| < 3 * ρ / 4 := abs_lt.mpr hy
        have huy : u y = u |y| := by
          rcases le_or_gt 0 y with h | h
          · rw [abs_of_nonneg h]
          · rw [abs_of_neg h, hu_sd.1 y]
        show α < u y; rw [huy]
        exact hα_mem.2.trans_le (hu_sd.2 (Set.mem_Ici.mpr (abs_nonneg y)) (Set.mem_Ici.mpr (by linarith)) hlt.le)
      have hle := ENNReal.toReal_mono (superlevel_vol_lt_top hu_cont.measurable hu.2.1 hu.2.2.1 hα_mem.1).ne (measure_mono hsub)
      rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hle; linarith
    have hgt0 : 2 * (ρ / ((0 : ℕ) + 2 : ℝ)) < (volume {y : ℝ | α < u y}).toReal := by
      push_cast; linarith
    have hgtn : 2 * (ρ / ((n : ℝ) + 2)) < (volume {y : ℝ | α < u y}).toReal := by
      have hdiv : ρ / ((n : ℝ) + 2) ≤ ρ / 2 :=
        div_le_div_of_nonneg_left hρ_pos.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
    have h1 := (hn hgtn).symm.trans (h0 hgt0)
    unfold setSymmRearr at h1
    rw [image_add_Ioo, image_add_Ioo] at h1
    exact center_eq_of_Ioo_ae_eq (by rw [hvol_f α hα_mem.1]; linarith) h1
  -- Conclude `∀ᵐ α ∂μ, {fm > α} =ᵐ {translate a u > α}`!
  have hall_lev : ∀ᵐ α ∂μ, {y : ℝ | α < fm y} =ᵐ[volume] {y : ℝ | α < translate a u y} := by
    have hcnt : ∀ᵐ α ∂μ, ∀ n : ℕ, 2 * (ρ / ((n : ℝ) + 2)) < (volume {y : ℝ | α < u y}).toReal →
        {y : ℝ | α < fm y} =ᵐ[volume] ((a + ·) '' setSymmRearr {y : ℝ | α < fm y}) := by
      rw [ae_all_iff]
      intro n
      have := ha_seq n
      rwa [ha_const n] at this
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hcnt] with α hα hα_n
    by_cases hvol0 : volume {y : ℝ | α < u y} = 0
    · -- Both `{fm > α}` and `{translate a u > α}` are null sets!
      have h1 : volume {y : ℝ | α < fm y} = 0 := by rw [hvol_f α hα, hvol0]
      have h2 : volume {y : ℝ | α < translate a u y} = 0 := by
        have hpre : {y : ℝ | α < translate a u y} = (fun y => y - a) ⁻¹' {y : ℝ | α < u y} := rfl
        rw [hpre, (measurePreserving_sub_right volume a).measure_preimage
          (measurableSet_lt measurable_const hu_cont.measurable).nullMeasurableSet, hvol0]
      rw [MeasureTheory.ae_eq_set]
      exact ⟨measure_mono_null diff_subset h1, measure_mono_null diff_subset h2⟩
    · have hvol_pos : 0 < (volume {y : ℝ | α < u y}).toReal :=
        ENNReal.toReal_pos hvol0 (superlevel_vol_lt_top hu_cont.measurable hu.2.1 hu.2.2.1 hα).ne
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * ρ / (volume {y : ℝ | α < u y}).toReal)
      have hgt : 2 * (ρ / ((n : ℝ) + 2)) < (volume {y : ℝ | α < u y}).toReal := by
        have h1 : 2 * ρ / (volume {y : ℝ | α < u y}).toReal < (n : ℝ) + 2 := by linarith
        have h2 := (div_lt_iff₀ hvol_pos).mp h1
        have h3 : 2 * ρ < (volume {y : ℝ | α < u y}).toReal * ((n : ℝ) + 2) := by linarith
        rw [show 2 * (ρ / ((n : ℝ) + 2)) = 2 * ρ / ((n : ℝ) + 2) by ring]
        exact (div_lt_iff₀ (by positivity)).mpr h3
      have hA_eq := hα_n n hgt
      -- And `(a + ·) '' setSymmRearr {fm > α} =ᵐ {translate a u > α}`!
      have hu_ae := symmDecr_superlevel_ae_eq hu_sd (superlevel_vol_lt_top hu_cont.measurable hu.2.1 hu.2.2.1 hα)
      have htrans_ae : ((a + ·) '' setSymmRearr {y : ℝ | α < u y}) =ᵐ[volume] {y : ℝ | α < translate a u y} := by
        have hpre : (a + ·) '' setSymmRearr {y : ℝ | α < u y} =
            (fun y => y - a) ⁻¹' setSymmRearr {y : ℝ | α < u y} := by
          ext y; simp only [mem_image, mem_preimage]
          constructor
          · rintro ⟨z, hz, rfl⟩; simpa using hz
          · intro hy; exact ⟨y - a, hy, by ring⟩
        have hpre2 : {y : ℝ | α < translate a u y} = (fun y => y - a) ⁻¹' {y : ℝ | α < u y} := rfl
        rw [hpre, hpre2]
        exact preimage_ae_eq_of_measurePreserving (measurePreserving_sub_right volume a) hu_ae.symm
      have hrearr_eq : setSymmRearr {y : ℝ | α < fm y} = setSymmRearr {y : ℝ | α < u y} := by
        unfold setSymmRearr; rw [hvol_f α hα]
      rw [hrearr_eq] at hA_eq
      exact hA_eq.trans htrans_ae
  refine ⟨a, ?_⟩
  have hfm_eq : fm =ᵐ[volume] translate a u :=
    ae_eq_of_ae_superlevel_ae_eq hfm_m (hu_cont.comp (continuous_id.sub continuous_const)).measurable
      hfm_nn (fun x => hu.2.1 (x - a)) hall_lev
  exact hfm_ae.symm.trans hfm_eq

/-- **Main Bridge for Handover Item 2**:
Derives the function-level `BurchardEquality riesz` from the cited set-level
`BurchardSetEquality` (Lemma 4 / Burchard 1996, Thm. 1) and `RieszEquimeasurable riesz`. -/
theorem burchardEquality_of_set {riesz : RieszRearrangement}
    (heq : RieszEquimeasurable riesz) (burch : BurchardSetEquality) :
    BurchardEquality riesz := by
  refine ⟨fun hf hf2 hg hg2 hu hu2 hu_sd hu_cont hρ_pos hu_bdd huu_strict hfr hgr hM_eq => ?_⟩
  have ha := exists_translate_of_burchard_set heq burch hf hf2 hg hg2 hu hu2 hu_sd hu_cont
    hρ_pos hu_bdd huu_strict hfr hgr hM_eq
  have hb := exists_translate_of_burchard_set heq burch hg hg2 hf hf2 hu hu2 hu_sd hu_cont
    hρ_pos hu_bdd huu_strict hgr hfr (by rwa [conv_comm])
  exact ⟨ha, hb⟩

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
