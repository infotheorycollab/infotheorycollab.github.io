import InfoTheory.PaperProofs.RenyiEpiOrderTwoLineSupport.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Shared `L²` and Convolution Algebra Helpers

Provides eta-expanded `Integrable` / `HasFiniteL2` combinators, triangle inequalities,
`L¹`/`L²` Cauchy–Schwarz on `I = [-3/4, 3/4]`, convolution `L¹` integrability, and
even-function convolution adjoint identities (`⟨f * g, h⟩ = ⟨f, g * h⟩`,
`⟨w * w, h * h⟩ = ‖w * h‖²`).
-/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.RenyiEpiOrderTwoLine

noncomputable section

lemma integrable_fun_mul {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    Integrable (fun x => f x * g x) volume :=
  hf.integrable_mul hg

lemma integrable_fun_add {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x => f x + g x) volume :=
  hf.add hg

lemma integrable_fun_sub {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x => f x - g x) volume :=
  hf.sub hg

lemma integrable_fun_const_mul {f : ℝ → ℝ} (c : ℝ) (hf : Integrable f volume) :
    Integrable (fun x => c * f x) volume :=
  hf.const_mul c

lemma hasFiniteL2_fun_add {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    HasFiniteL2 (fun x => f x + g x) :=
  hf.add hg

lemma hasFiniteL2_fun_sub {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    HasFiniteL2 (fun x => f x - g x) :=
  hf.sub hg

lemma hasFiniteL2_fun_const_mul {f : ℝ → ℝ} (c : ℝ) (hf : HasFiniteL2 f) :
    HasFiniteL2 (fun x => c * f x) :=
  hf.const_mul c

lemma measurePreserving_sub_left_vol (x : ℝ) :
    MeasurePreserving (fun y : ℝ => x - y) volume volume := by
  have hm := (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg volume)
  simpa only [Function.comp_def, ← sub_eq_add_neg] using hm

lemma hasFiniteL2_comp_sub_left {f : ℝ → ℝ} (hf : HasFiniteL2 f) (x : ℝ) :
    HasFiniteL2 (fun y => f (x - y)) :=
  hf.comp_measurePreserving (measurePreserving_sub_left_vol x)

lemma hasFiniteL2_comp_sub_right {f : ℝ → ℝ} (hf : HasFiniteL2 f) (x : ℝ) :
    HasFiniteL2 (fun y => f (y - x)) :=
  hf.comp_measurePreserving (measurePreserving_sub_right volume x)

lemma hasFiniteL2_comp_add_left {f : ℝ → ℝ} (hf : HasFiniteL2 f) (x : ℝ) :
    HasFiniteL2 (fun y => f (x + y)) :=
  hf.comp_measurePreserving (measurePreserving_add_left volume x)

lemma hasFiniteL2_comp_add_right {f : ℝ → ℝ} (hf : HasFiniteL2 f) (x : ℝ) :
    HasFiniteL2 (fun y => f (y + x)) :=
  hf.comp_measurePreserving (measurePreserving_add_right volume x)

lemma hasFiniteL2_abs {f : ℝ → ℝ} (hf : HasFiniteL2 f) :
    HasFiniteL2 (fun x => |f x|) := by
  have hm : AEStronglyMeasurable (fun x => |f x|) volume := by
    simpa only [Real.norm_eq_abs] using hf.aestronglyMeasurable.norm
  rw [HasFiniteL2, memLp_two_iff_integrable_sq hm]
  simpa only [sq_abs] using hf.integrable_sq

lemma l2Sq_add {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    l2Sq (fun x => f x + g x) = l2Sq f + 2 * l2Inner f g + l2Sq g := by
  unfold l2Sq l2Inner
  have hff := hf.integrable_sq
  have hgg := hg.integrable_sq
  have hfg := integrable_fun_mul hf hg
  have hexp : (fun x => (f x + g x) ^ 2) = fun x => (f x) ^ 2 + 2 * (f x * g x) + (g x) ^ 2 := by
    ext x; ring
  rw [hexp, integral_add (integrable_fun_add hff (integrable_fun_const_mul 2 hfg)) hgg,
      integral_add hff (integrable_fun_const_mul 2 hfg), integral_const_mul]

lemma l2Sq_sub {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    l2Sq (fun x => f x - g x) = l2Sq f - 2 * l2Inner f g + l2Sq g := by
  unfold l2Sq l2Inner
  have hff := hf.integrable_sq
  have hgg := hg.integrable_sq
  have hfg := integrable_fun_mul hf hg
  have hexp : (fun x => (f x - g x) ^ 2) = fun x => (f x) ^ 2 - 2 * (f x * g x) + (g x) ^ 2 := by
    ext x; ring
  rw [hexp, integral_add (integrable_fun_sub hff (integrable_fun_const_mul 2 hfg)) hgg,
      integral_sub hff (integrable_fun_const_mul 2 hfg), integral_const_mul]

lemma l2Norm_add_le {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    l2Norm (fun x => f x + g x) ≤ l2Norm f + l2Norm g := by
  have hcs := l2Inner_le_mul_l2Norm hf hg
  have hle : l2Inner f g ≤ l2Norm f * l2Norm g := (le_abs_self _).trans hcs
  have hsq : l2Sq (fun x => f x + g x) ≤ (l2Norm f + l2Norm g) ^ 2 := by
    rw [l2Sq_add hf hg]
    nlinarith [l2Norm_sq f, l2Norm_sq g]
  rw [l2Norm]
  calc Real.sqrt (l2Sq (fun x => f x + g x))
      ≤ Real.sqrt ((l2Norm f + l2Norm g) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = l2Norm f + l2Norm g := Real.sqrt_sq (add_nonneg (l2Norm_nonneg f) (l2Norm_nonneg g))

lemma l2Norm_sub_le {f g : ℝ → ℝ} (hf : HasFiniteL2 f) (hg : HasFiniteL2 g) :
    l2Norm (fun x => f x - g x) ≤ l2Norm f + l2Norm g := by
  have hneg : HasFiniteL2 (fun x => -g x) := hg.neg
  have heq : (fun x => f x - g x) = fun x => f x + (-g x) := by ext x; ring
  rw [heq]
  have h1 := l2Norm_add_le hf hneg
  have hn : l2Norm (fun x => -g x) = l2Norm g := by
    unfold l2Norm l2Sq; congr 1; congr 1; ext x; ring
  rwa [hn] at h1

lemma l2Norm_smul (c : ℝ) (f : ℝ → ℝ) :
    l2Norm (fun x => c * f x) = |c| * l2Norm f := by
  unfold l2Norm l2Sq
  have h1 : (fun x => (c * f x) ^ 2) = fun x => c ^ 2 * (f x) ^ 2 := by ext x; ring
  rw [h1, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma volume_I : (volume I).toReal = L := by
  unfold I L
  rw [Real.volume_Icc]
  norm_num

lemma measurableSet_I : MeasurableSet I := measurableSet_Icc

lemma integrable_ind_I : Integrable (I.indicator (fun _ => (1 : ℝ))) volume :=
  (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_I

lemma hasFiniteL2_ind_I : HasFiniteL2 (I.indicator (fun _ => (1 : ℝ))) := by
  rw [HasFiniteL2, memLp_two_iff_integrable_sq (aestronglyMeasurable_const.indicator measurableSet_I)]
  have hsq : (fun x => (I.indicator (fun _ => (1 : ℝ)) x) ^ 2) = I.indicator (fun _ => (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ I <;> simp [hx]
  rw [hsq]
  exact integrable_ind_I

/-- Cauchy–Schwarz on `I`: if `h ∈ L²(ℝ)` vanishes outside `I`, then `h ∈ L¹(ℝ)` and
`∫ |h| ≤ √L ‖h‖`. -/
lemma l1_le_sqrt_L_mul_l2Norm {h : ℝ → ℝ} (hh : HasFiniteL2 h) (hsupp : ∀ x, x ∉ I → h x = 0) :
    Integrable h volume ∧ ∫ x, |h x| ≤ Real.sqrt L * l2Norm h := by
  have hmul : Integrable (fun x => I.indicator (fun _ => (1 : ℝ)) x * h x) volume :=
    integrable_fun_mul hasFiniteL2_ind_I hh
  have heq : (fun x => I.indicator (fun _ => (1 : ℝ)) x * h x) = h := by
    ext x; by_cases hx : x ∈ I <;> simp [hx, hsupp]
  have hint : Integrable h volume := heq ▸ hmul
  refine ⟨hint, ?_⟩
  have habs_l2 : HasFiniteL2 (fun x => |h x|) := hasFiniteL2_abs hh
  have hcs := l2Inner_le_mul_l2Norm hasFiniteL2_ind_I habs_l2
  have hinner_eq : l2Inner (I.indicator (fun _ => (1 : ℝ))) (fun x => |h x|) = ∫ x, |h x| := by
    unfold l2Inner
    congr 1; ext x; by_cases hx : x ∈ I <;> simp [hx, hsupp]
  have hind_norm : l2Norm (I.indicator (fun _ => (1 : ℝ))) = Real.sqrt L := by
    unfold l2Norm l2Sq
    congr 1
    have hsq : (fun x => (I.indicator (fun _ => (1 : ℝ)) x) ^ 2) = I.indicator (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ I <;> simp [hx]
    rw [hsq, integral_indicator measurableSet_I, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, volume_I]
  have habs_norm : l2Norm (fun x => |h x|) = l2Norm h := by
    unfold l2Norm l2Sq; congr 1; congr 1; ext x; exact sq_abs (h x)
  rw [hinner_eq, hind_norm, habs_norm, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hcs
  exact hcs

/-- Convolution of two `L¹` functions is in `L¹`. -/
lemma integrable_conv_of_integrable {f g : ℝ → ℝ} (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (conv f g) volume := by
  have hp : Integrable (fun p : ℝ × ℝ => |f p.2| * |g p.1|) (volume.prod volume) := by
    simpa only [mul_comm, Real.norm_eq_abs] using hg.norm.mul_prod hf.norm
  have hprod : Integrable (fun p : ℝ × ℝ => |f p.2| * |g (p.1 - p.2)|) (volume.prod volume) :=
    (measurePreserving_sub_snd_prod.integrable_comp_emb subSndEquiv.measurableEmbedding).mpr hp
  have hmeas : AEStronglyMeasurable (conv f g) volume :=
    (hf.aestronglyMeasurable.comp_snd.mul
      ((hg.aestronglyMeasurable.comp_fst).comp_measurePreserving measurePreserving_sub_snd_prod)).integral_prod_right'
  refine hprod.integral_prod_left.mono' hmeas (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  calc |conv f g x| ≤ ∫ y, |f y * g (x - y)| := abs_integral_le_integral_abs
    _ = ∫ y, |f y| * |g (x - y)| := by congr 1; ext y; exact abs_mul _ _

/-- Convolution adjoint for even `g`: `⟨f * g, h⟩ = ⟨f, g * h⟩` when `f, g, h ∈ L¹ ∩ L²`. -/
lemma l2Inner_conv_right_even {f g h : ℝ → ℝ}
    (hf1 : Integrable f volume) (hg1 : Integrable g volume) (_hh1 : Integrable h volume)
    (_hf2 : HasFiniteL2 f) (hg2 : HasFiniteL2 g) (hh2 : HasFiniteL2 h)
    (hge : IsEvenFn g) :
    l2Inner (conv f g) h = l2Inner f (conv g h) := by
  have hprod_int : Integrable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2) * h p.1) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2 * g (p.1 - p.2) * h p.1)
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.2) (volume.prod volume) :=
        hf1.aestronglyMeasurable.comp_snd
      have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => g (p.1 - p.2)) (volume.prod volume) :=
        (hg2.aestronglyMeasurable.comp_fst).comp_measurePreserving measurePreserving_sub_snd_prod
      have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => h p.1) (volume.prod volume) :=
        hh2.aestronglyMeasurable.comp_fst
      exact (h1.mul h2).mul h3
    rw [integrable_prod_iff hmeas]
    have hfg_l2 : HasFiniteL2 (conv (fun y => |f y|) (fun z => |g z|)) :=
      hasFiniteL2_conv (by simpa only [Real.norm_eq_abs] using hf1.norm) (hasFiniteL2_abs hg2)
    have hprod_abs := integrable_prod_abs_mul_sq hf1 hg2
    have hae_fg : ∀ᵐ x ∂volume, Integrable (fun y => |f y| * (g (x - y)) ^ 2) volume :=
      hprod_abs.prod_right_ae
    have hae_int : ∀ᵐ x ∂volume, Integrable (fun y => f y * g (x - y) * h x) volume := by
      filter_upwards [hae_fg] with x hx
      have hmeas_y : AEStronglyMeasurable (fun y => f y * g (x - y)) volume :=
        hf1.aestronglyMeasurable.mul (hasFiniteL2_comp_sub_left hg2 x).aestronglyMeasurable
      have hfg_x : Integrable (fun y => f y * g (x - y)) volume := by
        refine (hf1.norm.add hx).mono' hmeas_y (ae_of_all _ fun y => ?_)
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
        have : |g (x - y)| ≤ 1 + (g (x - y)) ^ 2 := by nlinarith [sq_abs (g (x - y))]
        nlinarith [abs_nonneg (f y)]
      exact hfg_x.mul_const (h x)
    refine ⟨hae_int, ?_⟩
    have hbd : Integrable (fun x => conv (fun y => |f y|) (fun z => |g z|) x * |h x|) volume :=
      integrable_fun_mul hfg_l2 (hasFiniteL2_abs hh2)
    refine hbd.mono' (hmeas.norm.integral_prod_right') (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have heq : ∫ y, ‖f y * g (x - y) * h x‖ =
        conv (fun y => |f y|) (fun z => |g z|) x * |h x| := by
      calc ∫ y, ‖f y * g (x - y) * h x‖
          = ∫ y, (|f y| * |g (x - y)|) * |h x| := by
            congr 1; ext y; simp only [Real.norm_eq_abs, abs_mul]
        _ = conv (fun y => |f y|) (fun z => |g z|) x * |h x| := by
            rw [integral_mul_const]; rfl
    exact le_of_eq heq
  unfold l2Inner conv
  have h1 : ∫ x, (∫ y, f y * g (x - y)) * h x = ∫ x, ∫ y, f y * g (x - y) * h x := by
    congr 1; ext x; rw [integral_mul_const]
  rw [h1, integral_integral_swap hprod_int]
  congr 1; ext y
  have h2 : ∫ x, f y * g (x - y) * h x = f y * ∫ x, g (x - y) * h x := by
    have : (fun x => f y * g (x - y) * h x) = fun x => f y * (g (x - y) * h x) := by ext x; ring
    rw [this, integral_const_mul]
  rw [h2]
  congr 1
  have h3 : ∫ x, g (x - y) * h x = ∫ u, g (y - u - y) * h (y - u) :=
    (integral_sub_left_eq_self (fun u => g (u - y) * h u) volume y).symm
  rw [h3]
  congr 1; ext u
  have : y - u - y = -u := by ring
  rw [this, hge u]

lemma l2Inner_conv_self_even {w h : ℝ → ℝ}
    (hw1 : Integrable w volume) (hw2 : HasFiniteL2 w) (hwe : IsEvenFn w)
    (hh1 : Integrable h volume) (hh2 : HasFiniteL2 h) (hhe : IsEvenFn h) :
    l2Inner (conv w w) (conv h h) = l2Sq (conv w h) := by
  have hwh1 : Integrable (conv w h) volume := integrable_conv_of_integrable hw1 hh1
  have hhh1 : Integrable (conv h h) volume := integrable_conv_of_integrable hh1 hh1
  have hassoc : conv w (conv h h) = conv (conv w h) h := by
    ext x
    unfold conv
    have hprod : Integrable (fun p : ℝ × ℝ => w p.1 * (h p.2 * h (x - p.1 - p.2)))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => w p.1 * (h p.2 * h (x - p.1 - p.2)))
          (volume.prod volume) := by
        have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => w p.1) (volume.prod volume) :=
          hw1.aestronglyMeasurable.comp_fst
        have h2 : AEStronglyMeasurable (fun p : ℝ × ℝ => h p.2) (volume.prod volume) :=
          hh1.aestronglyMeasurable.comp_snd
        have hmp : MeasurePreserving (fun p : ℝ × ℝ => (x - p.1 - p.2, p.2))
            (volume.prod volume) (volume.prod volume) :=
          measurePreserving_sub_snd_prod.comp
            (MeasurePreserving.prod (measurePreserving_sub_left_vol x) (MeasurePreserving.id volume))
        have h3 : AEStronglyMeasurable (fun p : ℝ × ℝ => h (x - p.1 - p.2)) (volume.prod volume) :=
          (hh2.aestronglyMeasurable.comp_fst).comp_measurePreserving hmp
        exact h1.mul (h2.mul h3)
      rw [integrable_prod_iff hmeas]
      have hae : ∀ y : ℝ, Integrable (fun z => w y * (h z * h (x - y - z))) volume := fun y =>
        integrable_fun_const_mul (w y) (integrable_fun_mul hh2 (hasFiniteL2_comp_sub_left hh2 (x - y)))
      refine ⟨ae_of_all _ hae, ?_⟩
      refine (hw1.norm.mul_const (l2Sq h)).mono' (hmeas.norm.integral_prod_right')
        (ae_of_all _ fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have h1 : ∫ z, ‖w y * (h z * h (x - y - z))‖ = |w y| * ∫ z, |h z| * |h ((x - y) - z)| := by
        simp_rw [Real.norm_eq_abs, abs_mul, integral_const_mul]
      rw [h1, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have h1' : HasFiniteL2 (fun z => |h z|) := hasFiniteL2_abs hh2
      have h2' : HasFiniteL2 (fun z => |h ((x - y) - z)|) :=
        hasFiniteL2_comp_sub_left h1' (x - y)
      have hcs := l2Inner_le_mul_l2Norm h1' h2'
      have hnn : 0 ≤ l2Inner (fun z => |h z|) (fun z => |h ((x - y) - z)|) :=
        integral_nonneg fun z => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      rw [abs_of_nonneg hnn] at hcs
      have hn1 : l2Norm (fun z => |h z|) = l2Norm h := by
        unfold l2Norm l2Sq; congr 1; congr 1; ext z; exact sq_abs (h z)
      have hn2 : l2Norm (fun z => |h ((x - y) - z)|) = l2Norm h := by
        unfold l2Norm l2Sq; congr 1
        have hsub := integral_sub_left_eq_self (fun u => |h u| ^ 2) volume (x - y)
        rw [hsub]; congr 1; ext z; exact sq_abs (h z)
      rw [hn1, hn2, ← sq, l2Norm_sq] at hcs
      exact hcs
    have hL : ∫ y, w y * ∫ z, h z * h (x - y - z) = ∫ y, ∫ z, w y * (h z * h (x - y - z)) := by
      congr 1; ext y; rw [integral_const_mul]
    rw [hL, integral_integral_swap hprod]
    have hR : ∫ y, (∫ z, w z * h (y - z)) * h (x - y) =
        ∫ u, (∫ z, w z * h (x - u - z)) * h u := by
      have := integral_sub_left_eq_self (fun u => (∫ z, w z * h (u - z)) * h (x - u)) volume x
      simpa only [sub_sub_cancel] using this.symm
    rw [hR]
    congr 1; ext u
    rw [← integral_mul_const]
    congr 1; ext z
    have hsub : x - z - u = x - u - z := by ring
    rw [hsub]; ring
  rw [l2Inner_conv_right_even hw1 hw1 hhh1 hw2 hw2 (hasFiniteL2_conv hh1 hh2) hwe,
      hassoc, l2Inner_comm, l2Inner_conv_right_even hwh1 hh1 hw1 (hasFiniteL2_conv hw1 hh2) hh2 hw2 hhe,
      conv_comm h w, l2Inner_self]

/-- Polarization identity (eq. (14)): for even `f, g ∈ L¹ ∩ L²`,
`‖f * g‖² = (J(f) + J(g) - ‖f * f - g * g‖²) / 2`. -/
lemma l2Sq_conv_eq_polar {f g : ℝ → ℝ}
    (hf1 : Integrable f volume) (hf2 : HasFiniteL2 f) (hfe : IsEvenFn f)
    (hg1 : Integrable g volume) (hg2 : HasFiniteL2 g) (hge : IsEvenFn g) :
    l2Sq (conv f g) = (J f + J g - l2Sq (fun x => conv f f x - conv g g x)) / 2 := by
  have hsq := l2Sq_sub (hasFiniteL2_conv hf1 hf2) (hasFiniteL2_conv hg1 hg2)
  rw [l2Inner_conv_self_even hf1 hf2 hfe hg1 hg2 hge] at hsq
  unfold J
  linarith

end

end InfoTheory.PaperProofs.RenyiEpiOrderTwoLine
