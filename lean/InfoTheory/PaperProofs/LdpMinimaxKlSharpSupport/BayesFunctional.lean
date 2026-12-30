import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.SemiBayes

/-!
# The posterior-risk functional as a continuous function of log-likelihood ratios
-/

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {J ι : Type*} [Fintype J] [Fintype ι]

/-- Total posterior mass. -/
noncomputable def gD (w : J → ℝ) (l : J → ℝ) : ℝ := ∑ j, w j * Real.exp (l j)

/-- Unnormalized posterior mean. -/
noncomputable def gS (w : J → ℝ) (h : J → ι → ℝ) (l : J → ℝ) (i : ι) : ℝ :=
  ∑ j, w j * Real.exp (l j) * h j i

/-- Optimal posterior loss as a function of the log-likelihood vector. -/
noncomputable def gF (w : J → ℝ) (h : J → ι → ℝ) (l : J → ℝ) : ℝ :=
  ∑ i, (∑ j, w j * Real.exp (l j) * (h j i * Real.log (h j i)) -
    (gS w h l i * Real.log (gS w h l i) - gS w h l i * Real.log (gD w l)))

variable {w : J → ℝ} {h : J → ι → ℝ}

lemma gD_pos (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (l : J → ℝ) : 0 < gD w l := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra hno; push Not at hno
    have : ∑ j, w j ≤ 0 := Finset.sum_nonpos fun j _ => hno j
    linarith
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le)
    ⟨j, Finset.mem_univ j, mul_pos hj (Real.exp_pos _)⟩

lemma gS_nonneg (hw : ∀ j, 0 ≤ w j) (hh : ∀ j i, 0 ≤ h j i) (l : J → ℝ) (i : ι) :
    0 ≤ gS w h l i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw j) (Real.exp_pos _).le) (hh j i)

lemma continuous_gF (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) : Continuous (gF w h) := by
  have hD : Continuous (gD w) := by unfold gD; fun_prop
  have hS : ∀ i, Continuous fun l => gS w h l i := fun i => by unfold gS; fun_prop
  have hL : Continuous fun l => Real.log (gD w l) := hD.log fun l => (gD_pos hw hw1 l).ne'
  have hSS : ∀ i, Continuous fun l => gS w h l i * Real.log (gS w h l i) := fun i =>
    Real.continuous_mul_log.comp (hS i)
  unfold gF
  refine continuous_finsetSum _ fun i _ => ?_
  exact Continuous.sub (continuous_finsetSum _ fun j _ => by fun_prop) ((hSS i).sub ((hS i).mul hL))

lemma sum_phi_expand (i : ι) (l : J → ℝ) (hh : ∀ j i, 0 ≤ h j i) {v : ℝ} (hv : 0 < v) :
    ∑ j, w j * Real.exp (l j) * phi (h j i) v =
      ∑ j, w j * Real.exp (l j) * (h j i * Real.log (h j i)) - gS w h l i * Real.log v -
        gS w h l i + gD w l * v := by
  simp only [gS, gD, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [phi_expand (hh j i) hv]; ring

/-- `gF` is a lower bound on the posterior loss of every action. -/
lemma gF_le (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hh : ∀ j i, 0 ≤ h j i) (l : J → ℝ)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    gF w h l ≤ ∑ j, w j * Real.exp (l j) * loss (h j) v := by
  have e : ∑ j, w j * Real.exp (l j) * loss (h j) v =
      ∑ i, ∑ j, w j * Real.exp (l j) * phi (h j i) (v i) := by
    simp only [loss, Finset.mul_sum]; exact Finset.sum_comm
  rw [e, gF]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sum_phi_expand i l hh (hv i)]
  have hD := gD_pos hw hw1 l
  have hS := gS_nonneg hw hh l i
  have h1 := phi_nonneg hS (mul_pos hD (hv i))
  rw [phi_expand hS (mul_pos hD (hv i)), Real.log_mul hD.ne' (hv i).ne'] at h1
  linarith

/-- The posterior-mean action plus `η` is `η`-optimal. -/
lemma gF_ge (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hh : ∀ j i, 0 ≤ h j i) (l : J → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∑ j, w j * Real.exp (l j) * loss (h j) (fun i => gS w h l i / gD w l + η) ≤
      gF w h l + gD w l * (Fintype.card ι * η) := by
  have e : ∑ j, w j * Real.exp (l j) * loss (h j) (fun i => gS w h l i / gD w l + η) =
      ∑ i, ∑ j, w j * Real.exp (l j) * phi (h j i) (gS w h l i / gD w l + η) := by
    simp only [loss, Finset.mul_sum]; exact Finset.sum_comm
  have hD := gD_pos hw hw1 l
  have hcard : gD w l * (Fintype.card ι * η) = ∑ _i : ι, gD w l * η := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [e, gF, hcard, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hS := gS_nonneg hw hh l i
  have hm0 : 0 ≤ gS w h l i / gD w l := div_nonneg hS hD.le
  rw [sum_phi_expand i l hh (by linarith)]
  rcases hS.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · have hm : 0 < gS w h l i / gD w l := div_pos hpos hD
    have h1 := Real.log_le_log hm (by linarith : gS w h l i / gD w l ≤ gS w h l i / gD w l + η)
    rw [Real.log_div hpos.ne' hD.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hS
    have h3 : gD w l * (gS w h l i / gD w l + η) = gS w h l i + gD w l * η := by field_simp
    rw [h3]; linarith

lemma gF_nonneg (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1) (hh : ∀ j i, 0 ≤ h j i) (l : J → ℝ) :
    0 ≤ gF w h l := by
  have hD := gD_pos hw hw1 l
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let η : ℝ := ε / (gD w l * (Fintype.card ι + 1))
  have hη : 0 < η := by positivity
  have h1 := gF_ge hw hw1 hh l hη
  have h2 : 0 ≤ ∑ j, w j * Real.exp (l j) * loss (h j) (fun i => gS w h l i / gD w l + η) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hw j) (Real.exp_pos _).le)
      (loss_nonneg (hh j) fun i => add_pos_of_nonneg_of_pos
        (div_nonneg (gS_nonneg hw hh l i) hD.le) hη)
  have h3 : gD w l * (Fintype.card ι * η) ≤ ε := by
    have : gD w l * (Fintype.card ι * η) = ε * (Fintype.card ι / (Fintype.card ι + 1)) := by
      simp only [η]; field_simp
    rw [this]
    have : (Fintype.card ι : ℝ) / (Fintype.card ι + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
