module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.Resolvent

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset
open scoped ComplexOrder MatrixOrder
variable {X J : Type} [Fintype X] [Fintype J]
variable {P : J → ℝ} {L : X → J → ℝ} {z : ℝ}

/-! Finite commuting reduction. At trial error z⁻¹, let qₓ(j) = (1+z λₓ(j))⁻¹ and
bₓ = E qₓ. The scalar comparison is E min(1,minₓ λₓ/bₓ).
The qₓ/r share of each weight guarantees enough normalization. The remaining
weight goes to a minimizer, including the residual outcome. -/

def share (z : ℝ) (l : ℝ) := (1+z*l)⁻¹

def base (P : J → ℝ) (l : J → ℝ) (z : ℝ) := ∑ j, P j * share z (l j)

def scalarMin (L : X → J → ℝ) (b : X → ℝ) (j : J) :=
  univ.inf' (univ_nonempty : (univ : Finset (Option X)).Nonempty)
    (fun i => i.elim 1 (fun x => L x j / b x))

def scalarCost (P : J → ℝ) (L : X → J → ℝ) (b : X → ℝ) :=
  ∑ j, P j * scalarMin L b j

theorem share_props {l : ℝ} (hz : 0 < z) (hl : 0 ≤ l) :
    0 < share z l ∧ share z l ≤ 1 ∧ l * share z l ≤ z⁻¹ := by
  unfold share
  exact ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith),by field_simp; linarith⟩

theorem base_pos (hp : law P) {l : J → ℝ} (hl : ∀ j, 0 ≤ l j) (hz : 0 < z) :
    0 < base P l z := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < P j := by
    by_contra! h
    have ht := sum_nonpos (s := univ) (fun j _ => h j)
    linarith [hp.2]
  exact sum_pos' (fun i _ => mul_nonneg (hp.1 i) (share_props hz (hl i)).1.le)
    ⟨j,mem_univ _,mul_pos hj (share_props hz (hl j)).1⟩

variable {b : X → ℝ}

omit [Fintype J] in
theorem scalarMin_spec (hl : ∀ x j, 0 ≤ L x j) (hb : ∀ x, 0 < b x) (j : J) :
    0 ≤ scalarMin L b j ∧ scalarMin L b j ≤ 1 ∧
    (∀ x, scalarMin L b j * b x ≤ L x j) ∧
    (scalarMin L b j = 1 ∨ ∃ x, L x j = scalarMin L b j * b x) := by
  let f (i : Option X) := i.elim 1 (fun x => L x j / b x)
  have hh (i : Option X) : scalarMin L b j ≤ f i := inf'_le _ (mem_univ i)
  refine ⟨le_inf' _ _ (by rintro (_|x) _; exact zero_le_one; exact div_nonneg (hl x j) (hb x).le),
    hh none,fun x => (le_div_iff₀ (hb x)).mp (hh (some x)),?_⟩
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty f
  cases i with
  | none => exact Or.inl hi
  | some x => exact Or.inr ⟨x,(div_eq_iff (hb x).ne').mp hi.symm⟩

omit [Fintype J] in
theorem scalarMin_intro {t : ℝ} {j : J} (hb : ∀ x, 0 < b x)
    (ht : t ≤ 1) (h : ∀ x, t * b x ≤ L x j) : t ≤ scalarMin L b j := by
  refine le_inf' _ _ ?_
  rintro (_|x) _
  · exact ht
  · exact (le_div_iff₀ (hb x)).mpr (h x)

omit [Fintype J] in
theorem scalar_allocation (hl : ∀ x j, 0 ≤ L x j) (hz : 0 < z) (hb : ∀ x, 0 < b x) (j : J) :
    ∃ w : X → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x, w x) ≤ 1 ∧
      1 - (∑ x, w x) ≤ scalarMin L b j ∧
      ∀ x, share z (L x j) / (Fintype.card X + 1 : ℝ) ≤ w x ∧
        (w x)^2 * L x j ≤ z⁻¹ * share z (L x j) + scalarMin L b j * b x := by
  classical
  let r : ℝ := Fintype.card X + 1
  let d x := share z (L x j) / r
  have hr : 1 ≤ r := by unfold r; simp
  have hd (x : X) : 0 ≤ d x := div_nonneg (share_props hz (hl x j)).1.le (zero_le_one.trans hr)
  have hs : ∑ x, d x ≤ 1 := by
    unfold d
    rw [← sum_div, div_le_iff₀ (zero_lt_one.trans_le hr), one_mul]
    apply (sum_le_sum (s := univ) (fun x _ => (share_props hz (hl x j)).2.1)).trans
    simp [r]
  obtain ⟨ht,_,_,ha⟩ := scalarMin_spec hl hb j
  have hk (x : X) :
      (d x)^2 * L x j ≤ z⁻¹ * share z (L x j) + scalarMin L b j * b x := by
    have hp := (share_props hz (hl x j)).1
    refine le_add_of_le_of_nonneg ?_ (mul_nonneg ht (hb x).le)
    calc
      _ ≤ (share z (L x j))^2 * L x j := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hd x) (div_le_self hp.le hr) _) (hl x j)
      _ = L x j * share z (L x j) * share z (L x j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (share_props hz (hl x j)).2.2 hp.le
  rcases ha with he|⟨i,hi⟩
  · exact ⟨d,hd,hs,by rw [he]; exact sub_le_self _ (sum_nonneg fun x _ => hd x),fun x => ⟨le_rfl,hk x⟩⟩
  let w x := d x + if x = i then (1-∑ y, d y) else 0
  have hw x : d x ≤ w x := le_add_of_nonneg_right (by split; exact sub_nonneg.mpr hs; exact le_rfl)
  have h₀ x := (hd x).trans (hw x)
  have he : ∑ x, w x = 1 := by simp [w,sum_add_distrib]
  refine ⟨w,h₀,he.le,by rw [he,sub_self]; exact ht,fun x => ⟨hw x,?_⟩⟩
  by_cases h : x = i
  · subst x
    have hl' := (single_le_sum (f := w) (fun x _ => h₀ x) (mem_univ i)).trans_eq he
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (share_props hz (hl i j)).1.le)
    rw [← hi]
    exact mul_le_of_le_one_left (hl i j) (pow_le_one₀ (h₀ i) hl')
  · simpa [w,h] using hk x

theorem calibration (hl : ∀ x j, 0 ≤ L x j) (hz : 0 < z) (hp : law P) :
    let b x := base P (L x) z
    let T := scalarCost P L b
    ∃ W : Partition X J, (∑ j, P j * (1 - ∑ x, W.w x j)) ≤ T ∧
      ∀ x, 0 < (∑ j, P j * W.w x j) ∧
        (∑ j, P j * ((W.w x j)^2 * L x j)) / (∑ j, P j * W.w x j) ≤
          (Fintype.card X + 1 : ℝ) * (z⁻¹ + T) := by
  let b x := base P (L x) z
  let T := scalarCost P L b
  have hb x : 0 < b x := base_pos hp (hl x) hz
  have ht : 0 ≤ T := sum_nonneg fun j _ => mul_nonneg (hp.1 j) (scalarMin_spec hl hb j).1
  choose w hw using scalar_allocation hl hz hb
  let W : Partition X J := ⟨fun x j => w j x,fun x j => (hw j).1 x,fun j => (hw j).2.1⟩
  refine ⟨W, sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hw j).2.2.1 (hp.1 j),fun x => ?_⟩
  let r := (Fintype.card X + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hu : b x / r ≤ ∑ j, P j * W.w x j := by
    unfold b base
    rw [sum_div]
    exact sum_le_sum fun j _ => by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ((hw j).2.2.2 x).1 (hp.1 j)
  have hd := (div_pos (hb x) hr).trans_le hu
  refine ⟨hd,(div_le_iff₀ hd).mpr ?_⟩
  calc
    _ ≤ ∑ j, P j * (z⁻¹ * share z (L x j) + scalarMin L b j * b x) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ((hw j).2.2.2 x).2 (hp.1 j)
    _ = z⁻¹ * b x + T * b x := by
      have he : b x = ∑ j, P j * share z (L x j) := rfl
      simp only [mul_add, sum_add_distrib]
      congr 1
      · rw [he,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      · unfold T scalarCost
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = r * (z⁻¹ + T) * (b x / r) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hu (mul_nonneg hr.le (add_nonneg (by positivity) ht))

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
