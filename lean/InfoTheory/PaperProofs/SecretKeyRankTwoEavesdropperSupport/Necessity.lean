import InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropperSupport.WeakBias

/-!
# Theorem 1, (ii) ⇒ (iii): Steps 2–5

`rankTwoTest_of_weakBias`: if the weak-bias inequality holds under every product tilt, `P_XY` is
dependent, and Eve's posteriors lie on a line `P_XY + t_z D`, then condition (iii) of Theorem 1
holds.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable {P : ProbDist (X × Y × Z)} {D : X → Y → ℝ} {t : Z → ℝ}

/-! ## Step 2: tilted laws -/

section Tilt

variable {l : X → ℝ} {r : Y → ℝ} (hl : ∀ x, 0 < l x) (hr : ∀ y, 0 < r y)

/-- `lᵀ D r`. -/
def tiltN (D : X → Y → ℝ) (l : X → ℝ) (r : Y → ℝ) : ℝ := ∑ x, ∑ y, l x * r y * D x y

/-- `v = lᵀDr / lᵀPr`. -/
noncomputable def tiltV (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (l : X → ℝ) (r : Y → ℝ) : ℝ :=
  tiltN D l r / tiltM P l r

/-- `D' = L (D − v P) R / M`. -/
noncomputable def tiltD (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (l : X → ℝ) (r : Y → ℝ)
    (x : X) (y : Y) : ℝ :=
  l x * r y * (D x y - tiltV P D l r * pxy P (x, y)) / tiltM P l r

/-- `t'_z = t_z / (1 + t_z v)`. -/
noncomputable def tiltT (P : ProbDist (X × Y × Z)) (D : X → Y → ℝ) (t : Z → ℝ) (l : X → ℝ)
    (r : Y → ℝ) (z : Z) : ℝ := t z / (1 + t z * tiltV P D l r)

lemma tilt_pxy (x : X) (y : Y) :
    pxy (tilt P l r hl hr) (x, y) = l x * r y * pxy P (x, y) / tiltM P l r := by
  show ∑ z, l x * r y * P.pmf (x, y, z) / tiltM P l r = _
  rw [← Finset.sum_div, ← Finset.mul_sum]; rfl

lemma tiltV_mul (hl : ∀ x, 0 < l x) (hr : ∀ y, 0 < r y) :
    tiltV P D l r * tiltM P l r = tiltN D l r :=
  div_mul_cancel₀ _ (tiltM_pos P hl hr).ne'

lemma pz_eq_sum2 (Q : ProbDist (X × Y × Z)) (z : Z) : pz Q z = ∑ x, ∑ y, Q.pmf (x, y, z) := by
  unfold pz; rw [Fintype.sum_prod_type]

lemma tilt_pz (h : PosteriorLine P D t) (z : Z) :
    pz (tilt P l r hl hr) z = pz P z * (1 + t z * tiltV P D l r) := by
  have hM := (tiltM_pos P hl hr).ne'
  rw [pz_eq_sum2]
  have e : ∀ x y, (tilt P l r hl hr).pmf (x, y, z) =
      (pz P z * (l x * r y * pxy P (x, y)) + pz P z * t z * (l x * r y * D x y)) /
        tiltM P l r := by
    intro x y
    show l x * r y * P.pmf (x, y, z) / tiltM P l r = _
    rw [h.line]; ring
  simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [div_eq_iff hM]
  have e1 : ∑ x, ∑ y, l x * r y * pxy P (x, y) = tiltM P l r := rfl
  have e2 : ∑ x, ∑ y, l x * r y * D x y = tiltN D l r := rfl
  simp only [mul_assoc] at e1 e2 ⊢
  rw [e1, e2, ← tiltV_mul (P := P) hl hr]
  ring

lemma tilt_pz_pos (z : Z) (hz : 0 < pz P z) : 0 < pz (tilt P l r hl hr) z := by
  have hM := tiltM_pos P hl hr
  rw [pz_eq_sum2] at hz ⊢
  have hnn : ∀ x y, 0 ≤ (tilt P l r hl hr).pmf (x, y, z) := fun x y => ProbDist.nonneg _ _
  refine lt_of_le_of_ne (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hnn x y) ?_
  intro h0
  have hzz : ∀ x y, P.pmf (x, y, z) = 0 := by
    intro x y
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
      Finset.sum_nonneg fun y _ => hnn x y)).1 h0.symm x (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hnn x y)).1 h1 y (Finset.mem_univ _)
    have h3 : l x * r y * P.pmf (x, y, z) / tiltM P l r = 0 := h2
    rw [div_eq_zero_iff] at h3
    rcases h3 with h3 | h3
    · exact (mul_eq_zero.mp h3).resolve_left (mul_pos (hl x) (hr y)).ne'
    · exact absurd h3 hM.ne'
  simp [hzz] at hz

include hl hr in
lemma tilt_den_pos (h : PosteriorLine P D t) (z : Z) (hz : 0 < pz P z) :
    0 < 1 + t z * tiltV P D l r := by
  have := tilt_pz_pos hl hr z hz
  rw [tilt_pz hl hr h] at this
  exact (mul_pos_iff_of_pos_left hz).1 this

/-- **Step 2.** The tilted source has the posterior line `(D', t')`. -/
lemma tilt_line (h : PosteriorLine P D t) :
    PosteriorLine (tilt P l r hl hr) (tiltD P D l r) (tiltT P D t l r) where
  line x y z := by
    have hM := (tiltM_pos P hl hr).ne'
    rw [tilt_pz hl hr h, tilt_pxy]
    show l x * r y * P.pmf (x, y, z) / tiltM P l r = _
    rw [h.line]
    rcases (pz_nonneg P z).eq_or_lt with h0 | hz
    · rw [← h0]; ring
    · have hd := (tilt_den_pos hl hr h z hz).ne'
      unfold tiltD tiltT
      field_simp
      ring
  supp x y h0 := by
    rw [tilt_pxy, div_eq_zero_iff] at h0
    have hp : pxy P (x, y) = 0 := by
      rcases h0 with h0 | h0
      · exact (mul_eq_zero.mp h0).resolve_left (mul_pos (hl x) (hr y)).ne'
      · exact absurd h0 (tiltM_pos P hl hr).ne'
    unfold tiltD
    rw [hp, h.supp x y hp]; ring
  sumD := by
    unfold tiltD
    simp only [← Finset.sum_div]
    rw [div_eq_zero_iff]; left
    have e : ∀ x y, l x * r y * (D x y - tiltV P D l r * pxy P (x, y)) =
        l x * r y * D x y - tiltV P D l r * (l x * r y * pxy P (x, y)) := fun x y => by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have e1 : ∑ x, ∑ y, l x * r y * pxy P (x, y) = tiltM P l r := rfl
    have e2 : ∑ x, ∑ y, l x * r y * D x y = tiltN D l r := rfl
    simp only [mul_assoc] at e1 e2 ⊢
    simp only [← Finset.mul_sum] at e1 e2 ⊢
    rw [e1, e2, tiltV_mul hl hr, sub_self]
  mean := by
    rw [← h.mean]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [tilt_pz hl hr h]
    rcases (pz_nonneg P z).eq_or_lt with h0 | hz
    · rw [← h0]; ring
    · have hd := (tilt_den_pos hl hr h z hz).ne'
      unfold tiltT; field_simp

/-- `Σ_z μ'_z t'_z² = F(v)`. -/
lemma tilt_F (h : PosteriorLine P D t) :
    ∑ z, pz (tilt P l r hl hr) z * tiltT P D t l r z ^ 2 = Fpost P t (tiltV P D l r) := by
  unfold Fpost
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tilt_pz hl hr h]
  rcases (pz_nonneg P z).eq_or_lt with h0 | hz
  · rw [← h0]; ring
  · have hd := (tilt_den_pos hl hr h z hz).ne'
    unfold tiltT; field_simp

/-- **Steps 1–2 combined.** Under the weak-bias inequality, `C' = κ' a' b'ᵀ` with
    `0 < κ' ≤ F(v)`, for every tilt whose honest law is dependent. -/
lemma tilt_step_one (hW : WeakBias P) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy (tilt P l r hl hr) (x, y) -
      pX (tilt P l r hl hr) x * pY (tilt P l r hl hr) y = 0) :
    ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ Fpost P t (tiltV P D l r) ∧ ∀ x y,
      pxy (tilt P l r hl hr) (x, y) - pX (tilt P l r hl hr) x * pY (tilt P l r hl hr) y =
        κ' * aD (tiltD P D l r) x * bD (tiltD P D l r) y := by
  have hline := tilt_line hl hr h
  refine step_one _ _ _ _ (fun f g => ?_) hdep
  have := hW l r hl hr f g
  rwa [covFG_eq, varPost_line hline, tilt_F hl hr h] at this

end Tilt

/-! ## Structured laws: explicit marginals of a tilt -/

section Structured

variable {κ : ℝ} {a : X → ℝ} {b : Y → ℝ} {l : X → ℝ} {r : Y → ℝ}
  (hl : ∀ x, 0 < l x) (hr : ∀ y, 0 < r y)

/-- `⟨f, g⟩`. -/
def ip {ι : Type*} [Fintype ι] (f g : ι → ℝ) : ℝ := ∑ i, f i * g i

lemma sum_ll (l : X → ℝ) (r : Y → ℝ) (A : X → ℝ) (B : Y → ℝ) :
    ∑ x, ∑ y, l x * r y * (A x * B y) = ip l A * ip r B := by
  unfold ip
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma pX_sum (P : ProbDist (X × Y × Z)) : ∑ x, pX P x = 1 := pxy_sum2 P

lemma pY_sum (P : ProbDist (X × Y × Z)) : ∑ y, pY P y = 1 := by
  unfold pY; rw [Finset.sum_comm]; exact pxy_sum2 P

variable (hP : ∀ x y, pxy P (x, y) = pX P x * pY P y + κ * a x * b y)

include hP

lemma str_M : tiltM P l r = ip l (pX P) * ip r (pY P) + κ * ip l a * ip r b := by
  unfold tiltM
  have : ∀ x y, l x * r y * pxy P (x, y) =
      l x * r y * (pX P x * pY P y) + κ * (l x * r y * (a x * b y)) := fun x y => by
    rw [hP]; ring
  simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.mul_sum]
  rw [sum_ll]
  have e : ∑ x, ∑ y, κ * (l x * r y * (a x * b y)) = κ * (ip l a * ip r b) := by
    rw [← sum_ll]; simp only [Finset.mul_sum]
  rw [e]; ring

lemma str_pX (x : X) : pX (tilt P l r hl hr) x =
    l x * (pX P x * ip r (pY P) + κ * a x * ip r b) / tiltM P l r := by
  show ∑ y, pxy (tilt P l r hl hr) (x, y) = _
  simp only [tilt_pxy, ← Finset.sum_div]
  congr 1
  unfold ip
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [hP]; ring

lemma str_pY (y : Y) : pY (tilt P l r hl hr) y =
    r y * (pY P y * ip l (pX P) + κ * b y * ip l a) / tiltM P l r := by
  show ∑ x, pxy (tilt P l r hl hr) (x, y) = _
  simp only [tilt_pxy, ← Finset.sum_div]
  congr 1
  unfold ip
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [hP]; ring

/-- The minor identity for `P'`: `C' = κ (l r / M²)(p⟨l,a⟩ − a⟨l,p⟩)(q⟨r,b⟩ − b⟨r,q⟩)`. -/
lemma str_C (x : X) (y : Y) :
    pxy (tilt P l r hl hr) (x, y) - pX (tilt P l r hl hr) x * pY (tilt P l r hl hr) y =
      κ * (l x * (pX P x * ip l a - a x * ip l (pX P))) *
        (r y * (pY P y * ip r b - b y * ip r (pY P))) / tiltM P l r ^ 2 := by
  have hM := (tiltM_pos P hl hr).ne'
  rw [str_pX hl hr hP, str_pY hl hr hP, tilt_pxy, hP]
  rw [div_mul_div_comm, div_sub_div _ _ hM (mul_ne_zero hM hM), div_eq_div_iff
    (mul_ne_zero hM (mul_ne_zero hM hM)) (pow_ne_zero 2 hM)]
  have := str_M (l := l) (r := r) hP
  linear_combination (l x * r y * (pX P x * pY P y + κ * a x * b y)) * tiltM P l r ^ 3 * this

end Structured

/-- `p⟨l,a⟩ − a⟨l,p⟩` is not identically zero when `a ≠ 0` sums to zero and `l > 0`. -/
lemma minor_ne {ι : Type*} [Fintype ι] {p a l : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (ha : ∑ i, a i = 0) (hane : ∃ i, a i ≠ 0) (hl : ∀ i, 0 < l i) :
    ∃ i, p i * ip l a - a i * ip l p ≠ 0 := by
  by_contra hno
  push Not at hno
  have hs : ∑ i, (p i * ip l a - a i * ip l p) = 0 := Finset.sum_eq_zero fun i _ => hno i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hp, ha] at hs
  have hla : ip l a = 0 := by linarith
  have hlp : 0 < ip l p := by
    have : ∃ i, 0 < p i := by
      by_contra hc; push_neg at hc
      have : ∑ i, p i ≤ 0 := Finset.sum_nonpos fun i _ => hc i
      linarith
    obtain ⟨i, hi⟩ := this
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hl j).le (hp0 j))
      ⟨i, Finset.mem_univ _, mul_pos (hl i) hi⟩
  obtain ⟨i, hi⟩ := hane
  have := hno i
  rw [hla, mul_zero, zero_sub, neg_eq_zero] at this
  exact (mul_eq_zero.mp this).elim hi hlp.ne'

lemma pX_nonneg (P : ProbDist (X × Y × Z)) (x : X) : 0 ≤ pX P x :=
  Finset.sum_nonneg fun _ _ => pxy_nonneg P _

lemma pY_nonneg (P : ProbDist (X × Y × Z)) (y : Y) : 0 ≤ pY P y :=
  Finset.sum_nonneg fun _ _ => pxy_nonneg P _

/-! ## Step 3: the second identity -/

section StepThree

lemma tilt_one : tilt P (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos) = P := by
  have hM : tiltM P (fun _ => 1) (fun _ => 1) = 1 := by
    unfold tiltM; simp only [one_mul]; exact pxy_sum2 P
  have : ∀ w, (tilt P (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => one_pos)).pmf w =
      P.pmf w := by
    intro w
    show (1 : ℝ) * 1 * P.pmf w / tiltM P (fun _ => 1) (fun _ => 1) = _
    rw [hM]; ring
  cases P
  simp only [tilt] at this ⊢
  congr 1
  exact funext this

lemma tiltV_one (h : PosteriorLine P D t) : tiltV P D (fun _ => 1) (fun _ => 1) = 0 := by
  unfold tiltV tiltN; simp only [one_mul]; rw [h.sumD, zero_div]

lemma tiltD_one (h : PosteriorLine P D t) : tiltD P D (fun _ => 1) (fun _ => 1) = D := by
  have hM : tiltM P (fun _ => 1) (fun _ => 1) = 1 := by
    unfold tiltM; simp only [one_mul]; exact pxy_sum2 P
  funext x y
  unfold tiltD
  rw [tiltV_one h, hM]; ring

/-- **Step 1 for the untilted law.** -/
theorem structP_of_weakBias (hW : WeakBias P) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y := by
  obtain ⟨κ, hκ, -, hC⟩ := tilt_step_one (l := fun _ => 1) (r := fun _ => 1) (fun _ => one_pos)
    (fun _ => one_pos) hW h (by
      rw [tilt_one]
      exact fun hc => hdep fun x y => by linarith [hc x y])
  rw [tilt_one, tiltD_one h] at hC
  exact ⟨κ, hκ, fun x y => by linarith [hC x y]⟩

/-- A nonzero rank-one identity `g bᵀ = a' b'ᵀ` forces `b' ∝ b`. -/
lemma factor_prop {ι ι' : Type*} {a' g : ι → ℝ} {b' b : ι' → ℝ}
    (h : ∀ x y, g x * b y = a' x * b' y) (hg : ∃ x, g x ≠ 0) (hb : ∃ y, b y ≠ 0) :
    ∃ c, ∀ y, b' y = c * b y := by
  obtain ⟨x, hx⟩ := hg
  obtain ⟨y, hy⟩ := hb
  have ha : a' x ≠ 0 := by
    intro h0
    have := h x y
    rw [h0, zero_mul] at this
    exact (mul_ne_zero hx hy) this
  exact ⟨g x / a' x, fun y' => by rw [div_mul_eq_mul_div, h, mul_div_cancel_left₀ _ ha]⟩

/-- If every positive combination of the rows of `D` lies in `span{q, b}`, so does every row. -/
lemma row_of_positive {ι ι' : Type*} [Fintype ι] {M : ι → ι' → ℝ} {q b : ι' → ℝ}
    (h : ∀ l : ι → ℝ, (∀ x, 0 < l x) → ∃ s1 s2 : ℝ, ∀ y, ∑ x, l x * M x y = s1 * q y + s2 * b y)
    (x : ι) : ∃ s1 s2 : ℝ, ∀ y, M x y = s1 * q y + s2 * b y := by
  classical
  obtain ⟨s1, s2, h1⟩ := h (fun _ => 1) (fun _ => one_pos)
  obtain ⟨u1, u2, h2⟩ := h (fun x' => 1 + (Pi.single x 1 : ι → ℝ) x') (fun x' => by
    by_cases hx : x' = x
    · subst hx; simp
    · simp [Pi.single_apply, hx])
  refine ⟨u1 - s1, u2 - s2, fun y => ?_⟩
  have e : ∑ x', (1 + (Pi.single x 1 : ι → ℝ) x') * M x' y = ∑ x', 1 * M x' y + M x y := by
    simp [add_mul, Finset.sum_add_distrib, Pi.single_apply]
  have := h2 y
  rw [e, h1] at this
  linarith

lemma aD_ne {κ : ℝ} (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y)
    (hP : ∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y) :
    (∃ x, aD D x ≠ 0) ∧ ∃ y, bD D y ≠ 0 := by
  constructor
  · by_contra hno; push Not at hno
    exact hdep fun x y => by rw [hP, hno]; ring
  · by_contra hno; push Not at hno
    exact hdep fun x y => by rw [hP x y, hno]; ring

lemma aD_sum (h : PosteriorLine P D t) : ∑ x, aD D x = 0 := h.sumD

lemma bD_sum (h : PosteriorLine P D t) : ∑ y, bD D y = 0 := by
  unfold bD; rw [Finset.sum_comm]; exact h.sumD

/-- Tilts of a structured dependent law stay dependent. -/
lemma tilt_dep {κ : ℝ} (hκ : 0 < κ) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y)
    (hP : ∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y)
    {l : X → ℝ} {r : Y → ℝ} (hl : ∀ x, 0 < l x) (hr : ∀ y, 0 < r y) :
    (∃ x, pX P x * ip l (aD D) - aD D x * ip l (pX P) ≠ 0) ∧
    (∃ y, pY P y * ip r (bD D) - bD D y * ip r (pY P) ≠ 0) ∧
    ¬ ∀ x y, pxy (tilt P l r hl hr) (x, y) -
      pX (tilt P l r hl hr) x * pY (tilt P l r hl hr) y = 0 := by
  obtain ⟨ha, hb⟩ := aD_ne hdep hP
  obtain ⟨x, hx⟩ := minor_ne (pX_nonneg P) (pX_sum P) (aD_sum h) ha hl
  obtain ⟨y, hy⟩ := minor_ne (pY_nonneg P) (pY_sum P) (bD_sum h) hb hr
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, fun hc => ?_⟩
  have := hc x y
  rw [str_C hl hr hP] at this
  have hM := (tiltM_pos P hl hr).ne'
  exact absurd this (div_ne_zero (mul_ne_zero (mul_ne_zero hκ.ne' (mul_ne_zero (hl x).ne' hx))
    (mul_ne_zero (hr y).ne' hy)) (pow_ne_zero 2 hM))

/-- **Step 3.** `D = a qᵀ + p bᵀ + λ a bᵀ`. -/
theorem structD_of_weakBias {κ : ℝ} (hW : WeakBias P) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) (hκ : 0 < κ)
    (hP : ∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y) :
    ∃ lam : ℝ, ∀ x y, D x y = aD D x * pY P y + pX P x * bD D y + lam * aD D x * bD D y := by
  obtain ⟨ha, hb⟩ := aD_ne hdep hP
  have ip1q : ip (fun _ => 1) (pY P) = 1 := by unfold ip; simp only [one_mul]; exact pY_sum P
  have ip1p : ip (fun _ => 1) (pX P) = 1 := by unfold ip; simp only [one_mul]; exact pX_sum P
  have ip1b : ip (fun _ => 1) (bD D) = 0 := by unfold ip; simp only [one_mul]; exact bD_sum h
  have ip1a : ip (fun _ => 1) (aD D) = 0 := by unfold ip; simp only [one_mul]; exact aD_sum h
  -- rows
  have hrows : ∀ x, ∃ s1 s2 : ℝ, ∀ y, D x y = s1 * pY P y + s2 * bD D y := by
    refine row_of_positive fun l hl => ?_
    have hr : ∀ _ : Y, (0 : ℝ) < 1 := fun _ => one_pos
    have hM := (tiltM_pos P hl hr).ne'
    obtain ⟨hx, -, hdep'⟩ := tilt_dep hκ h hdep hP hl hr
    obtain ⟨κ', hκ', -, hC⟩ := tilt_step_one hl hr hW h hdep'
    obtain ⟨c, hc⟩ := factor_prop
      (g := fun x => -(κ * (l x * (pX P x * ip l (aD D) - aD D x * ip l (pX P)))) /
        tiltM P l (fun _ => 1) ^ 2)
      (a' := fun x => κ' * aD (tiltD P D l fun _ => 1) x)
      (b' := bD (tiltD P D l fun _ => 1)) (b := bD D)
      (fun x y => by
        have := hC x y
        rw [str_C hl hr hP, ip1q, ip1b] at this
        rw [← this]; ring)
      (by
        obtain ⟨x, hx⟩ := hx
        exact ⟨x, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hκ.ne' (mul_ne_zero (hl x).ne' hx)))
          (pow_ne_zero 2 hM)⟩) hb
    set v := tiltV P D l (fun _ => 1) with hv
    set M := tiltM P l (fun _ => 1) with hMdef
    refine ⟨v * ip l (pX P), c * M + v * κ * ip l (aD D), fun y => ?_⟩
    have h1 : bD (tiltD P D l fun _ => 1) y * M =
        ∑ x, l x * D x y - v * ∑ x, l x * pxy P (x, y) := by
      unfold bD tiltD
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_mul_cancel₀ _ hM]; ring
    have h2 : ∑ x, l x * pxy P (x, y) = ip l (pX P) * pY P y + κ * ip l (aD D) * bD D y := by
      unfold ip
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hP]; ring
    rw [hc y, h2] at h1
    linear_combination -h1
  -- columns
  have hcols : ∀ y, ∃ s1 s2 : ℝ, ∀ x, D x y = s1 * pX P x + s2 * aD D x := by
    refine row_of_positive (M := fun y x => D x y) fun r hr => ?_
    have hl : ∀ _ : X, (0 : ℝ) < 1 := fun _ => one_pos
    have hM := (tiltM_pos P hl hr).ne'
    obtain ⟨-, hy, hdep'⟩ := tilt_dep hκ h hdep hP hl hr
    obtain ⟨κ', hκ', -, hC⟩ := tilt_step_one hl hr hW h hdep'
    obtain ⟨c, hc⟩ := factor_prop
      (g := fun y => -(κ * (r y * (pY P y * ip r (bD D) - bD D y * ip r (pY P)))) /
        tiltM P (fun _ => 1) r ^ 2)
      (a' := fun y => κ' * bD (tiltD P D (fun _ => 1) r) y)
      (b' := aD (tiltD P D (fun _ => 1) r)) (b := aD D)
      (fun y x => by
        have := hC x y
        rw [str_C hl hr hP, ip1p, ip1a] at this
        rw [show κ' * bD (tiltD P D (fun _ => 1) r) y * aD (tiltD P D (fun _ => 1) r) x =
          κ' * aD (tiltD P D (fun _ => 1) r) x * bD (tiltD P D (fun _ => 1) r) y by ring, ← this]
        ring)
      (by
        obtain ⟨y, hy⟩ := hy
        exact ⟨y, div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hκ.ne' (mul_ne_zero (hr y).ne' hy)))
          (pow_ne_zero 2 hM)⟩) ha
    set v := tiltV P D (fun _ => 1) r with hv
    set M := tiltM P (fun _ => 1) r with hMdef
    refine ⟨v * ip r (pY P), c * M + v * κ * ip r (bD D), fun x => ?_⟩
    have h1 : aD (tiltD P D (fun _ => 1) r) x * M =
        ∑ y, r y * D x y - v * ∑ y, r y * pxy P (x, y) := by
      unfold aD tiltD
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_mul_cancel₀ _ hM]; ring
    have h2 : ∑ y, r y * pxy P (x, y) = ip r (pY P) * pX P x + κ * ip r (bD D) * aD D x := by
      unfold ip
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [hP]; ring
    rw [hc x, h2] at h1
    linear_combination -h1
  -- normalize the coefficients by summing rows and columns
  choose β1 β hβ using hrows
  choose γ1 γ hγ using hcols
  have hβ1 : ∀ x, β1 x = aD D x := by
    intro x
    have : aD D x = β1 x * ∑ y, pY P y + β x * ∑ y, bD D y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => hβ x y
    rw [this, pY_sum, bD_sum h]; ring
  have hγ1 : ∀ y, γ1 y = bD D y := by
    intro y
    have : bD D y = γ1 y * ∑ x, pX P x + γ y * ∑ x, aD D x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hγ y x
    rw [this, pX_sum, aD_sum h]; ring
  obtain ⟨y1, hy1⟩ := hb
  refine ⟨(γ y1 - pY P y1) / bD D y1, fun x y => ?_⟩
  have e1 := hβ x y1
  have e2 := hγ y1 x
  have hbx : β x = pX P x + (γ y1 - pY P y1) / bD D y1 * aD D x := by
    rw [hβ1] at e1
    rw [hγ1] at e2
    field_simp
    linarith
  rw [hβ x y, hβ1, hbx]; ring

end StepThree

/-! ## Step 4: the dependence parameter of a tilt -/

section StepFour

variable {κ lam : ℝ} {l : X → ℝ} {r : Y → ℝ}

/-- **Step 4.** `a' b'ᵀ = Δ(v) (l r / M²)(p⟨l,a⟩ − a⟨l,p⟩)(q⟨r,b⟩ − b⟨r,q⟩)`. -/
lemma str_ab (hl : ∀ x, 0 < l x) (hr : ∀ y, 0 < r y)
    (hP : ∀ x y, pxy P (x, y) = pX P x * pY P y + κ * aD D x * bD D y)
    (hD : ∀ x y, D x y = aD D x * pY P y + pX P x * bD D y + lam * aD D x * bD D y)
    (x : X) (y : Y) :
    aD (tiltD P D l r) x * bD (tiltD P D l r) y =
      Delta κ lam (tiltV P D l r) * (l x * (pX P x * ip l (aD D) - aD D x * ip l (pX P))) *
        (r y * (pY P y * ip r (bD D) - bD D y * ip r (pY P))) / tiltM P l r ^ 2 := by
  have hM := (tiltM_pos P hl hr).ne'
  set v := tiltV P D l r with hv
  set M := tiltM P l r with hMdef
  set lp := ip l (pX P) with hlp
  set la := ip l (aD D) with hla
  set rq := ip r (pY P) with hrq
  set rb := ip r (bD D) with hrb
  have hN : tiltN D l r = la * rq + lp * rb + lam * la * rb := by
    unfold tiltN
    have : ∀ x y, l x * r y * D x y = l x * r y * (aD D x * pY P y) +
        l x * r y * (pX P x * bD D y) + lam * (l x * r y * (aD D x * bD D y)) := fun x y => by
      rw [hD x y]
      ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ll]
    ring
  have hMs : M = lp * rq + κ * la * rb := str_M hP
  have hE : la * rq + lp * rb + lam * la * rb = v * (lp * rq + κ * la * rb) := by
    rw [← hN, ← hMs, hv, hMdef, tiltV_mul hl hr]
  have hA : aD (tiltD P D l r) x = l x * (aD D x * rq + pX P x * rb + lam * aD D x * rb -
      v * (pX P x * rq + κ * aD D x * rb)) / M := by
    unfold aD tiltD
    rw [← Finset.sum_div]
    congr 1
    have : ∀ y, l x * r y * (D x y - tiltV P D l r * pxy P (x, y)) =
        l x * (aD D x - v * pX P x) * (r y * pY P y) +
          l x * (pX P x + lam * aD D x - v * κ * aD D x) * (r y * bD D y) := fun y => by
      rw [hP, hD x y]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    show l x * (aD D x - v * pX P x) * rq +
      l x * (pX P x + lam * aD D x - v * κ * aD D x) * rb = _
    unfold aD; ring
  have hB : bD (tiltD P D l r) y = r y * (la * pY P y + lp * bD D y + lam * la * bD D y -
      v * (lp * pY P y + κ * la * bD D y)) / M := by
    unfold bD tiltD
    rw [← Finset.sum_div]
    congr 1
    have : ∀ x, l x * r y * (D x y - tiltV P D l r * pxy P (x, y)) =
        r y * (pY P y + lam * bD D y - v * κ * bD D y) * (l x * aD D x) +
          r y * (bD D y - v * pY P y) * (l x * pX P x) := fun x => by
      rw [hP, hD x y]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    show r y * (pY P y + lam * bD D y - v * κ * bD D y) * la +
      r y * (bD D y - v * pY P y) * lp = _
    unfold bD; ring
  rw [hA, hB, div_mul_div_comm, ← pow_two]
  congr 1
  unfold Delta
  linear_combination (l x * r y * (-v * pX P x * pY P y + pX P x * bD D y + aD D x * pY P y +
    (lam - v * κ) * aD D x * bD D y)) * hE

end StepFour

/-! ## Step 5: every `v ∈ I` is attained by a tilt -/

section StepFive

lemma exists_tilt (h : PosteriorLine P D t) {v : ℝ} (hv : InI P D v) :
    ∃ (l : X → ℝ) (r : Y → ℝ), (∀ x, 0 < l x) ∧ (∀ y, 0 < r y) ∧ tiltV P D l r = v := by
  classical
  obtain ⟨⟨x0, y0⟩, ⟨x1, y1⟩, h0, h1, hv0, hv1⟩ := hv
  -- the bilinear form `lᵀ (D − v P) r`
  let G : (X → ℝ) → (Y → ℝ) → ℝ := fun l r => ∑ x, ∑ y, l x * r y * (D x y - v * pxy P (x, y))
  have hG : ∀ x0 y0, G (Pi.single x0 1) (Pi.single y0 1) = D x0 y0 - v * pxy P (x0, y0) := by
    intro x0 y0
    show ∑ x, ∑ y, _ = _
    rw [Finset.sum_eq_single x0]
    · rw [Finset.sum_eq_single y0]
      · simp
      · intro y _ hy; simp [Pi.single_apply, hy]
      · intro hx; exact absurd (Finset.mem_univ _) hx
    · intro x _ hx; simp [Pi.single_apply, hx]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  let L : X → ℝ → X → ℝ := fun x0 η x => (Pi.single x0 1 : X → ℝ) x + η
  let R : Y → ℝ → Y → ℝ := fun y0 η y => (Pi.single y0 1 : Y → ℝ) y + η
  have hcont : ∀ x0 y0, Continuous fun η => G (L x0 η) (R y0 η) := by
    intro x0 y0
    show Continuous fun η => ∑ x, ∑ y, ((Pi.single x0 1 : X → ℝ) x + η) *
      ((Pi.single y0 1 : Y → ℝ) y + η) * (D x y - v * pxy P (x, y))
    fun_prop
  have hz : ∀ x0 y0, G (L x0 0) (R y0 0) = D x0 y0 - v * pxy P (x0, y0) := by
    intro x0 y0
    rw [← hG]
    show G (fun x => (Pi.single x0 1 : X → ℝ) x + 0) (fun y => (Pi.single y0 1 : Y → ℝ) y + 0) = _
    simp only [add_zero]
  have hneg : G (L x0 0) (R y0 0) < 0 := by
    rw [hz]
    unfold uOf at hv0
    rw [div_lt_iff₀ h0] at hv0
    simpa using hv0
  have hpos : 0 < G (L x1 0) (R y1 0) := by
    rw [hz]
    unfold uOf at hv1
    rw [lt_div_iff₀ h1] at hv1
    simpa using hv1
  have ev0 : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), G (L x0 η) (R y0 η) < 0 :=
    ((hcont x0 y0).tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually_lt_const hneg
  have ev1 : ∀ᶠ η in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < G (L x1 η) (R y1 η) :=
    ((hcont x1 y1).tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually_const_lt hpos
  obtain ⟨η, ⟨hη0, hη1⟩, hη⟩ := ((ev0.and ev1).and self_mem_nhdsWithin).exists
  have hη' : 0 < η := hη
  have Lpos : ∀ x0 x, 0 < L x0 η x := fun x0 x => by
    show 0 < (Pi.single x0 1 : X → ℝ) x + η
    by_cases hx : x = x0
    · subst hx; simp; linarith
    · simp [Pi.single_apply, hx, hη']
  have Rpos : ∀ y0 y, 0 < R y0 η y := fun y0 y => by
    show 0 < (Pi.single y0 1 : Y → ℝ) y + η
    by_cases hx : y = y0
    · subst hx; simp; linarith
    · simp [Pi.single_apply, hx, hη']
  -- interpolate
  let l : ℝ → X → ℝ := fun τ x => (1 - τ) * L x0 η x + τ * L x1 η x
  let r : ℝ → Y → ℝ := fun τ y => (1 - τ) * R y0 η y + τ * R y1 η y
  have hc : Continuous fun τ => G (l τ) (r τ) := by
    show Continuous fun τ => ∑ x, ∑ y, ((1 - τ) * L x0 η x + τ * L x1 η x) *
      ((1 - τ) * R y0 η y + τ * R y1 η y) * (D x y - v * pxy P (x, y))
    fun_prop
  have e0 : G (l 0) (r 0) = G (L x0 η) (R y0 η) := by
    congr 1 <;> funext z <;> simp [l, r]
  have e1 : G (l 1) (r 1) = G (L x1 η) (R y1 η) := by
    congr 1 <;> funext z <;> simp [l, r]
  obtain ⟨τ, hτ, hroot⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (G (l 0) (r 0)) (G (l 1) (r 1)) by
      rw [e0, e1]; exact ⟨hη0.le, hη1.le⟩)
  have convex_pos : ∀ {A B : ℝ}, 0 < A → 0 < B → 0 < (1 - τ) * A + τ * B := by
    intro A B hA hB
    rcases eq_or_lt_of_le hτ.1 with h | h
    · rw [← h]; simpa using hA
    · have := mul_pos h hB
      have := mul_nonneg (by linarith [hτ.2] : (0 : ℝ) ≤ 1 - τ) hA.le
      linarith
  have hlp : ∀ x, 0 < l τ x := fun x => convex_pos (Lpos _ _) (Lpos _ _)
  have hrp : ∀ y, 0 < r τ y := fun y => convex_pos (Rpos _ _) (Rpos _ _)
  refine ⟨l τ, r τ, hlp, hrp, ?_⟩
  unfold tiltV
  rw [div_eq_iff (tiltM_pos P hlp hrp).ne']
  have : G (l τ) (r τ) = tiltN D (l τ) (r τ) - v * tiltM P (l τ) (r τ) := by
    show ∑ x, ∑ y, _ = _
    unfold tiltN tiltM
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hroot' : G (l τ) (r τ) = 0 := hroot
  linarith

end StepFive

/-- **Theorem 1, (ii) ⇒ (iii).** -/
theorem rankTwoTest_of_weakBias (hW : WeakBias P) (h : PosteriorLine P D t)
    (hdep : ¬ ∀ x y, pxy P (x, y) = pX P x * pY P y) :
    ∃ κ lam : ℝ, RankTwoTest P D t κ lam := by
  obtain ⟨κ, hκ, hP⟩ := structP_of_weakBias hW h hdep
  obtain ⟨lam, hD⟩ := structD_of_weakBias hW h hdep hκ hP
  refine ⟨κ, lam, ⟨h.line, h.supp, hdep, hκ, hP, hD, fun v hv => ?_⟩⟩
  obtain ⟨l, r, hl, hr, rfl⟩ := exists_tilt h hv
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hdep'⟩ := tilt_dep hκ h hdep hP hl hr
  obtain ⟨κ', hκ', hle, hC⟩ := tilt_step_one hl hr hW h hdep'
  have hM := (tiltM_pos P hl hr).ne'
  have h1 := hC x y
  rw [str_C hl hr hP, mul_assoc κ', str_ab hl hr hP hD] at h1
  set A := l x * (pX P x * ip l (aD D) - aD D x * ip l (pX P)) with hA
  set B := r y * (pY P y * ip r (bD D) - bD D y * ip r (pY P)) with hB
  have hA0 : A ≠ 0 := mul_ne_zero (hl x).ne' hx
  have hB0 : B ≠ 0 := mul_ne_zero (hr y).ne' hy
  have h2 : κ = κ' * Delta κ lam (tiltV P D l r) := by
    have hK : A * B / tiltM P l r ^ 2 ≠ 0 :=
      div_ne_zero (mul_ne_zero hA0 hB0) (pow_ne_zero 2 hM)
    apply mul_right_cancel₀ hK
    linear_combination h1
  have hΔ : 0 < Delta κ lam (tiltV P D l r) := by
    rw [h2] at hκ
    exact (mul_pos_iff_of_pos_left hκ').1 hκ
  calc κ = κ' * Delta κ lam (tiltV P D l r) := h2
    _ ≤ Fpost P t (tiltV P D l r) * Delta κ lam (tiltV P D l r) :=
      mul_le_mul_of_nonneg_right hle hΔ.le
    _ = _ := mul_comm _ _

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
