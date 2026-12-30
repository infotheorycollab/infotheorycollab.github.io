import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.ResidueSum

/-!
# Edge frames, growth exponents, and the uniform quadratic margin along a normal ray

An edge is represented by its outward unit normal `n`; the tangent is `τ = (-n.2, n.1)`.
-/

open Filter Topology Metric Set Complex

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- `Q(s) = s · s`. -/
def Qc (s : ℂ × ℂ) : ℂ := s.1 ^ 2 + s.2 ^ 2
/-- `p = s · n`. -/
def pn (n : ℝ × ℝ) (s : ℂ × ℂ) : ℂ := s.1 * n.1 + s.2 * n.2
/-- `t = s · τ`. -/
def tn (n : ℝ × ℝ) (s : ℂ × ℂ) : ℂ := s.2 * n.1 - s.1 * n.2
/-- The tangent `τ` as a complex vector. -/
def tauC (n : ℝ × ℝ) : ℂ × ℂ := (-(n.2 : ℂ), (n.1 : ℂ))
/-- The point `p n + t τ`. -/
def fr (n : ℝ × ℝ) (p t : ℂ) : ℂ × ℂ := (p * n.1 - t * n.2, p * n.2 + t * n.1)
/-- `E₀(s) = -Re Q(s) / 2`. -/
noncomputable def E0 (s : ℂ × ℂ) : ℝ := -(Qc s).re / 2
/-- The penalized exponent `L_j(s)`. -/
noncomputable def Lexp (n : ℝ × ℝ) (s : ℂ × ℂ) : ℝ := Et (tn n s) - (max 0 (-(pn n s).re)) ^ 2 / 2

/-- `n` is a unit vector. -/
def IsUnitV (n : ℝ × ℝ) : Prop := n.1 ^ 2 + n.2 ^ 2 = 1

lemma pn_fr {n : ℝ × ℝ} (hn : IsUnitV n) (p t : ℂ) : pn n (fr n p t) = p := by
  have : (n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  simp only [pn, fr]; linear_combination p * this

lemma tn_fr {n : ℝ × ℝ} (hn : IsUnitV n) (p t : ℂ) : tn n (fr n p t) = t := by
  have : (n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  simp only [tn, fr]; linear_combination t * this

lemma fr_pn_tn {n : ℝ × ℝ} (hn : IsUnitV n) (s : ℂ × ℂ) : fr n (pn n s) (tn n s) = s := by
  have : (n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  simp only [tn, fr, pn]
  exact Prod.ext (by linear_combination s.1 * this) (by linear_combination s.2 * this)

lemma Qc_fr {n : ℝ × ℝ} (hn : IsUnitV n) (p t : ℂ) : Qc (fr n p t) = p ^ 2 + t ^ 2 := by
  have : (n.1 : ℂ) ^ 2 + (n.2 : ℂ) ^ 2 = 1 := by exact_mod_cast hn
  simp only [Qc, fr]; linear_combination (p ^ 2 + t ^ 2) * this

lemma Qc_eq {n : ℝ × ℝ} (hn : IsUnitV n) (s : ℂ × ℂ) : Qc s = pn n s ^ 2 + tn n s ^ 2 := by
  conv_lhs => rw [← fr_pn_tn hn s, Qc_fr hn]

lemma continuous_pn (n : ℝ × ℝ) : Continuous (pn n) := by unfold pn; fun_prop
lemma continuous_tn (n : ℝ × ℝ) : Continuous (tn n) := by unfold tn; fun_prop
lemma continuous_Et : Continuous Et := by unfold Et; fun_prop
lemma continuous_E0 : Continuous E0 := by unfold E0 Qc; fun_prop
lemma continuous_Lexp (n : ℝ × ℝ) : Continuous (Lexp n) := by
  have := continuous_pn n; have := continuous_tn n; have := continuous_Et
  unfold Lexp; fun_prop
lemma continuous_fr (n : ℝ × ℝ) : Continuous (fun x : ℂ × ℂ => fr n x.1 x.2) := by
  unfold fr; fun_prop

lemma pn_smul (n) (r : ℝ) (s : ℂ × ℂ) : pn n (r • s) = r * pn n s := by
  simp [pn]; ring
lemma tn_smul (n) (r : ℝ) (s : ℂ × ℂ) : tn n (r • s) = r * tn n s := by
  simp [tn]; ring
lemma Et_mul (r : ℝ) (t : ℂ) : Et (r * t) = r ^ 2 * Et t := by
  simp only [Et_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
lemma Et_neg (t : ℂ) : Et (-t) = Et t := by simp [Et]
lemma E0_smul (r : ℝ) (s : ℂ × ℂ) : E0 (r • s) = r ^ 2 * E0 s := by
  have : Qc (r • s) = ((r ^ 2 : ℝ) : ℂ) * Qc s := by simp [Qc]; ring
  rw [E0, this, Complex.re_ofReal_mul, E0]; ring
lemma Lexp_smul (n) {r : ℝ} (hr : 0 ≤ r) (s : ℂ × ℂ) : Lexp n (r • s) = r ^ 2 * Lexp n s := by
  rw [Lexp, tn_smul, pn_smul, Et_mul, Lexp, Complex.re_ofReal_mul]
  have : max 0 (-(r * (pn n s).re)) = r * max 0 (-(pn n s).re) := by
    rw [mul_max_of_nonneg _ _ hr, mul_zero, mul_neg]
  rw [this]; ring

lemma fr_smul (n) (r : ℝ) (p t : ℂ) : fr n (r * p) (r * t) = r • fr n p t := by
  simp only [fr, Prod.smul_mk, Complex.real_smul]
  exact Prod.ext (by simp; ring) (by simp; ring)

lemma abs_coord_le_one {n : ℝ × ℝ} (hn : IsUnitV n) : |n.1| ≤ 1 ∧ |n.2| ≤ 1 := by
  unfold IsUnitV at hn
  constructor <;> refine abs_le_one_iff_mul_self_le_one.mpr ?_ <;> nlinarith [sq_nonneg n.1, sq_nonneg n.2]

lemma norm_pn_le {n : ℝ × ℝ} (hn : IsUnitV n) (s : ℂ × ℂ) : ‖pn n s‖ ≤ 2 * ‖s‖ := by
  obtain ⟨h1, h2⟩ := abs_coord_le_one hn
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_fst_le s, norm_snd_le s, norm_nonneg s.1, norm_nonneg s.2, norm_nonneg s,
    abs_nonneg n.1, abs_nonneg n.2]

lemma norm_tn_le {n : ℝ × ℝ} (hn : IsUnitV n) (s : ℂ × ℂ) : ‖tn n s‖ ≤ 2 * ‖s‖ := by
  obtain ⟨h1, h2⟩ := abs_coord_le_one hn
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [norm_fst_le s, norm_snd_le s, norm_nonneg s.1, norm_nonneg s.2, norm_nonneg s,
    abs_nonneg n.1, abs_nonneg n.2]

lemma norm_fr_le {n : ℝ × ℝ} (hn : IsUnitV n) (p t : ℂ) : ‖fr n p t‖ ≤ ‖p‖ + ‖t‖ := by
  obtain ⟨h1, h2⟩ := abs_coord_le_one hn
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_nonneg p, norm_nonneg t, abs_nonneg n.1, abs_nonneg n.2]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [norm_nonneg p, norm_nonneg t, abs_nonneg n.1, abs_nonneg n.2]

lemma Lexp_le_Et (n s) : Lexp n s ≤ Et (tn n s) := by
  unfold Lexp; nlinarith [sq_nonneg (max 0 (-(pn n s).re))]

lemma Lexp_of_nonneg {n s} (h : 0 ≤ (pn n s).re) : Lexp n s = Et (tn n s) := by
  unfold Lexp; rw [max_eq_left (by linarith)]; ring

/-- Equation (eq:back). -/
lemma Lexp_of_nonpos {n s} (hn : IsUnitV n) (h : (pn n s).re ≤ 0) :
    Lexp n s = E0 s - (pn n s).im ^ 2 / 2 := by
  unfold Lexp E0
  rw [max_eq_right (by linarith), Qc_eq hn s, Et]
  simp only [Complex.add_re, sq, Complex.mul_re]; ring

lemma E0_eq {n s} (hn : IsUnitV n) : E0 s = Et (tn n s) - (pn n s ^ 2).re / 2 := by
  rw [E0, Qc_eq hn s, Et, Complex.add_re]; ring

/-- Cosine and sine between two normals. -/
def cc (n n' : ℝ × ℝ) : ℝ := n.1 * n'.1 + n.2 * n'.2
/-- Sine between two normals. -/
def ee (n n' : ℝ × ℝ) : ℝ := n.1 * n'.2 - n.2 * n'.1

lemma pn_fr' (n n') (p t : ℂ) : pn n' (fr n p t) = cc n n' * p + ee n n' * t := by
  simp [pn, fr, cc, ee]; ring
lemma tn_fr' (n n') (p t : ℂ) : tn n' (fr n p t) = cc n n' * t - ee n n' * p := by
  simp [tn, fr, cc, ee]; ring

lemma cc_ee {n n'} (hn : IsUnitV n) (hn' : IsUnitV n') : cc n n' ^ 2 + ee n n' ^ 2 = 1 := by
  unfold cc ee; unfold IsUnitV at hn hn'
  linear_combination (n'.1 ^ 2 + n'.2 ^ 2) * hn + hn'

lemma cc_eq_neg_one {n n'} (hn : IsUnitV n) (hn' : IsUnitV n') (hne : n ≠ n')
    (he : ee n n' = 0) : cc n n' = -1 := by
  have h := cc_ee hn hn'
  rw [he] at h
  have h2 : (cc n n' - 1) * (cc n n' + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exfalso; apply hne
    have h4 : (n.1 - n'.1) ^ 2 + (n.2 - n'.2) ^ 2 = 0 := by
      unfold cc at h3; unfold IsUnitV at hn hn'; linear_combination hn + hn' - 2 * h3
    exact Prod.ext (by nlinarith [sq_nonneg (n.1 - n'.1), sq_nonneg (n.2 - n'.2)])
      (by nlinarith [sq_nonneg (n.1 - n'.1), sq_nonneg (n.2 - n'.2)])
  · linarith

/-- A quadratic form positive at `θ` and at `0`, with positive cross term, is positive on `[0, θ]`. -/
lemma quad_comb {g m q l θ : ℝ} (hm : 0 < m) (hq : 0 < q) (hl0 : 0 ≤ l) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hlθ : l ≤ θ) (hpos : 0 < θ ^ 2 * g + 2 * θ * (1 - θ) * m + (1 - θ) ^ 2 * q) :
    0 < l ^ 2 * g + 2 * l * (1 - l) * m + (1 - l) ^ 2 * q := by
  obtain ⟨a, ha0, ha1, rfl⟩ : ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ l = a * θ :=
    ⟨l / θ, by positivity, by rw [div_le_one hθ]; exact hlθ, by field_simp⟩
  have e1 : (a * θ) ^ 2 * g + 2 * (a * θ) * (1 - a * θ) * m + (1 - a * θ) ^ 2 * q =
      a ^ 2 * (θ ^ 2 * g + 2 * θ * (1 - θ) * m + (1 - θ) ^ 2 * q) +
      2 * a * (1 - a) * (θ * m + (1 - θ) * q) + (1 - a) ^ 2 * q := by ring
  rw [e1]
  have h1a : 0 ≤ 1 - a := by linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  have b1 : 0 ≤ 2 * a * (1 - a) * (θ * m + (1 - θ) * q) := by positivity
  rcases ha0.eq_or_lt with h | h
  · rw [← h]; simpa using hq
  · have b2 := mul_pos (pow_pos h 2) hpos
    have b3 : 0 ≤ (1 - a) ^ 2 * q := by positivity
    linarith

set_option maxHeartbeats 1000000 in
/-- **Pointwise margin along the closed normal ray** (including the point at infinity `λ = 0`).
`c, e` are the cosine and sine to the competing edge. -/
lemma ray_margin_aux {c e : ℝ} (hce : c ^ 2 + e ^ 2 = 1) (he0 : e = 0 → c = -1)
    {P T : ℂ} {β : ℝ} (hP : |P.im| < P.re) (hβ : |β| < 1)
    (hmid : e ≠ 0 → 0 < e ^ 2 * (P.re - β * P.im) - e * c * (T.re - β * T.im))
    (h0 : 0 < (c * P + e * T).re → Et (c * T - e * P) < Et T)
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) :
    let p : ℂ := l * P + (1 - l) * (1 + β * I)
    let t : ℂ := l * T
    Et (c * t - e * p) - (max 0 (-(c * p + e * t).re)) ^ 2 / 2 < Et t := by
  intro p t
  obtain ⟨P1, P2⟩ := P
  obtain ⟨T1, T2⟩ := T
  obtain ⟨hP1, hP2⟩ := abs_lt.mp hP
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hβ
  simp only at hP1 hP2 hmid
  have pr : p.re = l * P1 + (1 - l) := by simp [p]
  have pi : p.im = l * P2 + (1 - l) * β := by simp [p]
  have tr : t.re = l * T1 := by simp [t]
  have ti : t.im = l * T2 := by simp [t]
  simp only [Et_eq, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, pr, pi, tr, ti] at h0 ⊢
  -- `Re p² > 0`
  have hpp : ∀ l : ℝ, 0 ≤ l → l ≤ 1 →
      0 < (l * P1 + (1 - l)) ^ 2 - (l * P2 + (1 - l) * β) ^ 2 := by
    intro l hl0 hl1
    have a1 : 0 < l * P1 + (1 - l) - (l * P2 + (1 - l) * β) := by
      rcases hl0.eq_or_lt with rfl | hl
      · linarith
      · nlinarith [mul_pos hl (sub_pos.mpr hP2), mul_nonneg (sub_nonneg.mpr hl1) (sub_pos.mpr hb2).le]
    have a2 : 0 < l * P1 + (1 - l) + (l * P2 + (1 - l) * β) := by
      rcases hl0.eq_or_lt with rfl | hl
      · linarith
      · nlinarith [mul_pos hl (sub_pos.mpr hP1),
          mul_nonneg (sub_nonneg.mpr hl1) (by linarith : 0 ≤ 1 + β)]
    nlinarith [mul_pos a1 a2]
  rcases le_or_gt (c * (l * P1 + (1 - l)) + e * (l * T1)) 0 with hle | hgt
  · rw [max_eq_right (by linarith)]
    nlinarith [hpp l hl0 hl1, sq_nonneg (c * (l * P2 + (1 - l) * β) + e * (l * T2)),
      show (c * (l * T1) - e * (l * P1 + (1 - l))) ^ 2 + (c * (l * P1 + (1 - l)) + e * (l * T1)) ^ 2
        = (l * T1) ^ 2 + (l * P1 + (1 - l)) ^ 2 by
          linear_combination ((l * T1) ^ 2 + (l * P1 + (1 - l)) ^ 2) * hce,
      show (c * (l * T2) - e * (l * P2 + (1 - l) * β)) ^ 2 +
          (c * (l * P2 + (1 - l) * β) + e * (l * T2)) ^ 2
        = (l * T2) ^ 2 + (l * P2 + (1 - l) * β) ^ 2 by
          linear_combination ((l * T2) ^ 2 + (l * P2 + (1 - l) * β) ^ 2) * hce]
  · rw [max_eq_left (by linarith)]
    have he : e ≠ 0 := by
      intro h; rw [he0 h, h] at hgt
      have : 0 < l * P1 + (1 - l) := by
        rcases hl0.eq_or_lt with rfl | hl
        · linarith
        · nlinarith [mul_pos hl (show 0 < P1 by linarith)]
      linarith
    have hm := hmid he
    have hq : 0 < e ^ 2 * (1 - β ^ 2) := by
      have : 0 < 1 - β ^ 2 := by nlinarith
      positivity
    -- the quadratic form `g`
    set g0 := ((c * T1 - e * P1) ^ 2 - (c * T2 - e * P2) ^ 2) - (T1 ^ 2 - T2 ^ 2) with hg0
    set m := e ^ 2 * (P1 - β * P2) - e * c * (T1 - β * T2) with hmdef
    set q := e ^ 2 * (1 - β ^ 2) with hqdef
    have hG : ∀ l : ℝ, ((c * (l * T1) - e * (l * P1 + (1 - l))) ^ 2 -
        (c * (l * T2) - e * (l * P2 + (1 - l) * β)) ^ 2) - ((l * T1) ^ 2 - (l * T2) ^ 2) =
        l ^ 2 * g0 + 2 * l * (1 - l) * m + (1 - l) ^ 2 * q := by
      intro l; rw [hg0, hmdef, hqdef]; ring
    suffices h : 0 < l ^ 2 * g0 + 2 * l * (1 - l) * m + (1 - l) ^ 2 * q by
      rw [← hG l] at h; nlinarith
    have comb := fun θ h1 h2 h3 h4 => quad_comb (g := g0) hm hq hl0 (θ := θ) h1 h2 h3 h4
    rcases lt_or_ge 0 (c * P1 + e * T1) with hu | hu
    · refine comb 1 one_pos le_rfl hl1 ?_
      have := h0 hu
      nlinarith
    · -- crossing point of the competing normal projection
      have hc : 0 < c := by
        by_contra hc
        push Not at hc
        nlinarith [mul_nonneg hl0 (sub_nonneg.mpr hu), mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr hc)]
      set u := c * P1 + e * T1 with hu'
      have hcu : 0 < c - u := by linarith
      set θ := c / (c - u) with hθ
      have hθc : θ * (c - u) = c := by rw [hθ]; field_simp
      have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one hcu]; linarith
      refine comb θ (by positivity) hθ1 ?_ ?_
      · rw [hθ, le_div_iff₀ hcu]; rw [hu']; nlinarith
      · rw [← hG θ]
        have hz : c * (θ * P1 + (1 - θ)) + e * (θ * T1) = 0 := by
          have : θ * u + (1 - θ) * c = 0 := by linarith
          rw [hu'] at this; linarith
        have k1 : (c * (θ * T1) - e * (θ * P1 + (1 - θ))) ^ 2 = (θ * T1) ^ 2 +
            (θ * P1 + (1 - θ)) ^ 2 := by
          linear_combination ((θ * T1) ^ 2 + (θ * P1 + (1 - θ)) ^ 2) * hce -
            (c * (θ * P1 + (1 - θ)) + e * (θ * T1)) * hz
        have k2 : (c * (θ * T2) - e * (θ * P2 + (1 - θ) * β)) ^ 2 =
            (θ * T2) ^ 2 + (θ * P2 + (1 - θ) * β) ^ 2 -
            (c * (θ * P2 + (1 - θ) * β) + e * (θ * T2)) ^ 2 := by
          linear_combination ((θ * T2) ^ 2 + (θ * P2 + (1 - θ) * β) ^ 2) * hce
        rw [k1, k2]
        nlinarith [hpp θ (by positivity) hθ1, sq_nonneg (c * (θ * P2 + (1 - θ) * β) + e * (θ * T2))]

/-- Uniformity of finitely many strict inequalities over a compact parameter interval. -/
lemma unif_pos {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (Ψ : ι → X × ℝ → ℝ)
    (hΨ : ∀ i ∈ s, Continuous (Ψ i)) (x₀ : X)
    (h : ∀ i ∈ s, ∀ l ∈ Icc (0:ℝ) 1, 0 < Ψ i (x₀, l)) :
    ∃ η > 0, ∀ᶠ x in 𝓝 x₀, ∀ i ∈ s, ∀ l ∈ Icc (0:ℝ) 1, η ≤ Ψ i (x, l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨η₁, hη₁, h₁⟩ := ih (fun i hi => hΨ i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hc := hΨ a (Finset.mem_insert_self _ _)
    obtain ⟨l₀, hl₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
      (f := fun l => Ψ a (x₀, l)) (by fun_prop : Continuous fun l => Ψ a (x₀, l)).continuousOn
    have hm := h a (Finset.mem_insert_self _ _) l₀ hl₀
    have h₂ : ∀ᶠ x in 𝓝 x₀, ∀ l ∈ Icc (0:ℝ) 1, Ψ a (x₀, l₀) / 2 < Ψ a (x, l) :=
      isCompact_Icc.eventually_forall_of_forall_eventually fun l hl =>
        (hc.tendsto (x₀, l)).eventually (lt_mem_nhds (by
          have : Ψ a (x₀, l₀) ≤ Ψ a (x₀, l) := hmin hl
          linarith))
    refine ⟨min η₁ (Ψ a (x₀, l₀) / 2), lt_min hη₁ (by linarith), ?_⟩
    filter_upwards [h₁, h₂] with x hx1 hx2 i hi l hl
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (min_le_right _ _).trans (hx2 l hl).le
    · exact (min_le_left _ _).trans (hx1 i hi l hl)

end InfoTheory.PaperProofs.PolygonalGaussianSupport
