import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.NullCoord

/-!
# Two leading edges, the boundary directions, and the exclusion of stationary curves
-/

open Filter Topology Metric Set Complex

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

variable {G : ℂ × ℂ → ℂ × ℂ}

/-- A finite closed cover of a nonempty relatively open piece contains a relatively open piece in
one of its members. -/
lemma closed_cover {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (A : ι → Set X)
    (hA : ∀ i ∈ s, IsClosed (A i)) (Y : Set X) : ∀ U : Set X, IsOpen U → (Y ∩ U).Nonempty →
    (∀ z ∈ Y ∩ U, ∃ i ∈ s, z ∈ A i) →
    ∃ i ∈ s, ∃ z ∈ Y ∩ U, ∀ᶠ z' in 𝓝 z, z' ∈ Y → z' ∈ A i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rintro U - ⟨z, hz⟩ h
    obtain ⟨i, hi, -⟩ := h z hz
    simp at hi
  | insert a s ha ih =>
    rintro U hU hne h
    by_cases hsub : Y ∩ U ⊆ A a
    · obtain ⟨z, hz⟩ := hne
      refine ⟨a, Finset.mem_insert_self _ _, z, hz, ?_⟩
      filter_upwards [hU.mem_nhds hz.2] with z' h1 h2 using hsub ⟨h2, h1⟩
    · obtain ⟨z, hz, hza⟩ := Set.not_subset.mp hsub
      obtain ⟨i, hi, w, hw, hev⟩ := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
        (U ∩ (A a)ᶜ) (hU.inter (hA a (Finset.mem_insert_self _ _)).isOpen_compl)
        ⟨z, hz.1, hz.2, hza⟩ (by
          rintro y ⟨hy, hyU, hya⟩
          obtain ⟨i, hi, hyi⟩ := h y ⟨hy, hyU⟩
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact absurd hyi hya
          · exact ⟨i, hi, hyi⟩)
      exact ⟨i, Finset.mem_insert_of_mem hi, w, ⟨hw.1, hw.2.1⟩, hev⟩

lemma three_dirs {A B C x₁ y₁ x₂ y₂ x₃ y₃ : ℝ}
    (h₁ : A * x₁ ^ 2 + B * y₁ ^ 2 - 2 * C * (x₁ * y₁) = 0)
    (h₂ : A * x₂ ^ 2 + B * y₂ ^ 2 - 2 * C * (x₂ * y₂) = 0)
    (h₃ : A * x₃ ^ 2 + B * y₃ ^ 2 - 2 * C * (x₃ * y₃) = 0)
    (e₁₂ : x₁ * y₂ - y₁ * x₂ ≠ 0) (e₁₃ : x₁ * y₃ - y₁ * x₃ ≠ 0) (e₂₃ : x₂ * y₃ - y₂ * x₃ ≠ 0) :
    A = 0 ∧ B = 0 := by
  have hD := mul_ne_zero (mul_ne_zero e₁₂ e₁₃) e₂₃
  constructor
  · refine (mul_eq_zero.mp (?_ : A * _ = 0)).resolve_right hD
    linear_combination (y₂ * y₃ * (x₂ * y₃ - y₂ * x₃)) * h₁ - (y₁ * y₃ * (x₁ * y₃ - y₁ * x₃)) * h₂ +
      (y₁ * y₂ * (x₁ * y₂ - y₁ * x₂)) * h₃
  · refine (mul_eq_zero.mp (?_ : B * _ = 0)).resolve_right hD
    linear_combination (x₂ * x₃ * (x₂ * y₃ - y₂ * x₃)) * h₁ - (x₁ * x₃ * (x₁ * y₃ - y₁ * x₃)) * h₂ +
      (x₁ * x₂ * (x₁ * y₂ - y₁ * x₂)) * h₃

lemma pn_pos_of_Lexp {n : ℝ × ℝ} (hn : IsUnitV n) {z : ℂ × ℂ} (hQ : 0 < (Qc z).re)
    (h : 0 ≤ Lexp n z) : 0 < (pn n z).re := by
  by_contra hneg
  have := Lexp_of_nonpos hn (not_lt.mp hneg)
  have hE : E0 z < 0 := by unfold E0; linarith
  nlinarith [sq_nonneg (pn n z).im]

lemma ee_ne_of_pos {n n' : ℝ × ℝ} (hn : IsUnitV n) (hn' : IsUnitV n') (hne : n ≠ n') {z : ℂ × ℂ}
    (h : 0 < (pn n z).re) (h' : 0 < (pn n' z).re) : ee n n' ≠ 0 := by
  intro he
  have := pn_fr' n n' (pn n z) (tn n z)
  rw [fr_pn_tn hn, he, cc_eq_neg_one hn hn' hne he] at this
  rw [this] at h'
  simp at h'
  linarith

lemma tn_inj {n n' : ℝ × ℝ} (hn : IsUnitV n) (he : ee n n' ≠ 0) {z z' : ℂ × ℂ}
    (h : tn n z = tn n z') (h' : tn n' z = tn n' z') : z = z' := by
  have e1 := tn_fr' n n' (pn n z) (tn n z)
  have e2 := tn_fr' n n' (pn n z') (tn n z')
  rw [fr_pn_tn hn] at e1 e2
  have hc : (ee n n' : ℂ) ≠ 0 := by exact_mod_cast he
  have hp : pn n z = pn n z' := by
    apply mul_left_cancel₀ hc
    rw [h', e2, ← h] at e1
    linear_combination e1
  rw [← fr_pn_tn hn z, ← fr_pn_tn hn z', h, hp]

/-- When `Re Q > 0` the maximum is attained by exactly two edges with independent tangents. -/
lemma leading_pair (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G) (S : StripData G)
    {z : ℂ × ℂ} (hz : z ∈ LimDir (Nonisol G)) (hQ : 0 < (Qc z).re) :
    ∃ n ∈ S.N, ∃ n' ∈ S.N, n ≠ n' ∧ ee n n' ≠ 0 ∧ Lexp n' z = Lexp n z ∧ 0 ≤ Lexp n z ∧
      ∀ m ∈ S.N, m ≠ n → m ≠ n' → Lexp m z < Lexp n z := by
  classical
  obtain ⟨n, hn, hmax⟩ := S.N.exists_max_image (fun n => Lexp n z) S.ne
  have h0 : 0 ≤ Lexp n z := by
    by_contra h
    exact not_all_neg S hz hQ fun m hm => (hmax m hm).trans_lt (not_le.mp h)
  obtain ⟨n', hn', hne, heq⟩ : ∃ n' ∈ S.N, n' ≠ n ∧ Lexp n' z = Lexp n z := by
    by_contra hcon
    push Not at hcon
    exact no_unique_leader hdisk hG S hz hQ hn h0 fun m hm hmn =>
      lt_of_le_of_ne (hmax m hm) (hcon m hm hmn)
  have hp := pn_pos_of_Lexp (S.unit n hn) hQ h0
  have hp' := pn_pos_of_Lexp (S.unit n' hn') hQ (heq ▸ h0)
  have he := ee_ne_of_pos (S.unit n hn) (S.unit n' hn') hne.symm hp hp'
  refine ⟨n, hn, n', hn', hne.symm, he, heq, h0, fun m hm h1 h2 => ?_⟩
  refine lt_of_le_of_ne (hmax m hm) fun h3 => ?_
  have hpm := pn_pos_of_Lexp (S.unit m hm) hQ (h3 ▸ h0)
  have e1 := ee_ne_of_pos (S.unit n hn) (S.unit m hm) h1.symm hp hpm
  have e2 := ee_ne_of_pos (S.unit n' hn') (S.unit m hm) h2.symm hp' hpm
  set lam := Lexp n z with hlam
  have form : ∀ m : ℝ × ℝ, IsUnitV m → 0 < (pn m z).re → Lexp m z = lam →
      ((z.2 ^ 2).re + 2 * lam) * m.1 ^ 2 + ((z.1 ^ 2).re + 2 * lam) * m.2 ^ 2 -
        2 * (z.1 * z.2).re * (m.1 * m.2) = 0 := by
    intro m hmu hmp hml
    rw [Lexp_of_nonneg hmp.le, Et_eq] at hml
    unfold IsUnitV at hmu
    simp only [tn, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add, add_zero] at hml
    simp only [sq, Complex.mul_re]
    linear_combination (-2) * hml + 2 * lam * hmu
  obtain ⟨hA, hB⟩ := three_dirs (form n (S.unit n hn) hp rfl) (form n' (S.unit n' hn') hp' heq)
    (form m (S.unit m hm) hpm h3) he e1 e2
  have : (Qc z).re = (z.1 ^ 2).re + (z.2 ^ 2).re := by simp [Qc]
  linarith

lemma ind_pair {n n' : ℝ × ℝ} (hn : IsUnitV n) (hn' : IsUnitV n') (hne : n ≠ n')
    (he : ee n n' ≠ 0) : ∃ κ > 0, ∀ c : ℝ × ℝ → ℂ, ∀ m ∈ ({n, n'} : Finset (ℝ × ℝ)),
      ‖c m‖ ≤ κ * ‖∑ m ∈ ({n, n'} : Finset (ℝ × ℝ)), c m • tauC m‖ := by
  have hep : 0 < |ee n n'| := abs_pos.mpr he
  refine ⟨2 / |ee n n'|, by positivity, fun c m hm => ?_⟩
  rw [Finset.sum_pair hne]
  set v := c n • tauC n + c n' • tauC n' with hv
  have e1 : pn n' v = c n * ee n n' := by
    simp [hv, pn, tauC, ee]; ring
  have e2 : pn n v = -(c n' * ee n n') := by
    simp [hv, pn, tauC, ee]; ring
  have h1 := norm_pn_le hn' v
  have h2 := norm_pn_le hn v
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [e2, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hep]
  rcases Finset.mem_insert.mp hm with rfl | hm
  · exact h1
  · rw [Finset.mem_singleton.mp hm]; exact h2

/-- **Positive ties are impossible.** -/
theorem no_positive (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G) (S : StripData G)
    {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ LimDir (Nonisol G)) (hQ₀ : 0 < (Qc z₀).re) {n₀ : ℝ × ℝ}
    (hn₀ : n₀ ∈ S.N) (hL₀ : 0 < Lexp n₀ z₀) : False := by
  classical
  have hQc : Continuous fun z => (Qc z).re := by unfold Qc; fun_prop
  let U : Set (ℂ × ℂ) := {z | 0 < (Qc z).re} ∩ ⋃ n ∈ S.N, {z | 0 < Lexp n z}
  have hU : IsOpen U := (isOpen_lt continuous_const hQc).inter
    (isOpen_biUnion fun n _ => isOpen_lt continuous_const (continuous_Lexp n))
  let Zs : Finset ℂ := S.N.biUnion fun n => S.Z n 1 ∪ S.Z n (-1)
  let s : Finset ((ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℂ × ℂ) := (S.N ×ˢ S.N ×ˢ ({1, -1} : Finset ℝ) ×ˢ Zs ×ˢ Zs).filter
    fun i => ee i.1 i.2.1 ≠ 0 ∧ i.2.2.2.1 ≠ i.2.2.2.2
  let A : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℂ × ℂ → Set (ℂ × ℂ) := fun i =>
    {z | ((i.2.2.2.1 - i.2.2.2.2) * (i.2.2.1 * tn i.1 z)).re = 0} ∩
    ({z | Lexp i.2.1 z = Lexp i.1 z} ∩ ⋂ m ∈ S.N, {z | Lexp m z ≤ Lexp i.1 z})
  have hA : ∀ i ∈ s, IsClosed (A i) := fun i _ => by
    have ht := continuous_tn i.1
    refine (isClosed_eq (by fun_prop) continuous_const).inter
      ((isClosed_eq (continuous_Lexp _) (continuous_Lexp _)).inter
        (isClosed_biInter fun m _ => isClosed_le (continuous_Lexp _) (continuous_Lexp _)))
  obtain ⟨⟨n, n', σ, w, w'⟩, hi, z, ⟨hzY, hzU⟩, hev⟩ := closed_cover s A hA (LimDir (Nonisol G)) U hU
    ⟨z₀, hz₀, hQ₀, mem_biUnion hn₀ hL₀⟩ (by
      rintro z ⟨hzY, hzQ, hzL⟩
      obtain ⟨n₁, hn₁, hL₁⟩ := mem_iUnion₂.mp hzL
      obtain ⟨n, hn, n', hn', hne, he, heq, h0, hoth⟩ := leading_pair hdisk hG S hzY hzQ
      have hmax : ∀ m ∈ S.N, Lexp m z ≤ Lexp n z := fun m hm => by
        by_cases h1 : m = n
        · rw [h1]
        · by_cases h2 : m = n'
          · rw [h2, heq]
          · exact (hoth m hm h1 h2).le
      have hpos : 0 < Lexp n z := lt_of_lt_of_le hL₁ (hmax n₁ hn₁)
      obtain ⟨m₀, ⟨hm1, hm2⟩, hm3⟩ : ∃ m₀, (0 < m₀ ∧ m₀ < Lexp n z) ∧
          ∀ m ∈ S.N \ {n, n'}, Lexp m z < m₀ := by
        have h1 : ∀ᶠ x in 𝓝[<] (Lexp n z), ∀ m ∈ S.N \ {n, n'}, Lexp m z < x := by
          rw [Filter.eventually_all_finset]; intro m hm
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          exact nhdsWithin_le_nhds (lt_mem_nhds (hoth m hm.1 hm.2.1 hm.2.2))
        obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsLT hpos)).exists
        exact ⟨x, hx', hx⟩
      obtain ⟨κ, hκ, hind⟩ := ind_pair (S.unit n hn) (S.unit n' hn') hne he
      obtain ⟨m, hm, σ, hσ, w, hw, w', hw', hww, htie⟩ := slope_tie S hzY hzQ.le hm1
        (W := {n, n'}) (by
          intro m hm; rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hn
          · rw [Finset.mem_singleton.mp hm]; exact hn') (by simp) (by
          intro m hm; rcases Finset.mem_insert.mp hm with rfl | hm
          · exact ⟨hm2, pn_pos_of_Lexp (S.unit m hn) hzQ h0⟩
          · rw [Finset.mem_singleton.mp hm]
            exact ⟨heq ▸ hm2, pn_pos_of_Lexp (S.unit n' hn') hzQ (heq ▸ h0)⟩) hm3 hκ hind
      have hZs : ∀ m ∈ S.N, ∀ x ∈ S.Z m σ, x ∈ Zs := fun m hm x hx => by
        refine Finset.mem_biUnion.mpr ⟨m, hm, ?_⟩
        rcases hσ with rfl | rfl
        · exact Finset.mem_union_left _ hx
        · exact Finset.mem_union_right _ hx
      have hσ' : σ ∈ ({1, -1} : Finset ℝ) := by simpa using hσ
      rcases Finset.mem_insert.mp hm with rfl | hm
      · refine ⟨(m, n', σ, w, w'), Finset.mem_filter.mpr ⟨?_, he, hww⟩, htie, heq,
          mem_iInter₂.mpr hmax⟩
        simp only [Finset.mem_product]
        exact ⟨hn, hn', hσ', hZs m hn w hw, hZs m hn w' hw'⟩
      · rw [Finset.mem_singleton.mp hm] at hw hw' htie
        refine ⟨(n', n, σ, w, w'), Finset.mem_filter.mpr ⟨?_, ?_, hww⟩, htie, heq.symm,
          mem_iInter₂.mpr fun m hm => (hmax m hm).trans heq.ge⟩
        · simp only [Finset.mem_product]
          exact ⟨hn', hn, hσ', hZs n' hn' w hw, hZs n' hn' w' hw'⟩
        · have : ee n' n = -ee n n' := by unfold ee; ring
          show ee n' n ≠ 0
          rw [this]; exact neg_ne_zero.mpr he)
  obtain ⟨hprod, he, hww⟩ := Finset.mem_filter.mp hi
  simp only [Finset.mem_product] at hprod he hww
  obtain ⟨hn, hn', hσ, -, -⟩ := hprod
  have hσ0 : (σ : ℂ) ≠ 0 := by
    have : σ = 1 ∨ σ = -1 := by simpa using hσ
    rcases this with rfl | rfl <;> simp
  -- on the piece both exponents are the tangential ones
  have key : ∀ x ∈ LimDir (Nonisol G), x ∈ U → x ∈ A (n, n', σ, w, w') →
      ((w - w') * (σ * tn n x)).re = 0 ∧ (tn n x ^ 2 - tn n' x ^ 2).re = 0 ∧ tn n' x ≠ 0 := by
    rintro x - ⟨hxQ, hxL⟩ ⟨h1, h2, h3⟩
    obtain ⟨n₁, hn₁, hL₁⟩ := mem_iUnion₂.mp hxL
    have hpos : 0 < Lexp n x := lt_of_lt_of_le hL₁ (mem_iInter₂.mp h3 n₁ hn₁)
    have h2 : Lexp n' x = Lexp n x := h2
    have hpos' : 0 < Lexp n' x := by rw [h2]; exact hpos
    have q1 := Lexp_of_nonneg (pn_pos_of_Lexp (S.unit n hn) hxQ hpos.le).le
    have q2 := Lexp_of_nonneg (pn_pos_of_Lexp (S.unit n' hn') hxQ hpos'.le).le
    refine ⟨h1, ?_, fun h0 => ?_⟩
    · rw [q1, q2] at h2; unfold Et at h2
      rw [Complex.sub_re]; linarith
    · rw [q2, h0] at hpos'; simp [Et] at hpos'
  obtain ⟨k1, k2, k3⟩ := key z hzY hzU (hev.self_of_nhds hzY)
  have hdt : ∀ m, Differentiable ℂ (tn m) := fun m => by unfold tn; fun_prop
  refine limDir_no_peak hdisk hG (f₁ := fun x => (w - w') * (σ * tn n x))
    (f₂ := fun x => tn n x ^ 2 - tn n' x ^ 2)
    (((hdt n).const_mul _).const_mul _) (((hdt n).pow 2).sub ((hdt n').pow 2)) hzY ?_ ?_
  · filter_upwards [hev, hU.mem_nhds hzU] with x hx hxU hxY
    obtain ⟨j1, j2, -⟩ := key x hxY hxU (hx hxY)
    exact ⟨j1.trans k1.symm, j2.trans k2.symm⟩
  · have hne : tn n' z ≠ -tn n' z := fun h => k3 (by
      have : (2:ℂ) * tn n' z = 0 := by linear_combination h
      simpa using this)
    filter_upwards [(continuous_tn n').continuousAt.eventually_ne hne] with x hx e1 e2
    have t1 : tn n x = tn n z :=
      mul_left_cancel₀ hσ0 (mul_left_cancel₀ (sub_ne_zero.mpr hww) e1)
    have t2 : tn n' x ^ 2 = tn n' z ^ 2 := by
      simp only [t1] at e2; linear_combination -e2
    exact tn_inj (S.unit n hn) he t1 ((sq_eq_sq_iff_eq_or_eq_neg.mp t2).resolve_right hx)

/-- **Equation (eq:cone).** Every limit direction has `Re Q ≤ 0`. -/
theorem limDir_re_nonpos (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G)
    (S : StripData G) {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ LimDir (Nonisol G)) : (Qc z₀).re ≤ 0 := by
  classical
  by_contra hQ₀
  rw [not_le] at hQ₀
  have hQc : Continuous fun z => (Qc z).re := by unfold Qc; fun_prop
  let s : Finset ((ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ) := (S.N ×ˢ S.N ×ˢ ({1, -1} : Finset ℝ) ×ˢ ({1, -1} : Finset ℝ)).filter
    fun i => ee i.1 i.2.1 ≠ 0
  let A : (ℝ × ℝ) × (ℝ × ℝ) × ℝ × ℝ → Set (ℂ × ℂ) := fun i =>
    {z | (tn i.1 z).re = i.2.2.1 * (tn i.1 z).im} ∩ {z | (tn i.2.1 z).re = i.2.2.2 * (tn i.2.1 z).im}
  have hA : ∀ i ∈ s, IsClosed (A i) := fun i _ => by
    have h1 := continuous_tn i.1
    have h2 := continuous_tn i.2.1
    exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
  have hsg : ∀ t : ℂ, Et t = 0 → ∃ a ∈ ({1, -1} : Finset ℝ), t.re = a * t.im := by
    intro t ht
    rw [Et_eq] at ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : t.re ^ 2 = t.im ^ 2) with h | h
    · exact ⟨1, by simp, by linarith⟩
    · exact ⟨-1, by simp, by linarith⟩
  obtain ⟨⟨n, n', a, b⟩, hi, z, ⟨hzY, hzU⟩, hev⟩ := closed_cover s A hA (LimDir (Nonisol G))
    {z | 0 < (Qc z).re} (isOpen_lt continuous_const hQc) ⟨z₀, hz₀, hQ₀⟩ (by
      rintro z ⟨hzY, hzQ⟩
      obtain ⟨n, hn, n', hn', hne, he, heq, h0, -⟩ := leading_pair hdisk hG S hzY hzQ
      have hz0 : Lexp n z = 0 :=
        le_antisymm (not_lt.mp fun h => no_positive hdisk hG S hzY hzQ hn h) h0
      have q1 := Lexp_of_nonneg (pn_pos_of_Lexp (S.unit n hn) hzQ h0).le
      have q2 := Lexp_of_nonneg (pn_pos_of_Lexp (S.unit n' hn') hzQ (heq ▸ h0)).le
      obtain ⟨a, ha, ha'⟩ := hsg _ (q1.symm.trans hz0)
      obtain ⟨b, hb, hb'⟩ := hsg _ (q2.symm.trans (heq.trans hz0))
      refine ⟨(n, n', a, b), Finset.mem_filter.mpr ⟨?_, he⟩, ha', hb'⟩
      simp only [Finset.mem_product]
      exact ⟨hn, hn', ha, hb⟩)
  obtain ⟨hprod, he⟩ := Finset.mem_filter.mp hi
  simp only [Finset.mem_product] at hprod he
  obtain ⟨hn, hn', ha, hb⟩ := hprod
  have hdt : ∀ m, Differentiable ℂ (tn m) := fun m => by unfold tn; fun_prop
  have hre : ∀ (a : ℝ) (t : ℂ), t.re = a * t.im → ((1 + a * I) * t).re = 0 := by
    intro a t h; simp [h]
  have hnz : ∀ a : ℝ, (1 + a * I : ℂ) ≠ 0 := fun a h => by
    have := congrArg Complex.re h; simp at this
  obtain ⟨k1, k2⟩ := hev.self_of_nhds hzY
  refine limDir_no_peak hdisk hG (f₁ := fun x => (1 + a * I) * tn n x)
    (f₂ := fun x => (1 + b * I) * tn n' x) ((hdt n).const_mul _) ((hdt n').const_mul _) hzY ?_ ?_
  · filter_upwards [hev] with x hx hxY
    obtain ⟨j1, j2⟩ := hx hxY
    exact ⟨(hre a _ j1).trans (hre a _ k1).symm, (hre b _ j2).trans (hre b _ k2).symm⟩
  · exact Eventually.of_forall fun x e1 e2 => tn_inj (S.unit n hn) he
      (mul_left_cancel₀ (hnz a) e1) (mul_left_cancel₀ (hnz b) e2)

/-! ### The boundary directions `Re Q = 0` -/

set_option maxHeartbeats 1000000 in
/-- The connected level curve of `Q` through a boundary direction stays in the limit set. -/
lemma level_curve (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G) (S : StripData G)
    {z : ℂ × ℂ} (hz : z ∈ LimDir (Nonisol G)) (hQ : (Qc z).re = 0) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (hu : uc ς z ≠ 0) (ζ : ℂ) :
    nl ς (uc ς z * cexp ζ) (uc (-ς) z * cexp (-ζ)) ∈ LimDir (Nonisol G) := by
  set Y := LimDir (Nonisol G) with hY
  set u₀ := uc ς z with hu₀
  set v₀ := uc (-ς) z with hv₀
  set Φ : ℂ → ℂ × ℂ := fun ζ => nl ς (u₀ * cexp ζ) (v₀ * cexp (-ζ)) with hΦ
  have hΦu : ∀ ζ, uc ς (Φ ζ) = u₀ * cexp ζ := fun ζ => uc_nl hς _ _
  have hΦ0 : ∀ ζ, Φ ζ ≠ 0 := fun ζ h => by
    have := hΦu ζ
    rw [h] at this
    simp [uc] at this
    exact hu this
  have hΦQ : ∀ ζ, Qc (Φ ζ) = Qc z := fun ζ => by
    rw [Qc_uc hς, hΦu, Qc_uc hς z, ← hu₀, ← hv₀, show uc (-ς) (Φ ζ) = v₀ * cexp (-ζ) from
      uc_neg_nl hς _ _]
    have : cexp ζ * cexp (-ζ) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (u₀ * v₀) * this
  have hΦc : Continuous Φ := (continuous_nl ς).comp
    ((by fun_prop : Continuous fun ζ => u₀ * cexp ζ).prodMk
      (by fun_prop : Continuous fun ζ => v₀ * cexp (-ζ)))
  have hAcl : IsClosed (Φ ⁻¹' Y) := isClosed_of_closure_subset fun ζ hζ =>
    limDir_closed (map_mem_closure hΦc hζ fun x hx => hx) (hΦ0 ζ)
  have hA0 : (0:ℂ) ∈ Φ ⁻¹' Y := by
    show nl ς (u₀ * cexp 0) (v₀ * cexp (-0)) ∈ Y
    rw [neg_zero, Complex.exp_zero, mul_one, mul_one, hu₀, hv₀, nl_uc hς]; exact hz
  by_contra hζ₀
  change ζ ∉ Φ ⁻¹' Y at hζ₀
  obtain ⟨ζs, hζs, hdist⟩ := hAcl.exists_infDist_eq_dist ⟨0, hA0⟩ ζ
  have hnear : ∀ x ∈ Φ ⁻¹' Y, ‖ζs - ζ‖ ≤ ‖x - ζ‖ := fun x hx => by
    rw [← dist_eq_norm, ← dist_eq_norm, dist_comm ζs, dist_comm x, ← hdist]
    exact infDist_le_dist_of_mem hx
  have hbne : ζs - ζ ≠ 0 := sub_ne_zero.mpr fun h => hζ₀ (h ▸ hζs)
  set zs := Φ ζs with hzs
  set us := u₀ * cexp ζs with hus
  have hus0 : us ≠ 0 := mul_ne_zero hu (Complex.exp_ne_zero _)
  set ζf : ℂ × ℂ → ℂ := fun x => ζs + log (uc ς x / us) with hζf
  have hucd : Differentiable ℂ (uc ς) := by unfold uc; fun_prop
  have hQd : Differentiable ℂ Qc := by unfold Qc; fun_prop
  have hzsu : uc ς zs / us = 1 := by rw [hzs, hΦu, ← hus, div_self hus0]
  have hζfs : ζf zs = ζs := by simp [hζf, hzsu]
  have hslit : ∀ᶠ x in 𝓝 zs, uc ς x / us ∈ slitPlane :=
    (hucd.continuous.div_const us).continuousAt.eventually
      (isOpen_slitPlane.mem_nhds (by show uc ς zs / us ∈ slitPlane; rw [hzsu]; exact one_mem_slitPlane))
  have hζfd : ∀ x, uc ς x / us ∈ slitPlane → DifferentiableAt ℂ ζf x := fun x hx => by
    have h1 : DifferentiableAt ℂ (fun y => uc ς y / us) x := by
      have := hucd x; fun_prop
    exact (h1.clog hx).const_add ζs
  have hsne : ∀ᶠ x in 𝓝 zs, ζf x ≠ ζ :=
    (hζfd zs (by rw [hzsu]; exact one_mem_slitPlane)).continuousAt.eventually_ne (by
      rw [hζfs]; exact sub_ne_zero.mp hbne)
  have hVs : ∀ᶠ x in 𝓝 zs, -(1/2 : ℝ) < (Qc x - Qc zs).re := by
    have : Continuous fun x => (Qc x - Qc zs).re := by have := hQd.continuous; fun_prop
    exact (this.tendsto zs).eventually (lt_mem_nhds (by simp))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hslit.and (hsne.and (hVs.and (isOpen_ne.mem_nhds (hΦ0 ζs)))))
  set N := closedBall zs (ε / 2) with hN
  have hNb : N ⊆ ball zs ε := closedBall_subset_ball (by linarith)
  let g₁ : ℂ × ℂ → ℂ := fun x => (ζs - ζ) / (ζf x - ζ)
  let g₂ : ℂ × ℂ → ℂ := fun x => (Qc x - Qc zs) + (Qc x - Qc zs) ^ 2
  have hg₁ : DifferentiableOn ℂ g₁ (ball zs ε) := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hball x hx
    have h3 := hζfd x h1
    have h4 : ζf x - ζ ≠ 0 := sub_ne_zero.mpr h2
    have h5 : DifferentiableAt ℂ (fun y => (ζs - ζ) / (ζf y - ζ)) x := by
      fun_prop (disch := exact h4)
    exact h5.differentiableWithinAt
  have hg₂ : Differentiable ℂ g₂ := (hQd.sub_const _).add ((hQd.sub_const _).pow 2)
  have hk : ∀ k : ℕ, ∃ y ∈ Y ∩ frontier N, 1 ≤ (g₁ y).re + k * (g₂ y).re := by
    intro k
    obtain ⟨y, hy, h⟩ := limDir_max hdisk hG (isCompact_closedBall zs (ε/2)) isOpen_ball hNb
      (fun h0 => (hball 0 (hNb h0)).2.2.2 rfl) (φ := fun x => g₁ x + (k:ℂ) * g₂ x)
      (hg₁.add (hg₂.const_mul _).differentiableOn) (hζs : zs ∈ Y) (by
        rw [interior_closedBall _ (by positivity)]; exact mem_ball_self (by positivity))
    refine ⟨y, hy, ?_⟩
    have e1 : g₁ zs = 1 := by simp only [g₁, hζfs]; exact div_self hbne
    have e2 : g₂ zs = 0 := by simp [g₂]
    have e3 : ∀ w : ℂ, ((k:ℂ) * w).re = k * w.re := fun w => by
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
    rw [e1, e2, mul_zero, add_zero, Complex.one_re, Complex.add_re, e3] at h
    exact h
  choose y hy hyk using hk
  have hfN : frontier N ⊆ N := isClosed_closedBall.frontier_subset
  have hfc : IsCompact (frontier N) :=
    (isCompact_closedBall zs (ε/2)).of_isClosed_subset isClosed_frontier hfN
  obtain ⟨a, haf, ψ, hψ, hψt⟩ := hfc.tendsto_subseq (fun k => (hy k).2)
  have hab := hball a (hNb (hfN haf))
  have haY : a ∈ Y := limDir_closed (mem_closure_of_tendsto hψt
    (Eventually.of_forall fun k => (hy _).1)) hab.2.2.2
  have hg2le : ∀ x ∈ Y, x ∈ ball zs ε → (g₂ x).re ≤ 0 ∧ ((g₂ x).re = 0 → Qc x = Qc zs) := by
    intro x hx hxb
    have h1 := (hball x hxb).2.2.1
    have h2 := limDir_re_nonpos hdisk hG S hx
    have h3 : (Qc zs).re = 0 := by rw [hzs, hΦQ]; exact hQ
    set V := Qc x - Qc zs with hV
    have h4 : V.re ≤ 0 := by rw [hV, Complex.sub_re, h3]; linarith
    have h5 : (g₂ x).re = V.re * (1 + V.re) - V.im ^ 2 := by
      show (V + V ^ 2).re = _
      simp [sq]; ring
    have h6 : V.re * (1 + V.re) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h4 (by linarith)
    refine ⟨by rw [h5]; nlinarith [sq_nonneg V.im], fun h0 => ?_⟩
    rw [h5] at h0
    have h7 : V.im = 0 := pow_eq_zero_iff two_ne_zero |>.mp
      (le_antisymm (by linarith) (sq_nonneg _))
    have h8 : V.re = 0 := by
      rw [h7] at h0
      have : V.re * (1 + V.re) = 0 := by simpa using h0
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · linarith
    exact sub_eq_zero.mp (Complex.ext h8 h7)
  have hcg1 : ContinuousAt (fun x => (g₁ x).re) a :=
    Complex.continuous_re.continuousAt.comp
      (hg₁.continuousOn.continuousAt (isOpen_ball.mem_nhds (hNb (hfN haf))))
  have t1 : Tendsto (fun k => (g₁ (y (ψ k))).re) atTop (𝓝 (g₁ a).re) := hcg1.tendsto.comp hψt
  have t2 : Tendsto (fun k => (g₂ (y (ψ k))).re) atTop (𝓝 (g₂ a).re) :=
    ((Complex.continuous_re.comp hg₂.continuous).tendsto a).comp hψt
  have hg1a : 1 ≤ (g₁ a).re := ge_of_tendsto' t1 fun k => by
    have := hyk (ψ k)
    have h2 := (hg2le _ (hy (ψ k)).1 (hNb (hfN (hy (ψ k)).2))).1
    nlinarith [(Nat.cast_nonneg (ψ k) : (0:ℝ) ≤ _)]
  have hg2a : (g₂ a).re = 0 := by
    by_contra hne
    have hlt := lt_of_le_of_ne (hg2le a haY (hNb (hfN haf))).1 hne
    have hψr : Tendsto (fun k => ((ψ k : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hψ.tendsto_atTop
    have h3 := (hψr.atTop_mul_neg hlt t2).eventually_le_atBot (-(g₁ a).re - 1)
    obtain ⟨k, c1, c2⟩ := (h3.and (t1.eventually (gt_mem_nhds (lt_add_one (g₁ a).re)))).exists
    have := hyk (ψ k)
    linarith
  have hQa := (hg2le a haY (hNb (hfN haf))).2 hg2a
  -- `a` lies on the level curve
  have hua0 : uc ς a ≠ 0 := fun h0 => by
    have := hab.1; rw [h0, zero_div] at this; exact zero_notMem_slitPlane this
  have hexp : u₀ * cexp (ζf a) = uc ς a := by
    simp only [hζf]
    rw [Complex.exp_add, Complex.exp_log (div_ne_zero hua0 hus0), hus]
    have := Complex.exp_ne_zero ζs
    field_simp
  have hΦa : Φ (ζf a) = a := by
    have h1 : v₀ * cexp (-(ζf a)) = uc (-ς) a := by
      apply mul_left_cancel₀ hua0
      rw [← Qc_uc hς, hQa, hzs, hΦQ, Qc_uc hς z, ← hu₀, ← hv₀, ← hexp]
      have : cexp (ζf a) * cexp (-(ζf a)) = 1 := by rw [← Complex.exp_add]; simp
      linear_combination (u₀ * v₀) * this
    show nl ς (u₀ * cexp (ζf a)) (v₀ * cexp (-(ζf a))) = a
    rw [hexp, h1, nl_uc hς]
  have hin := hnear (ζf a) (by show Φ (ζf a) ∈ Y; rw [hΦa]; exact haY)
  have hne2 : ζf a - ζ ≠ 0 := sub_ne_zero.mpr hab.2.1
  have hn1 : ‖g₁ a‖ ≤ 1 := by
    simp only [g₁]; rw [norm_div, div_le_one (norm_pos_iff.mpr hne2)]; exact hin
  have hg1eq : g₁ a = 1 := by
    have h1 : ‖g₁ a‖ ^ 2 = (g₁ a).re ^ 2 + (g₁ a).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖g₁ a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hn1
    refine Complex.ext ?_ ?_
    · rw [Complex.one_re]; nlinarith [sq_nonneg (g₁ a).im]
    · rw [Complex.one_im]
      exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by nlinarith) (sq_nonneg _))
  have hζa : ζf a = ζs := by
    have : ζs - ζ = ζf a - ζ := by
      simp only [g₁] at hg1eq; rwa [div_eq_one_iff_eq hne2] at hg1eq
    linear_combination -this
  have haz : a = zs := by rw [← hΦa, hζa]
  have := frontier_closedBall_subset_sphere haf
  rw [haz, mem_sphere, dist_self] at this
  linarith

/-- A whole punctured null line lies in the limit set. -/
lemma null_line (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G) (S : StripData G)
    {z : ℂ × ℂ} (hz : z ∈ LimDir (Nonisol G)) (hQ : (Qc z).re = 0) :
    ∃ ς : ℝ, (ς = 1 ∨ ς = -1) ∧ ∀ u : ℂ, u ≠ 0 → nl ς u 0 ∈ LimDir (Nonisol G) := by
  obtain ⟨ς, hς, hu⟩ := exists_uc_ne hz.1
  refine ⟨ς, hς, fun u hu' => ?_⟩
  obtain ⟨α, hα⟩ : ∃ α, uc ς z * cexp α = u :=
    ⟨log (u / uc ς z), by rw [Complex.exp_log (div_ne_zero hu' hu)]; field_simp⟩
  refine nl_limit hς hu' (v := uc (-ς) z * cexp (-α)) tendsto_exp_two fun k => ?_
  have h1 := limDir_smul (level_curve hdisk hG S hz hQ hς hu (α + ((k:ℝ):ℂ)))
    (Real.exp_pos (-(k:ℝ)))
  rwa [nl_shift, hα] at h1

lemma phase_ne {c : ℂ} (hc : c ≠ 0) : ∀ᶠ θ : ℝ in 𝓝[≠] 0, (c * cexp (θ * I)).re ≠ 0 := by
  have e : ∀ θ : ℝ, (c * cexp (θ * I)).re = c.re * Real.cos θ - c.im * Real.sin θ := fun θ => by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  suffices h : ∀ᶠ θ in 𝓝[≠] (0:ℝ), c.re * Real.cos θ - c.im * Real.sin θ ≠ 0 from
    h.mono fun θ hθ => by rw [e]; exact hθ
  by_cases h : c.re = 0
  · have him : c.im ≠ 0 := fun h' => hc (Complex.ext h h')
    have h1 : ∀ᶠ θ in 𝓝 (0:ℝ), θ ∈ Ioo (-Real.pi) Real.pi :=
      Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with θ h2 h3
    rw [h, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero him fun h4 => h3 ((Real.sin_eq_zero_iff_of_lt_of_lt h2.1 h2.2).mp h4)
  · refine nhdsWithin_le_nhds ?_
    have : Continuous fun θ : ℝ => c.re * Real.cos θ - c.im * Real.sin θ := by fun_prop
    exact this.continuousAt.eventually_ne (by simpa using h)

set_option maxHeartbeats 1000000 in
/-- **No boundary directions.** -/
theorem no_boundary (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G) (S : StripData G)
    {z : ℂ × ℂ} (hz : z ∈ LimDir (Nonisol G)) (hQ : (Qc z).re = 0) : False := by
  classical
  obtain ⟨ς, hς, hnull⟩ := null_line hdisk hG S hz hQ
  obtain ⟨n, hn⟩ := S.ne
  have hu := S.unit n hn
  set F : ℝ → ℂ × ℂ := fun θ => fr n (cexp (θ * I)) (-(ς * I) * cexp (θ * I)) with hF
  have hFc : Continuous F := (continuous_fr n).comp
    ((by fun_prop : Continuous fun θ : ℝ => cexp (θ * I)).prodMk
      (by fun_prop : Continuous fun θ : ℝ => -(ς * I) * cexp (θ * I)))
  have hFY : ∀ θ, F θ ∈ LimDir (Nonisol G) := fun θ => by
    have hn0 : (n.1 : ℂ) + ς * I * n.2 ≠ 0 := fun h => by
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      have h3 : n.2 = 0 := by rcases hς with rfl | rfl <;> simpa using h2
      unfold IsUnitV at hu; rw [h1, h3] at hu; norm_num at hu
    have := hnull (2 * cexp (θ * I) * (n.1 + ς * I * n.2))
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)) hn0)
    convert this using 1
    simp only [hF, fr, nl]
    refine Prod.ext (by ring) ?_
    show cexp (θ * I) * n.2 + -(ς * I) * cexp (θ * I) * n.1 =
      -(ς * I * (2 * cexp (θ * I) * (n.1 + ς * I * n.2) - 0)) / 2
    linear_combination (cexp (θ * I) * n.2 * I ^ 2) * sgn_sq hς + (cexp (θ * I) * n.2) * I_sq
  have hF0 : F 0 = fr n 1 (-(ς * I)) := by simp [hF]
  have hςr : ς ^ 2 = 1 := by rcases hς with rfl | rfl <;> norm_num
  have hL0 : Lexp n (F 0) = 1 / 2 := by
    rw [hF0, Lexp_of_nonneg (by rw [pn_fr hu]; simp), tn_fr hu, Et_eq]
    simp [hςr]
  have hothers : ∀ n' ∈ S.N \ {n}, Lexp n' (F 0) < 1 / 2 := by
    intro n' hn'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hn'
    have hu' := S.unit n' hn'.1
    have hce := cc_ee hu hu'
    by_cases he : ee n n' = 0
    · rw [hF0]; unfold Lexp
      rw [tn_fr', pn_fr', he, cc_eq_neg_one hu hu' (Ne.symm hn'.2) he, Et_eq]
      simp [hςr]
    · refine (Lexp_le_Et n' _).trans_lt ?_
      rw [hF0, tn_fr', Et_eq]
      have : 0 < ee n n' ^ 2 := by positivity
      simp only [Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re,
        Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im]
      nlinarith
  obtain ⟨m₀, hm₀, hm1, hm2⟩ : ∃ m₀, (∀ m ∈ S.N \ {n}, Lexp m (F 0) < m₀) ∧ 0 < m₀ ∧
      m₀ < 1 / 2 := by
    have h1 : ∀ᶠ x in 𝓝[<] (1/2 : ℝ), ∀ m ∈ S.N \ {n}, Lexp m (F 0) < x := by
      rw [Filter.eventually_all_finset]; intro m hm
      exact nhdsWithin_le_nhds (lt_mem_nhds (hothers m hm))
    obtain ⟨x, hx, hx'⟩ := (h1.and (Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1/2))).exists
    exact ⟨x, hx, hx'.1, hx'.2⟩
  have a1 : ∀ᶠ θ in 𝓝 (0:ℝ), ∀ m ∈ S.N \ {n}, Lexp m (F θ) < m₀ := by
    rw [Filter.eventually_all_finset]; intro m hm
    exact (((continuous_Lexp m).comp hFc).tendsto 0).eventually (gt_mem_nhds (hm₀ m hm))
  have a2 : ∀ᶠ θ in 𝓝 (0:ℝ), m₀ < Lexp n (F θ) :=
    (((continuous_Lexp n).comp hFc).tendsto 0).eventually (lt_mem_nhds (by
      show m₀ < Lexp n (F 0); rw [hL0]; exact hm2))
  have a3 : ∀ᶠ θ in 𝓝 (0:ℝ), 0 < (pn n (F θ)).re :=
    ((Complex.continuous_re.comp ((continuous_pn n).comp hFc)).tendsto 0).eventually
      (lt_mem_nhds (by show 0 < (pn n (F 0)).re; rw [hF0, pn_fr hu]; simp))
  have hςc : -((ς:ℂ) * I) ≠ 0 := by
    rcases hς with rfl | rfl <;> simp
  have a4 : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ᶠ θ in 𝓝[≠] (0:ℝ), ∀ w ∈ S.Z n σ, ∀ w' ∈ S.Z n σ,
      w ≠ w' → ((w - w') * (σ * tn n (F θ))).re ≠ 0 := by
    intro σ hσ
    rw [Filter.eventually_all_finset]; intro w _
    rw [Filter.eventually_all_finset]; intro w' _
    by_cases hww : w = w'
    · exact Eventually.of_forall fun _ h => absurd hww h
    have hσ0 : (σ:ℂ) ≠ 0 := by rcases hσ with rfl | rfl <;> simp
    have := phase_ne (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hww) hσ0) hςc)
    filter_upwards [this] with θ hθ _
    rw [hF, tn_fr hu]
    convert hθ using 2; ring
  obtain ⟨θ, b1, b2, b3, b4, b5⟩ := ((a1.filter_mono nhdsWithin_le_nhds).and ((a2.filter_mono nhdsWithin_le_nhds).and
    ((a3.filter_mono nhdsWithin_le_nhds).and ((a4 1 (Or.inl rfl)).and (a4 (-1) (Or.inr rfl)))))).exists
  have hQθ : 0 ≤ (Qc (F θ)).re := by
    have : Qc (F θ) = 0 := by
      rw [hF, Qc_fr hu]
      linear_combination (cexp (θ * I) ^ 2 * I ^ 2) * sgn_sq hς + cexp (θ * I) ^ 2 * I_sq
    rw [this]; simp
  obtain ⟨m, hm, σ, hσ, w, hw, w', hw', hww, htie⟩ := slope_tie S (hFY θ) hQθ hm1 (W := {n})
    (by simpa using hn) (by simp) (by
      intro m hm; rw [Finset.mem_singleton.mp hm]; exact ⟨b2, b3⟩) b1 (κ := 2) two_pos (by
      intro c m hm
      rw [Finset.mem_singleton.mp hm, Finset.sum_singleton]
      have := norm_tn_le hu (c n • tauC n)
      rwa [tn_tauC hu] at this)
  rw [Finset.mem_singleton.mp hm] at hw hw' htie
  rcases hσ with rfl | rfl
  · exact b4 w hw w' hw' hww htie
  · exact b5 w hw w' hw' hww htie

/-- **Exclusion of complex stationary curves.**  Under the conclusions of Lemmas 1 and 2, every
fixed point of `G` is isolated. -/
theorem nonisol_empty (hdisk : HolomorphicDiskTheorem) (hG : Differentiable ℂ G)
    (S : StripData G) : Nonisol G = ∅ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hQd : Differentiable ℂ Qc := by unfold Qc; fun_prop
  have hk : ∀ k : ℕ, ∃ x ∈ Nonisol G, ‖x‖ = ‖x₀‖ + 1 + k ∧ (Qc x₀).re ≤ (Qc x).re := by
    intro k
    obtain ⟨x, ⟨hx, hxf⟩, h⟩ := nonisol_max hdisk hG
      (isCompact_closedBall (0 : ℂ × ℂ) (‖x₀‖ + 1 + k)) isOpen_univ (subset_univ _)
      hQd.differentiableOn hx₀ (by rw [mem_closedBall_zero_iff]; linarith [k.cast_nonneg (α := ℝ)])
    exact ⟨x, hx, mem_sphere_zero_iff_norm.mp (frontier_closedBall_subset_sphere hxf), h⟩
  choose x hx hxn hxQ using hk
  set r : ℕ → ℝ := fun k => ‖x₀‖ + 1 + k with hr
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hrt : Tendsto r atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  obtain ⟨a, ha, ψ, hψ, hψt⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).tendsto_subseq
    (x := fun k => (r k)⁻¹ • x k) (fun k => by
      rw [mem_sphere_zero_iff_norm, norm_smul, hxn, norm_inv, Real.norm_of_nonneg (hr0 k).le]
      exact inv_mul_cancel₀ (hr0 k).ne')
  have haY : a ∈ LimDir (Nonisol G) := by
    refine ⟨fun h => ?_, x ∘ ψ, r ∘ ψ, fun _ => hx _, fun _ => hr0 _, hrt.comp hψ.tendsto_atTop, hψt⟩
    rw [h, mem_sphere_zero_iff_norm, norm_zero] at ha; exact zero_ne_one ha
  have h1 := limDir_re_nonpos hdisk hG S haY
  have h2 : 0 ≤ (Qc a).re := by
    have t1 : Tendsto (fun k => (Qc ((r (ψ k))⁻¹ • x (ψ k))).re) atTop (𝓝 (Qc a).re) :=
      ((Complex.continuous_re.comp hQd.continuous).tendsto a).comp hψt
    have t2 : Tendsto (fun k => ((r (ψ k))⁻¹) ^ 2 * (Qc x₀).re) atTop (𝓝 0) := by
      have := (((tendsto_inv_atTop_zero.comp hrt).comp hψ.tendsto_atTop).pow 2).mul_const (Qc x₀).re
      simpa using this
    refine le_of_tendsto_of_tendsto' t2 t1 fun k => ?_
    have e : ∀ (c : ℝ) (s : ℂ × ℂ), (Qc (c • s)).re = c ^ 2 * (Qc s).re := fun c s => by
      have := E0_smul c s; unfold E0 at this; linarith
    rw [e]
    exact mul_le_mul_of_nonneg_left (hxQ _) (sq_nonneg _)
  exact no_boundary hdisk hG S haY (le_antisymm h1 h2)

end InfoTheory.PaperProofs.PolygonalGaussianSupport
