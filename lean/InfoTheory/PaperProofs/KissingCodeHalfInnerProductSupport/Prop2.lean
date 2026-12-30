import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.LargeCliqueEq

/-!
# Proposition 2 (large-clique structure and rigidity)
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Proposition 2 (equality).** If `V` satisfies (V-hyp) and contains a positive clique of size
at least `10`, then `|V| = 4(n-1)` if and only if `V = {±a ± y : y ∈ Y}` for a unit vector `a` and
`n-1` pairwise orthogonal vectors `y` of squared norm `2` orthogonal to `a`. -/
theorem large_clique_eq [DecidableEq E] [FiniteDimensional ℝ E] {V : Finset E}
    (hV : IsLocalCode V) (hQ : ∃ Q, IsPosClique V Q ∧ 10 ≤ Q.card) :
    V.card = 4 * (Module.finrank ℝ E - 1) ↔
      ∃ a Y, IsAxisData a Y ∧ Y.card = Module.finrank ℝ E - 1 ∧ V = localExt a Y := by
  constructor
  swap
  · rintro ⟨a, Y, hY, hYc, rfl⟩; rw [card_localExt hY, hYc]
  intro hcard
  obtain ⟨hn, -⟩ := large_clique_bound hV hQ
  obtain ⟨Q, ⟨hQV, hQ1⟩, hQc⟩ := hQ
  obtain ⟨B, hBQ, hBc⟩ := Finset.exists_subset_card_eq hQc
  have hBV : B ⊆ V := hBQ.trans hQV
  have hB1 : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → ⟪v, w⟫ = 1 :=
    fun v hv w hw h => hQ1 v (hBQ hv) w (hBQ hw) h
  set n := Module.finrank ℝ E with hn_def
  have hcb := fun (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) =>
    class_bound (S := cls V B σ) hV (Finset.filter_subset _ _)
      (fun v hv w hw z hz hwz hvw hvz => no_two_neg hV hBV hB1 hBc hσ hv hw hz hwz hvw hvz)
      (by omega)
  have hunion : V = cls V B 1 ∪ cls V B (-1) := by
    apply Finset.Subset.antisymm
    · intro v hv; exact Finset.mem_union.2 (mem_cls_or hV hBV hB1 hBc v hv)
    · exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hdisj := cls_disjoint hV hBV hB1 hBc
  have hsum : V.card = (cls V B 1).card + (cls V B (-1)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact congrArg Finset.card hunion
  have h1le := (hcb 1 (Or.inl rfl)).1
  have h2le := (hcb (-1) (Or.inr rfl)).1
  have hc1 : (cls V B 1).card = 2 * (n - 1) := by omega
  have hc2 : (cls V B (-1)).card = 2 * (n - 1) := by omega
  obtain ⟨ap, hap, Kp, hKpS, hKpc, honep, hKp2, hSp, hKp1, hKpo⟩ := (hcb 1 (Or.inl rfl)).2 hc1
  obtain ⟨am, ham, Km, hKmS, hKmc, honem, hKm2, hSm, hKm1, hKmo⟩ := (hcb (-1) (Or.inr rfl)).2 hc2
  have hclsV : ∀ σ, cls V B σ ⊆ V := fun σ => Finset.filter_subset _ _
  have hne_cls : ∀ x ∈ cls V B 1, ∀ w ∈ cls V B (-1), x ≠ w := by
    intro x hx w hw h; rw [h] at hx; exact Finset.disjoint_left.1 hdisj hx hw
  -- positive neighbours in the opposite class
  have hP1 : ∀ x ∈ cls V B 1, ((cls V B (-1)).filter (fun w => ⟪x, w⟫ = 1)).card ≤ 1 := by
    intro x hx
    rw [Finset.card_le_one]
    intro w hw z hz
    by_contra hwz
    exact cross_le_one hV hBV hB1 hBc (σ := 1) (Or.inl rfl) hx (Finset.mem_filter.1 hw).1
      (Finset.mem_filter.1 hz).1 hwz (Finset.mem_filter.1 hw).2 (Finset.mem_filter.1 hz).2
  -- `a₋ = -a₊`
  have hKp_ne : 0 < Kp.card := by omega
  obtain ⟨kp, hkp⟩ := Finset.card_pos.1 hKp_ne
  have hv1 : kp ∈ cls V B 1 := hKpS hkp
  have hv2 : (2 : ℝ) • ap - kp ∈ cls V B 1 := hKp2 kp hkp
  set X := (cls V B (-1)).filter (fun w => ⟪kp, w⟫ = 1) ∪
    (cls V B (-1)).filter (fun w => ⟪(2 : ℝ) • ap - kp, w⟫ = 1) with hX
  have hXc : X.card ≤ 2 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (hP1 _ hv1) (hP1 _ hv2))
  set bad := X ∪ X.image (fun w => (2 : ℝ) • am - w) with hbad
  have hbadc : bad.card ≤ 4 := by
    have h1 : bad.card ≤ X.card + (X.image (fun w => (2 : ℝ) • am - w)).card := by
      rw [hbad]; exact Finset.card_union_le _ _
    have h2 : (X.image (fun w => (2 : ℝ) • am - w)).card ≤ X.card := Finset.card_image_le
    omega
  obtain ⟨km, hkm, hkmbad⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show bad.card < Km.card by omega)
  have hy1 : km ∈ cls V B (-1) := hKmS hkm
  have hy2 : (2 : ℝ) • am - km ∈ cls V B (-1) := hKm2 km hkm
  have hneg4 : ∀ x ∈ ({kp, (2 : ℝ) • ap - kp} : Finset E),
      ∀ w ∈ ({km, (2 : ℝ) • am - km} : Finset E), ⟪x, w⟫ ≤ -1 := by
    intro x hx w hw
    have hxc : x ∈ cls V B 1 := by
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hv1
      · rw [Finset.mem_singleton.1 hx]; exact hv2
    have hwc : w ∈ cls V B (-1) := by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hy1
      · rw [Finset.mem_singleton.1 hw]; exact hy2
    rcases hV.cases (hclsV _ hxc) (hclsV _ hwc) (hne_cls x hxc w hwc) with h | h
    · exact h
    · exfalso
      have hwX : w ∈ X := by
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hwc, h⟩)
        · rw [Finset.mem_singleton.1 hx] at h
          exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwc, h⟩)
      apply hkmbad
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Finset.mem_union_left _ hwX
      · rw [Finset.mem_singleton.1 hw] at hwX
        exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, hwX, by abel⟩)
  have hamap : am = -ap := by
    have h11 := hneg4 kp (by simp) km (by simp)
    have h12 := hneg4 kp (by simp) ((2 : ℝ) • am - km) (by simp)
    have h21 := hneg4 ((2 : ℝ) • ap - kp) (by simp) km (by simp)
    have h22 := hneg4 ((2 : ℝ) • ap - kp) (by simp) ((2 : ℝ) • am - km) (by simp)
    have hsum4 : ⟪kp + ((2 : ℝ) • ap - kp), km + ((2 : ℝ) • am - km)⟫ =
        ⟪kp, km⟫ + ⟪kp, (2 : ℝ) • am - km⟫ + ⟪(2 : ℝ) • ap - kp, km⟫ +
          ⟪(2 : ℝ) • ap - kp, (2 : ℝ) • am - km⟫ := by
      simp only [inner_add_left, inner_add_right]; ring
    have e1 : kp + ((2 : ℝ) • ap - kp) = (2 : ℝ) • ap := by abel
    have e2 : km + ((2 : ℝ) • am - km) = (2 : ℝ) • am := by abel
    rw [e1, e2, real_inner_smul_left, real_inner_smul_right] at hsum4
    have hle : ⟪ap, am⟫ ≤ -1 := by linarith
    have : ⟪ap + am, ap + am⟫ ≤ 0 := by
      simp only [inner_add_left, inner_add_right, real_inner_comm ap am]
      rw [hap, ham]; linarith
    have := eq_zero_of_ip_self_le this
    exact (neg_eq_of_add_eq_zero_right this).symm
  -- axis vectors
  set Y := Kp.image (fun k => k - ap) with hY
  have hinj : Function.Injective (fun k : E => k - ap) := sub_left_injective
  have hYc : Y.card = n - 1 := by rw [hY, Finset.card_image_of_injective _ hinj, hKpc]
  have hYdata : IsAxisData ap Y := by
    refine ⟨hap, ?_, ?_⟩
    · intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      exact hKp1 k hk
    · intro y hy y' hy' hne
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy'
      exact hKpo k hk k' hk' (fun h => hne (by rw [h]))
  have hplus : ∀ y ∈ Y, ∀ t : Bool, ap + sgn t • y ∈ cls V B 1 := by
    intro y hy t
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    cases t
    · have : ap + sgn false • (k - ap) = (2 : ℝ) • ap - k := by
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]; abel_nf; module
      rw [this]; exact hKp2 k hk
    · have : ap + sgn true • (k - ap) = k := by simp [sgn]
      rw [this]; exact hKpS hk
  have hplus_form : ∀ z ∈ cls V B 1, ∃ t : Bool, ∃ y ∈ Y, z = ap + sgn t • y := by
    intro z hz
    rw [hSp] at hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact ⟨true, z - ap, Finset.mem_image.2 ⟨z, hz, rfl⟩, by simp [sgn]⟩
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨false, k - ap, Finset.mem_image.2 ⟨k, hk, rfl⟩, by
        simp only [sgn, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]; module⟩
  -- the axes of the negative class
  set Ym := Km.image (fun k => k - am) with hYm
  have hinjm : Function.Injective (fun k : E => k - am) := sub_left_injective
  have hYmc : Ym.card = n - 1 := by rw [hYm, Finset.card_image_of_injective _ hinjm, hKmc]
  have hYm1 : ∀ y' ∈ Ym, ⟪y', y'⟫ = 2 ∧ ⟪y', ap⟫ = 0 := by
    intro y' hy'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy'
    refine ⟨(hKm1 k hk).1, ?_⟩
    have := (hKm1 k hk).2
    rw [hamap, inner_neg_right] at this
    rw [hamap]; linarith
  have hYmo : ∀ y ∈ Ym, ∀ y' ∈ Ym, y ≠ y' → ⟪y, y'⟫ = 0 := by
    intro y hy y' hy' hne
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 hy'
    exact hKmo k hk k' hk' (fun h => hne (by rw [h]))
  have hminus : ∀ y' ∈ Ym, -ap + y' ∈ cls V B (-1) ∧ -ap - y' ∈ cls V B (-1) := by
    intro y' hy'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hy'
    constructor
    · have : -ap + (k - am) = k := by rw [hamap]; abel
      rw [this]; exact hKmS hk
    · have : -ap - (k - am) = (2 : ℝ) • am - k := by rw [hamap]; module
      rw [this]; exact hKm2 k hk
  -- antipodality: `-(cls₊) ⊆ cls₋`
  have hanti : ∀ z ∈ cls V B 1, -z ∈ cls V B (-1) := by
    intro z hz
    obtain ⟨t, y, hy, rfl⟩ := hplus_form z hz
    obtain ⟨hy2, hya⟩ := hYdata.2.1 y hy
    have hs2 := sgn_sq t
    by_contra hnot
    have horth : ∀ y' ∈ Ym, ⟪y, y'⟫ = 0 := by
      intro y' hy'
      obtain ⟨hm1, hm2⟩ := hminus y' hy'
      obtain ⟨hy'2, hy'a⟩ := hYm1 y' hy'
      have i1 : ⟪ap + sgn t • y, -ap + y'⟫ = -1 + sgn t * ⟪y, y'⟫ := by
        simp only [inner_add_left, inner_add_right, inner_neg_right, real_inner_smul_left, hap,
          hya, real_inner_comm y' ap, hy'a]
        ring
      have i2 : ⟪ap + sgn t • y, -ap - y'⟫ = -1 - sgn t * ⟪y, y'⟫ := by
        simp only [inner_add_left, inner_sub_right, inner_neg_right, real_inner_smul_left, hap,
          hya, real_inner_comm y' ap, hy'a]
        ring
      have c1 := hV.cases (hclsV _ hz) (hclsV _ hm1) (hne_cls _ hz _ hm1)
      have c2 := hV.cases (hclsV _ hz) (hclsV _ hm2) (hne_cls _ hz _ hm2)
      rw [i1] at c1; rw [i2] at c2
      set r := sgn t * ⟪y, y'⟫ with hr
      have hyy : ⟪y, y'⟫ = sgn t * r := by rw [hr, ← mul_assoc, hs2, one_mul]
      rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
      · rw [hyy]; have : r = 0 := by linarith
        rw [this, mul_zero]
      · exfalso
        have hr2 : r = -2 := by linarith
        apply hnot
        have : y' = -(sgn t • y) := by
          have h0 : ⟪y' + sgn t • y, y' + sgn t • y⟫ ≤ 0 := by
            simp only [inner_add_left, inner_add_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_comm y y']
            rw [hy2, hy'2, hyy, hr2]; nlinarith
          exact eq_neg_of_add_eq_zero_left (eq_zero_of_ip_self_le h0)
        have e : -(ap + sgn t • y) = -ap + y' := by rw [this]; abel
        rw [e]; exact hm1
      · exfalso
        have hr2 : r = 2 := by linarith
        apply hnot
        have : y' = sgn t • y := by
          have h0 : ⟪y' - sgn t • y, y' - sgn t • y⟫ ≤ 0 := by
            simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
              real_inner_smul_right, real_inner_comm y y']
            rw [hy2, hy'2, hyy, hr2]; nlinarith
          exact sub_eq_zero.1 (eq_zero_of_ip_self_le h0)
        have e : -(ap + sgn t • y) = -ap - y' := by rw [this]; abel
        rw [e]; exact hm2
      · exfalso; linarith
    -- `{y} ∪ {ap} ∪ Ym` is an orthogonal family of `n + 1` nonzero vectors
    have hyn : y ∉ insert ap Ym := by
      intro h
      rcases Finset.mem_insert.1 h with h | h
      · rw [h, hap] at hya; norm_num at hya
      · have := horth y h; rw [hy2] at this; norm_num at this
    have hapn : ap ∉ Ym := by
      intro h; have := (hYm1 ap h).2; rw [hap] at this; norm_num at this
    have hcardF := card_le_finrank_orth (insert y (insert ap Ym)) (by
        intro v hv
        rcases Finset.mem_insert.1 hv with rfl | hv
        · intro h; rw [h, inner_zero_left] at hy2; norm_num at hy2
        rcases Finset.mem_insert.1 hv with rfl | hv
        · intro h; rw [h, inner_zero_left] at hap; norm_num at hap
        · intro h; have := (hYm1 v hv).1; rw [h, inner_zero_left] at this; norm_num at this)
      (by
        intro v hv v' hv' hne
        rcases Finset.mem_insert.1 hv with h1 | hv <;>
          rcases Finset.mem_insert.1 hv' with h1' | hv'
        · exact absurd (h1.trans h1'.symm) hne
        · rw [h1]
          rcases Finset.mem_insert.1 hv' with h2 | hv'
          · rw [h2]; exact hya
          · exact horth v' hv'
        · rw [h1']
          rcases Finset.mem_insert.1 hv with h2 | hv
          · rw [h2, real_inner_comm]; exact hya
          · rw [real_inner_comm]; exact horth v hv
        · rcases Finset.mem_insert.1 hv with h2 | hv <;>
            rcases Finset.mem_insert.1 hv' with h2' | hv'
          · exact absurd (h2.trans h2'.symm) hne
          · rw [h2, real_inner_comm]; exact (hYm1 v' hv').2
          · rw [h2']; exact (hYm1 v hv).2
          · exact hYmo v hv v' hv' hne)
    rw [Finset.card_insert_of_notMem hyn, Finset.card_insert_of_notMem hapn, hYmc] at hcardF
    omega
  -- `cls₋ = -cls₊`
  have hneg_eq : cls V B (-1) = (cls V B 1).image (fun z => -z) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact hanti z hz
    · rw [Finset.card_image_of_injective _ neg_injective, hc1, hc2]
  refine ⟨ap, Y, hYdata, hYc, ?_⟩
  ext v
  rw [mem_localExt]
  constructor
  · intro hv
    rw [hunion] at hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨t, y, hy, rfl⟩ := hplus_form v hv
      exact ⟨true, t, y, hy, by simp [sgn]⟩
    · rw [hneg_eq] at hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨t, y, hy, rfl⟩ := hplus_form z hz
      refine ⟨false, !t, y, hy, ?_⟩
      cases t <;> simp [sgn] <;> abel
  · rintro ⟨s, t, y, hy, rfl⟩
    rw [hunion]
    cases s
    · apply Finset.mem_union_right
      rw [hneg_eq]
      refine Finset.mem_image.2 ⟨ap + sgn (!t) • y, hplus y hy (!t), ?_⟩
      cases t <;> simp [sgn] <;> abel
    · apply Finset.mem_union_left
      have := hplus y hy t
      simpa [sgn] using this

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
