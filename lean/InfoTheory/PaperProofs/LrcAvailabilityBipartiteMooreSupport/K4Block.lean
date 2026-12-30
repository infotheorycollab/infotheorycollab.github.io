import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Components

/-! Lemma 2: components with `r = 2` and `v = 2m` are `K₄` blocks. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {F ι : Type*} [Field F] [Fintype ι]

/-! ### Evaluating combinations of basis rows -/

section Rows

variable {T : Finset (ι → F)} {a : (ι → F) → F} {w : ι → F} (hw : w = ∑ x ∈ T, a x • x)

theorem col_two_rows {y : ι} (hy : colWeight T y = 2) {x₁ x₂ x₃ : ι → F} (h₁ : x₁ ∈ T)
    (h₂ : x₂ ∈ T) (h₃ : x₃ ∈ T) (hne : x₁ ≠ x₂) (n₁ : x₁ y ≠ 0) (n₂ : x₂ y ≠ 0) (n₃ : x₃ y ≠ 0) :
    x₃ = x₁ ∨ x₃ = x₂ := by
  by_contra h
  push Not at h
  have : ({x₁, x₂, x₃} : Finset (ι → F)) ⊆ T.filter (fun h => h y ≠ 0) := by
    intro x hx
    rcases (by simpa using hx : x = x₁ ∨ x = x₂ ∨ x = x₃) with rfl | rfl | rfl <;> simp [*]
  have := Finset.card_le_card this
  rw [Finset.card_insert_of_notMem (by simp [hne, h.1.symm]), Finset.card_pair h.2.symm] at this
  unfold colWeight at hy; omega

theorem other_row {y : ι} (hy : colWeight T y = 2) (x : ι → F) :
    ∃ x' ∈ T, x' ≠ x ∧ x' y ≠ 0 := by
  have : 1 < (T.filter (fun h => h y ≠ 0)).card := by unfold colWeight at hy; omega
  obtain ⟨x', hx', hne⟩ := Finset.exists_mem_ne this x
  rw [Finset.mem_filter] at hx'
  exact ⟨x', hx'.1, hne, hx'.2⟩

include hw

theorem eval_one {y : ι} (hy : colWeight T y = 1) {x : ι → F} (hx : x ∈ T) (h0 : x y ≠ 0) :
    w y = a x * x y := by
  rw [hw, Finset.sum_apply, Finset.sum_eq_single x]
  · rfl
  · intro x' hx' hne
    have : x' y = 0 := by
      by_contra h; exact hne (eq_of_colWeight_one hy hx' hx h h0)
    simp [this]
  · exact fun h => absurd hx h

theorem eval_two {y : ι} (hy : colWeight T y = 2) {x₁ x₂ : ι → F} (h₁ : x₁ ∈ T)
    (h₂ : x₂ ∈ T) (hne : x₁ ≠ x₂) (n₁ : x₁ y ≠ 0) (n₂ : x₂ y ≠ 0) :
    w y = a x₁ * x₁ y + a x₂ * x₂ y := by
  rw [hw, Finset.sum_apply, ← Finset.sum_subset (s₁ := {x₁, x₂})
    (Finset.insert_subset h₁ (by simpa using h₂))]
  · rw [Finset.sum_pair hne]; rfl
  · intro x hx hn
    have : x y = 0 := by
      by_contra h
      exact hn (by simpa using col_two_rows hy h₁ h₂ hx hne n₁ n₂ h)
    simp [this]

end Rows

/-- Shape of a basis in the equality case. -/
structure EqBasis (T : Finset (ι → F)) : Prop where
  row : ∀ h ∈ T, (supp h).card = 3 ∧ (singles T h).card = 1
  col : ∀ h ∈ T, ∀ i, h i ≠ 0 → colWeight T i = 1 ∨ colWeight T i = 2

/-- Three rows forming a triangle. -/
structure Tri (T : Finset (ι → F)) (h g z : ι → F) (sh sg sz i p q : ι) : Prop where
  hT : h ∈ T
  gT : g ∈ T
  zT : z ∈ T
  hg : h ≠ g
  hz : h ≠ z
  gz : g ≠ z
  sh' : supp h = {sh, i, p}
  sg' : supp g = {sg, i, q}
  sz' : supp z = {sz, p, q}
  csh : colWeight T sh = 1
  csg : colWeight T sg = 1
  csz : colWeight T sz = 1
  ci : colWeight T i = 2
  cp : colWeight T p = 2
  cq : colWeight T q = 2
  nip : i ≠ p
  niq : i ≠ q
  npq : p ≠ q
  nhg : sh ≠ sg
  nhz : sh ≠ sz
  ngz : sg ≠ sz

theorem col_ne {T : Finset (ι → F)} {x y : ι} (hx : colWeight T x = 1) (hy : colWeight T y = 2) :
    x ≠ y := fun e => by rw [e, hy] at hx; omega

theorem four_supp {w : ι → F} (hw : (supp w).card ≤ 3) {a b c d : ι} (ha : w a ≠ 0) (hb : w b ≠ 0)
    (hc : w c ≠ 0) (hd : w d ≠ 0) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : False := by
  have : ({a, b, c, d} : Finset ι) ⊆ supp w := by
    intro x hx
    rcases (by simpa using hx : x = a ∨ x = b ∨ x = c ∨ x = d) with rfl | rfl | rfl | rfl <;> simpa
  have := Finset.card_le_card this
  rw [Finset.card_insert_of_notMem (by simp [ab, ac, ad]),
    Finset.card_insert_of_notMem (by simp [bc, bd]), Finset.card_pair cd] at this
  omega

theorem row_shape {T : Finset (ι → F)} (hT : EqBasis T) {h : ι → F} (hh : h ∈ T) {i : ι}
    (hi : h i ≠ 0) (ci : colWeight T i = 2) :
    ∃ s p, supp h = {s, i, p} ∧ i ≠ p ∧ colWeight T s = 1 ∧ colWeight T p = 2 := by
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hT.row h hh).2
  have hs' : h s ≠ 0 ∧ colWeight T s = 1 := by
    have : s ∈ singles T h := by rw [hs]; simp
    simpa [singles] using this
  have hsi := col_ne hs'.2 ci
  have h1 : (((supp h).erase s).erase i).card = 1 := by
    rw [Finset.card_erase_of_mem (by simp [hsi.symm, hi]), Finset.card_erase_of_mem (by simp [hs'.1]),
      (hT.row h hh).1]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
  have hp' : p ≠ i ∧ p ≠ s ∧ h p ≠ 0 := by
    have : p ∈ ((supp h).erase s).erase i := by rw [hp]; simp
    simpa using this
  refine ⟨s, p, ?_, hp'.1.symm, hs'.2, ?_⟩
  · rw [← hp, Finset.insert_erase (by simp [hsi.symm, hi]), Finset.insert_erase (by simp [hs'.1])]
  · refine (hT.col h hh p hp'.2.2).resolve_left fun c1 => hp'.2.1 ?_
    have : p ∈ singles T h := by simp [singles, hp'.2.2, c1]
    rw [hs] at this; simpa using this

theorem ne_zero_of_supp {w : ι → F} {S : Finset ι} (h : supp w = S) {i : ι} (hi : i ∈ S) :
    w i ≠ 0 := by rw [← h] at hi; simpa using hi

theorem mem_of_ne_zero {w : ι → F} {S : Finset ι} (h : supp w = S) {i : ι} (hi : w i ≠ 0) :
    i ∈ S := by rw [← h]; simpa using hi

/-- A weight-3 check through the singleton of `h` is a multiple of `h`, or it combines a triangle
and is supported on its three singletons. -/
theorem triangle_or {T : Finset (ι → F)} (hT : EqBasis T) {h g : ι → F} (hh : h ∈ T) (hg : g ∈ T)
    (hne : h ≠ g) {sh sg i p q : ι} (eh : supp h = {sh, i, p}) (eg : supp g = {sg, i, q})
    (hip : i ≠ p) (hiq : i ≠ q) (csh : colWeight T sh = 1) (csg : colWeight T sg = 1)
    (ci : colWeight T i = 2) (cp : colWeight T p = 2) (cq : colWeight T q = 2)
    (hgp : g p = 0) (hhq : h q = 0) {a : (ι → F) → F} {w : ι → F} (hw : w = ∑ x ∈ T, a x • x)
    (hw3 : (supp w).card = 3) (hwsh : w sh ≠ 0) :
    (∀ x ∈ T, x ≠ h → a x = 0) ∨ ∃ z sz, Tri T h g z sh sg sz i p q ∧ supp w = {sh, sg, sz} ∧
      a h ≠ 0 ∧ a g ≠ 0 ∧ a z ≠ 0 := by
  have hsh0 : h sh ≠ 0 := ne_zero_of_supp eh (by simp)
  have hi0 : h i ≠ 0 := ne_zero_of_supp eh (by simp)
  have hp0 : h p ≠ 0 := ne_zero_of_supp eh (by simp)
  have gi0 : g i ≠ 0 := ne_zero_of_supp eg (by simp)
  have gq0 : g q ≠ 0 := ne_zero_of_supp eg (by simp)
  have gs0 : g sg ≠ 0 := ne_zero_of_supp eg (by simp)
  have hpq : p ≠ q := fun e => gq0 (e ▸ hgp)
  have ah : a h ≠ 0 := fun h0 => hwsh (by rw [eval_one hw csh hh hsh0, h0, zero_mul])
  -- singletons of rows
  have hsing : ∀ x ∈ T, ∃ s, x s ≠ 0 ∧ colWeight T s = 1 := fun x hx => by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hT.row x hx).2
    have : s ∈ singles T x := by rw [hs]; simp
    exact ⟨s, by simpa [singles] using this⟩
  have hsw : ∀ x ∈ T, ∀ s, x s ≠ 0 → colWeight T s = 1 → a x ≠ 0 → w s ≠ 0 :=
    fun x hx s h1 h2 h3 => by rw [eval_one hw h2 hx h1]; exact mul_ne_zero h3 h1
  have hsne : ∀ x ∈ T, ∀ y ∈ T, ∀ s s', x s ≠ 0 → colWeight T s = 1 → y s' ≠ 0 → x ≠ y → s ≠ s' :=
    fun x hx y hy s s' h1 h2 h3 h4 e => h4 (eq_of_colWeight_one h2 hx hy h1 (e ▸ h3))
  have K2 : ∀ x ∈ T, x ≠ h → a x ≠ 0 → ∀ y y', colWeight T y = 2 → colWeight T y' = 2 → y ≠ y' →
      w y ≠ 0 → w y' ≠ 0 → False := by
    intro x hx hxh hax y y' c1 c2 hyy n1 n2
    obtain ⟨s, s0, s1⟩ := hsing x hx
    exact four_supp hw3.le hwsh (hsw x hx s s0 s1 hax) n1 n2
      (hsne h hh x hx _ _ hsh0 csh s0 hxh.symm) (col_ne csh c1) (col_ne csh c2) (col_ne s1 c1)
      (col_ne s1 c2) hyy
  have K3 : ∀ x ∈ T, ∀ x' ∈ T, x ≠ h → x' ≠ h → x ≠ x' → a x ≠ 0 → a x' ≠ 0 →
      ∀ y, colWeight T y = 2 → w y = 0 := by
    intro x hx x' hx' h1 h2 h3 ax ax' y c1
    by_contra n1
    obtain ⟨s, s0, s1⟩ := hsing x hx
    obtain ⟨s', s0', s1'⟩ := hsing x' hx'
    exact four_supp hw3.le hwsh (hsw x hx s s0 s1 ax) (hsw x' hx' s' s0' s1' ax') n1
      (hsne h hh x hx _ _ hsh0 csh s0 h1.symm) (hsne h hh x' hx' _ _ hsh0 csh s0' h2.symm)
      (col_ne csh c1) (hsne x hx x' hx' _ _ s0 s1 s0' h3) (col_ne s1 c1) (col_ne s1' c1)
  by_cases hall : ∀ x ∈ T, x ≠ h → a x = 0
  · exact Or.inl hall
  right
  push Not at hall
  obtain ⟨x₀, hx₀, hx₀h, ax₀⟩ := hall
  obtain ⟨z, hz, hzh, hzp⟩ := other_row cp h
  have hzg : z ≠ g := fun e => hzp (e ▸ hgp)
  have wi : w i = a h * h i + a g * g i := eval_two hw ci hh hg hne hi0 gi0
  have wp : w p = a h * h p + a z * z p := eval_two hw cp hh hz hzh.symm hp0 hzp
  obtain ⟨sz, y, ez, hpy, csz, cy⟩ := row_shape hT hz hzp cp
  have hzy : z y ≠ 0 := ne_zero_of_supp ez (by simp)
  have hzs : z sz ≠ 0 := ne_zero_of_supp ez (by simp)
  have hyi : y ≠ i := fun e => by
    rcases col_two_rows ci hh hg hz hne hi0 gi0 (e ▸ hzy) with e | e
    · exact hzh e
    · exact hzg e
  obtain ⟨y', hy', hy'z, hy'y⟩ := other_row cy z
  have wy : w y = a z * z y + a y' * y' y := eval_two hw cy hz hy' hy'z.symm hzy hy'y
  have hy'h : y' ≠ h := fun e => by
    have := mem_of_ne_zero eh (e ▸ hy'y)
    rcases (by simpa using this : y = sh ∨ y = i ∨ y = p) with e | e | e
    · exact col_ne csh cy e.symm
    · exact hyi e
    · exact hpy e.symm
  by_cases ag : a g = 0
  · exfalso
    have n1 : w i ≠ 0 := by rw [wi, ag, zero_mul, add_zero]; exact mul_ne_zero ah hi0
    by_cases az : a z = 0
    · have n2 : w p ≠ 0 := by rw [wp, az, zero_mul, add_zero]; exact mul_ne_zero ah hp0
      exact K2 x₀ hx₀ hx₀h ax₀ i p ci cp hip n1 n2
    · by_cases ay : a y' = 0
      · have n2 : w y ≠ 0 := by rw [wy, ay, zero_mul, add_zero]; exact mul_ne_zero az hzy
        exact K2 z hz hzh az i y ci cy hyi.symm n1 n2
      · exact n1 (K3 z hz y' hy' hzh hy'h hy'z.symm az ay i ci)
  by_cases az : a z = 0
  · exfalso
    have n1 : w p ≠ 0 := by rw [wp, az, zero_mul, add_zero]; exact mul_ne_zero ah hp0
    obtain ⟨q', hq', hq'g, hq'q⟩ := other_row cq g
    have wq : w q = a g * g q + a q' * q' q := eval_two hw cq hg hq' hq'g.symm gq0 hq'q
    by_cases aq : a q' = 0
    · have n2 : w q ≠ 0 := by rw [wq, aq, zero_mul, add_zero]; exact mul_ne_zero ag gq0
      exact K2 g hg hne.symm ag p q cp cq hpq n1 n2
    · exact n1 (K3 g hg q' hq' hne.symm (fun e => hq'q (e ▸ hhq)) hq'g.symm ag aq p cp)
  have hz2 := K3 g hg z hz hne.symm hzh hzg.symm ag az
  have ay : a y' ≠ 0 := fun h0 => by
    have := hz2 y cy
    rw [wy, h0, zero_mul, add_zero] at this
    exact mul_ne_zero az hzy this
  -- the other row of `y` must be `g`
  have hy'g : y' = g := by
    by_contra hyg
    obtain ⟨s, s0, s1⟩ := hsing y' hy'
    exact four_supp hw3.le hwsh (hsw g hg sg gs0 csg ag) (hsw z hz sz hzs csz az)
      (hsw y' hy' s s0 s1 ay) (hsne h hh g hg _ _ hsh0 csh gs0 hne)
      (hsne h hh z hz _ _ hsh0 csh hzs hzh.symm) (hsne h hh y' hy' _ _ hsh0 csh s0 hy'h.symm)
      (hsne g hg z hz _ _ gs0 csg hzs hzg.symm) (hsne g hg y' hy' _ _ gs0 csg s0 (Ne.symm hyg))
      (hsne z hz y' hy' _ _ hzs csz s0 hy'z.symm)
  have hyq : y = q := by
    have := mem_of_ne_zero eg (hy'g ▸ hy'y)
    rcases (by simpa using this : y = sg ∨ y = i ∨ y = q) with e | e | e
    · exact absurd e.symm (col_ne csg cy)
    · exact absurd e hyi
    · exact e
  subst hyq
  have t1 := hsne h hh g hg _ _ hsh0 csh gs0 hne
  have t2 := hsne h hh z hz _ _ hsh0 csh hzs hzh.symm
  have t3 := hsne g hg z hz _ _ gs0 csg hzs hzg.symm
  refine ⟨z, sz, ⟨hh, hg, hz, hne, hzh.symm, hzg.symm, eh, eg, ez, csh, csg, csz, ci, cp, cq, hip,
    hiq, hpq, t1, t2, t3⟩, ?_, ah, ag, az⟩
  symm
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    rcases (by simpa using hx : x = sh ∨ x = sg ∨ x = sz) with rfl | rfl | rfl
    · simpa using hwsh
    · simpa using hsw g hg _ gs0 csg ag
    · simpa using hsw z hz _ hzs csz az
  · rw [hw3, Finset.card_insert_of_notMem (by simp [t1, t2]), Finset.card_pair t3]

/-- A check of weight at most 3 that meets a triangle is a combination of its three rows. -/
theorem Tri.closed {T : Finset (ι → F)} (hT : EqBasis T) {h g z : ι → F} {sh sg sz i p q : ι}
    (t : Tri T h g z sh sg sz i p q) {a : (ι → F) → F} {w : ι → F} (hw : w = ∑ x ∈ T, a x • x)
    (hw3 : (supp w).card ≤ 3) {y : ι} (hy : y ∈ ({i, p, sh, q, sg, sz} : Finset ι)) (hwy : w y ≠ 0) :
    w = a h • h + a g • g + a z • z := by
  have hs0 : h sh ≠ 0 := ne_zero_of_supp t.sh' (by simp)
  have hi0 : h i ≠ 0 := ne_zero_of_supp t.sh' (by simp)
  have hp0 : h p ≠ 0 := ne_zero_of_supp t.sh' (by simp)
  have gs0 : g sg ≠ 0 := ne_zero_of_supp t.sg' (by simp)
  have gi0 : g i ≠ 0 := ne_zero_of_supp t.sg' (by simp)
  have gq0 : g q ≠ 0 := ne_zero_of_supp t.sg' (by simp)
  have zs0 : z sz ≠ 0 := ne_zero_of_supp t.sz' (by simp)
  have zp0 : z p ≠ 0 := ne_zero_of_supp t.sz' (by simp)
  have zq0 : z q ≠ 0 := ne_zero_of_supp t.sz' (by simp)
  have wsh := eval_one hw t.csh t.hT hs0
  have wsg := eval_one hw t.csg t.gT gs0
  have wsz := eval_one hw t.csz t.zT zs0
  have wi := eval_two hw t.ci t.hT t.gT t.hg hi0 gi0
  have wp := eval_two hw t.cp t.hT t.zT t.hz hp0 zp0
  have wq := eval_two hw t.cq t.gT t.zT t.gz gq0 zq0
  have hother : ∀ x ∈ T, x ≠ h → x ≠ g → x ≠ z → a x = 0 := by
    intro x hx xh xg xz
    by_contra ax
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hT.row x hx).2
    have hs' : x s ≠ 0 ∧ colWeight T s = 1 := by
      have : s ∈ singles T x := by rw [hs]; simp
      simpa [singles] using this
    have ws : w s ≠ 0 := by rw [eval_one hw hs'.2 hx hs'.1]; exact mul_ne_zero ax hs'.1
    have d1 : s ≠ sh := fun e => xh (eq_of_colWeight_one hs'.2 hx t.hT hs'.1 (e ▸ hs0))
    have d2 : s ≠ sg := fun e => xg (eq_of_colWeight_one hs'.2 hx t.gT hs'.1 (e ▸ gs0))
    have d3 : s ≠ sz := fun e => xz (eq_of_colWeight_one hs'.2 hx t.zT hs'.1 (e ▸ zs0))
    have e1 := col_ne hs'.2 t.ci
    have e2 := col_ne hs'.2 t.cp
    have e3 := col_ne hs'.2 t.cq
    by_cases ah : a h = 0 <;> by_cases ag : a g = 0 <;> by_cases az : a z = 0
    · apply hwy
      rcases (by simpa using hy : y = i ∨ y = p ∨ y = sh ∨ y = q ∨ y = sg ∨ y = sz) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [wi, ah, ag]; simp
      · rw [wp, ah, az]; simp
      · rw [wsh, ah]; simp
      · rw [wq, ag, az]; simp
      · rw [wsg, ag]; simp
      · rw [wsz, az]; simp
    · exact four_supp hw3 ws (a := s) (b := sz) (c := p) (d := q)
        (by rw [wsz]; exact mul_ne_zero az zs0) (by rw [wp, ah]; simp [az, zp0])
        (by rw [wq, ag]; simp [az, zq0]) d3 e2 e3 (col_ne t.csz t.cp) (col_ne t.csz t.cq) t.npq
    · exact four_supp hw3 ws (a := s) (b := sg) (c := i) (d := q)
        (by rw [wsg]; exact mul_ne_zero ag gs0) (by rw [wi, ah]; simp [ag, gi0])
        (by rw [wq, az]; simp [ag, gq0]) d2 e1 e3 (col_ne t.csg t.ci) (col_ne t.csg t.cq) t.niq
    · exact four_supp hw3 ws (a := s) (b := sg) (c := sz) (d := i)
        (by rw [wsg]; exact mul_ne_zero ag gs0) (by rw [wsz]; exact mul_ne_zero az zs0)
        (by rw [wi, ah]; simp [ag, gi0]) d2 d3 e1 t.ngz (col_ne t.csg t.ci) (col_ne t.csz t.ci)
    · exact four_supp hw3 ws (a := s) (b := sh) (c := i) (d := p)
        (by rw [wsh]; exact mul_ne_zero ah hs0) (by rw [wi, ag]; simp [ah, hi0])
        (by rw [wp, az]; simp [ah, hp0]) d1 e1 e2 (col_ne t.csh t.ci) (col_ne t.csh t.cp) t.nip
    · exact four_supp hw3 ws (a := s) (b := sh) (c := sz) (d := i)
        (by rw [wsh]; exact mul_ne_zero ah hs0) (by rw [wsz]; exact mul_ne_zero az zs0)
        (by rw [wi, ag]; simp [ah, hi0]) d1 d3 e1 t.nhz (col_ne t.csh t.ci) (col_ne t.csz t.ci)
    · exact four_supp hw3 ws (a := s) (b := sh) (c := sg) (d := p)
        (by rw [wsh]; exact mul_ne_zero ah hs0) (by rw [wsg]; exact mul_ne_zero ag gs0)
        (by rw [wp, az]; simp [ah, hp0]) d1 d2 e2 t.nhg (col_ne t.csh t.cp) (col_ne t.csg t.cp)
    · exact four_supp hw3 ws (a := s) (b := sh) (c := sg) (d := sz)
        (by rw [wsh]; exact mul_ne_zero ah hs0) (by rw [wsg]; exact mul_ne_zero ag gs0)
        (by rw [wsz]; exact mul_ne_zero az zs0) d1 d2 d3 t.nhg t.nhz t.ngz
  rw [hw, ← Finset.sum_subset (s₁ := {h, g, z})
    (Finset.insert_subset t.hT (Finset.insert_subset t.gT (by simpa using t.zT)))]
  · rw [Finset.sum_insert (by simp [t.hg, t.hz]), Finset.sum_pair t.gz, add_assoc]
  · intro x hx hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [hother x hx hn.1 hn.2.1 hn.2.2, zero_smul]

/-- First endpoint of the edges `01, 02, 03, 12, 13, 23` of `K₄`. -/
def k4l : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]
/-- Second endpoint of the edges of `K₄`. -/
def k4r : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- The checks spanned inside `V` are, up to scaling the coordinates, the row space of the
vertex-edge incidence matrix of `K₄`: the vectors `(y_a - y_b)` over the edges `ab`. -/
def IsK4Block (D : Submodule F (ι → F)) (V : Finset ι) : Prop :=
  ∃ (e : Fin 6 → ι) (μ : Fin 6 → F), Function.Injective e ∧ univ.image e = V ∧ (∀ c, μ c ≠ 0) ∧
    ∀ w, w ∈ D ↔ supp w ⊆ V ∧ ∃ y : Fin 4 → F, ∀ c, μ c * w (e c) = y (k4l c) - y (k4r c)

/-- Lemma 2. A component with `r = 2`, `t ≥ 2` and `v = 2m` has `v = 6`, `m = 3`, `t = 2`, and its
local checks span the scaled vertex-edge incidence space of `K₄`. -/
theorem k4_classification {C : Submodule F (ι → F)} {t : ℕ} (ht : 2 ≤ t)
    (hC : HasAvailability C 2 t) (K : Comp C 2)
    (hv : (compSet K).card = 2 * localRank C 2 (compSet K)) :
    (compSet K).card = 6 ∧ localRank C 2 (compSet K) = 3 ∧ t = 2 ∧
      IsK4Block (Submodule.span F (checksIn C 2 (compSet K))) (compSet K) := by
  have hT2 := hC.twoChecks ht
  set V := compSet K with hV
  have hcl : Closed C 2 V := compSet_closed K
  -- every basis has the equality shape
  have hshape : ∀ T : Finset (ι → F), ↑T ⊆ checksIn C 2 V → LinearIndepOn F id (T : Set (ι → F)) →
      T.card = localRank C 2 V → EqBasis T := by
    intro T h0 hi hc
    have := (closed_count hT2 hcl h0 (span_eq_of_card h0 hi hc)).2 (by rw [hc, hv]; ring)
    exact ⟨this.1, fun h hh i hhi => this.2 i ((h0 hh).2 (by simpa using hhi))⟩
  have hw3 : ∀ w ∈ checksIn C 2 V, (supp w).card = 3 := by
    intro w hw
    obtain ⟨T, h1, h2, h3, -, h5⟩ := exists_basis_extend C 2 V (T₀ := {w}) (by simpa using hw)
      (by simpa using (LinearIndepOn.singleton (R := F) (v := id) (i := w) hw.1.2.1))
    exact ((hshape T h2 h3 h5).row w (h1 (by simp))).1
  obtain ⟨i, hiV⟩ : V.Nonempty := compSet_nonempty K
  obtain ⟨h, hh, g, hg, hi0, gi0, hmeet⟩ := hT2 i
  have hhV : h ∈ checksIn C 2 V := ⟨hh, hcl h hh i hiV hi0⟩
  have hgV : g ∈ checksIn C 2 V := ⟨hg, hcl g hg i hiV gi0⟩
  -- two proportional vectors have equal supports, so `h, g` are independent
  have hmeet3 : ∀ w w' : ι → F, (supp w).card = 3 → supp w = supp w' → ∀ j,
      ¬ ∀ l, w l ≠ 0 → w' l ≠ 0 → l = j := by
    intro w w' h1 h2 j h3
    have : supp w ⊆ {j} := fun l hl => by
      have := h3 l ((mem_supp _ _).mp hl) ((mem_supp _ _).mp (h2 ▸ hl)); simp [this]
    have := Finset.card_le_card this
    simp at this; omega
  have hgspan : g ∉ Submodule.span F (({h} : Finset (ι → F)) : Set (ι → F)) := by
    rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    rintro ⟨c, rfl⟩
    have hc : c ≠ 0 := by rintro rfl; simp at gi0
    exact hmeet3 h (c • h) (hw3 h hhV) (supp_smul c hc h).symm i hmeet
  obtain ⟨hgh, hli⟩ := insert_indep (T := {h})
    (by simpa using (LinearIndepOn.singleton (R := F) (v := id) (i := h) hh.2.1)) hgspan
  have hne : h ≠ g := fun e => hgh (by simp [e])
  obtain ⟨T, t1, t2, t3, t4, t5⟩ := exists_basis_extend C 2 V (T₀ := {g, h}) (by
    intro w hw
    rcases (by simpa using hw : w = g ∨ w = h) with rfl | rfl
    · exact hgV
    · exact hhV) hli
  have hT := hshape T t2 t3 t5
  have hhT : h ∈ T := t1 (by simp)
  have hgT : g ∈ T := t1 (by simp)
  have ci : colWeight T i = 2 := (hT.col h hhT i hi0).resolve_left fun c1 =>
    hne (eq_of_colWeight_one c1 hhT hgT hi0 gi0)
  obtain ⟨sh, p, eh, hip, csh, cp⟩ := row_shape hT hhT hi0 ci
  obtain ⟨sg, q, eg, hiq, csg, cq⟩ := row_shape hT hgT gi0 ci
  have hp0 : h p ≠ 0 := ne_zero_of_supp eh (by simp)
  have gq0 : g q ≠ 0 := ne_zero_of_supp eg (by simp)
  have hs0 : h sh ≠ 0 := ne_zero_of_supp eh (by simp)
  have hgp : g p = 0 := by by_contra h1; exact hip (hmeet p hp0 h1).symm
  have hhq : h q = 0 := by by_contra h1; exact hiq (hmeet q h1 gq0).symm
  have hcoef : ∀ w ∈ checksIn C 2 V, ∃ a : (ι → F) → F, w = ∑ x ∈ T, a x • x := fun w hw => by
    have : w ∈ Submodule.span F (T : Set (ι → F)) := by rw [t4]; exact Submodule.subset_span hw
    obtain ⟨a, -, ha⟩ := Submodule.mem_span_finset.mp this
    exact ⟨a, ha.symm⟩
  have hshV : sh ∈ V := hhV.2 ((mem_supp _ _).mpr hs0)
  -- checks through `sh` are multiples of `h` or triangle checks
  have hdich : ∀ w ∈ localChecks C 2, w sh ≠ 0 → supp w = supp h ∨
      ∃ (z : ι → F) (sz : ι) (a : (ι → F) → F), Tri T h g z sh sg sz i p q ∧ supp w = {sh, sg, sz} ∧
        a h ≠ 0 ∧ a g ≠ 0 ∧ a z ≠ 0 ∧ w = ∑ x ∈ T, a x • x := by
    intro w hw hws
    have hwV : w ∈ checksIn C 2 V := ⟨hw, hcl w hw sh hshV hws⟩
    obtain ⟨a, ha⟩ := hcoef w hwV
    rcases triangle_or hT hhT hgT hne eh eg hip hiq csh csg ci cp cq hgp hhq ha (hw3 w hwV) hws with
      h1 | ⟨z, sz, t, h2, h3, h4, h5⟩
    · left
      have : w = a h • h := by
        rw [ha, Finset.sum_eq_single h (fun x hx hxh => by rw [h1 x hx hxh, zero_smul])
          (fun h2 => absurd hhT h2)]
      rw [this]
      refine supp_smul _ (fun h0 => hws ?_) h
      rw [this, h0]; simp
    · exact Or.inr ⟨z, sz, a, t, h2, h3, h4, h5, ha⟩
  -- the singleton of `z` does not depend on the chosen check
  have htri_unique : ∀ z sz z' sz', Tri T h g z sh sg sz i p q → Tri T h g z' sh sg sz' i p q →
      sz = sz' := by
    intro z sz z' sz' s s'
    have e : z = z' := by
      have zp := ne_zero_of_supp s.sz' (i := p) (by simp)
      have zp' := ne_zero_of_supp s'.sz' (i := p) (by simp)
      exact ((col_two_rows cp hhT s.zT s'.zT s.hz hp0 zp zp').resolve_left s'.hz.symm).symm
    subst e
    have : sz' ∈ supp z := by rw [s'.sz']; simp
    rw [s.sz'] at this
    rcases (by simpa using this : sz' = sz ∨ sz' = p ∨ sz' = q) with e | e | e
    · exact e.symm
    · exact absurd e (col_ne s'.csz cp)
    · exact absurd e (col_ne s'.csz cq)
  -- some repair check of `sh` produces the triangle
  obtain ⟨z, sz, a, tr, hu3, ah, ag, az, u, hu⟩ : ∃ (z : ι → F) (sz : ι) (a : (ι → F) → F),
      Tri T h g z sh sg sz i p q ∧ (∃ u, supp u = {sh, sg, sz} ∧ u = ∑ x ∈ T, a x • x) ∧
        a h ≠ 0 ∧ a g ≠ 0 ∧ a z ≠ 0 ∧ ∃ u : ι → F, supp u = {sh, sg, sz} ∧ u = ∑ x ∈ T, a x • x := by
    obtain ⟨u, hu, v, hv', hu0, hv0, hm⟩ := hT2 sh
    rcases hdich u hu hu0 with e1 | ⟨z, sz, a, h1, h2, h3, h4, h5, h6⟩
    · rcases hdich v hv' hv0 with e2 | ⟨z, sz, a, h1, h2, h3, h4, h5, h6⟩
      · exact absurd hm (hmeet3 u v (by rw [e1]; exact hw3 h hhV) (e1.trans e2.symm) sh)
      · exact ⟨z, sz, a, h1, ⟨v, h2, h6⟩, h3, h4, h5, v, h2, h6⟩
    · exact ⟨z, sz, a, h1, ⟨u, h2, h6⟩, h3, h4, h5, u, h2, h6⟩
  clear hu3
  have zs0 : z sz ≠ 0 := ne_zero_of_supp tr.sz' (by simp)
  have zp0 : z p ≠ 0 := ne_zero_of_supp tr.sz' (by simp)
  have zq0 : z q ≠ 0 := ne_zero_of_supp tr.sz' (by simp)
  have gs0 : g sg ≠ 0 := ne_zero_of_supp eg (by simp)
  let V' : Finset ι := {i, p, sh, q, sg, sz}
  have hsub : ∀ x ∈ ({h, g, z} : Finset (ι → F)), supp x ⊆ V' := by
    intro x hx
    rcases (by simpa using hx : x = h ∨ x = g ∨ x = z) with rfl | rfl | rfl
    · rw [eh]; intro y; simp only [V', Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [eg]; intro y; simp only [V', Finset.mem_insert, Finset.mem_singleton]; tauto
    · rw [tr.sz']; intro y; simp only [V', Finset.mem_insert, Finset.mem_singleton]; tauto
  have hspan3 : ∀ a b c : F, supp (a • h + b • g + c • z) ⊆ V' := by
    intro a b c y hy
    by_contra hn
    have h1 := (notMem_supp h y).mp fun h' => hn (hsub h (by simp) h')
    have h2 := (notMem_supp g y).mp fun h' => hn (hsub g (by simp) h')
    have h3 := (notMem_supp z y).mp fun h' => hn (hsub z (by simp) h')
    simp [h1, h2, h3] at hy
  have hV'V : V' ⊆ V := by
    have hzV : z ∈ checksIn C 2 V := t2 tr.zT
    intro y hy
    rcases (by simpa [V'] using hy : y = i ∨ y = p ∨ y = sh ∨ y = q ∨ y = sg ∨ y = sz) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hiV
    · exact hhV.2 (by simpa using hp0)
    · exact hshV
    · exact hgV.2 (by simpa using gq0)
    · exact hgV.2 (by simpa using gs0)
    · exact hzV.2 (by simpa using zs0)
  have hcombo : ∀ w ∈ localChecks C 2, ∀ y ∈ V', w y ≠ 0 → ∃ a b c : F, w = a • h + b • g + c • z := by
    intro w hw y hy hwy
    obtain ⟨b, hb⟩ := hcoef w ⟨hw, hcl w hw y (hV'V hy) hwy⟩
    exact ⟨_, _, _, tr.closed hT hb hw.2.2 hy hwy⟩
  have hV' : V' = V := compSet_minimal K V' hV'V ⟨i, by simp [V']⟩ (by
    intro w hw y hy hwy
    obtain ⟨a, b, c, rfl⟩ := hcombo w hw y hy hwy
    exact hspan3 a b c)
  let e : Fin 6 → ι := ![i, p, sh, q, sg, sz]
  have d1 := col_ne csh ci
  have d2 := col_ne csh cp
  have d3 := col_ne csh cq
  have d4 := col_ne csg ci
  have d5 := col_ne csg cp
  have d6 := col_ne csg cq
  have d7 := col_ne tr.csz ci
  have d8 := col_ne tr.csz cp
  have d9 := col_ne tr.csz cq
  have he : Function.Injective e := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first
      | rfl
      | exact absurd hxy d1
      | exact absurd hxy.symm d1
      | exact absurd hxy d2
      | exact absurd hxy.symm d2
      | exact absurd hxy d3
      | exact absurd hxy.symm d3
      | exact absurd hxy d4
      | exact absurd hxy.symm d4
      | exact absurd hxy d5
      | exact absurd hxy.symm d5
      | exact absurd hxy d6
      | exact absurd hxy.symm d6
      | exact absurd hxy d7
      | exact absurd hxy.symm d7
      | exact absurd hxy d8
      | exact absurd hxy.symm d8
      | exact absurd hxy d9
      | exact absurd hxy.symm d9
      | exact absurd hxy tr.nip
      | exact absurd hxy.symm tr.nip
      | exact absurd hxy tr.niq
      | exact absurd hxy.symm tr.niq
      | exact absurd hxy tr.npq
      | exact absurd hxy.symm tr.npq
      | exact absurd hxy tr.nhg
      | exact absurd hxy.symm tr.nhg
      | exact absurd hxy tr.nhz
      | exact absurd hxy.symm tr.nhz
      | exact absurd hxy tr.ngz
      | exact absurd hxy.symm tr.ngz
  have heV : univ.image e = V := by
    rw [← hV']
    ext y
    simp only [V', Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨c, rfl⟩; fin_cases c <;> simp [e]
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  have hV6 : V.card = 6 := by rw [← heV, Finset.card_image_of_injective _ he]; simp
  have hm3 : localRank C 2 V = 3 := by omega
  refine ⟨hV6, hm3, ?_, e, ![(a h * h i)⁻¹, (a h * h p)⁻¹, (a h * h sh)⁻¹, (a g * g q)⁻¹,
    (a g * g sg)⁻¹, (a z * z sz)⁻¹], he, heV, ?_, ?_⟩
  · -- at most two disjoint repairs at `sh`
    by_contra ht3
    obtain ⟨c, hc, hd⟩ := exists_checks hC sh
    let f : Fin 3 → Fin t := fun x => ⟨x, by omega⟩
    have hf : ∀ x y, x ≠ y → f x ≠ f y := fun x y hxy h => hxy (Fin.ext (by simpa [f] using h))
    have hsame : ∀ x y, x ≠ y → supp (c (f x)) ≠ supp (c (f y)) := fun x y hxy hs =>
      hmeet3 _ _ (hw3 _ ⟨(hc (f x)).1, hcl _ (hc (f x)).1 sh hshV (hc (f x)).2⟩) hs sh
        (hd _ _ (hf x y hxy))
    have htwo : ∀ x, supp (c (f x)) = supp h ∨ supp (c (f x)) = {sh, sg, sz} := fun x => by
      rcases hdich _ (hc (f x)).1 (hc (f x)).2 with h1 | ⟨z', sz', -, h1, h2, -⟩
      · exact Or.inl h1
      · right; rw [h2, htri_unique _ _ _ _ tr h1]
    rcases htwo 0 with h0 | h0 <;> rcases htwo 1 with h1 | h1 <;> rcases htwo 2 with h2 | h2
    · exact hsame 0 1 (by decide) (h0.trans h1.symm)
    · exact hsame 0 1 (by decide) (h0.trans h1.symm)
    · exact hsame 0 2 (by decide) (h0.trans h2.symm)
    · exact hsame 1 2 (by decide) (h1.trans h2.symm)
    · exact hsame 1 2 (by decide) (h1.trans h2.symm)
    · exact hsame 0 2 (by decide) (h0.trans h2.symm)
    · exact hsame 0 1 (by decide) (h0.trans h1.symm)
    · exact hsame 0 1 (by decide) (h0.trans h1.symm)
  · intro c; fin_cases c <;> simp [ah, ag, az, hi0, hp0, hs0, gq0, gs0, zs0]
  · -- the row space
    have zero : ∀ x : ι → F, ∀ S, supp x = S → ∀ y ∉ S, x y = 0 := fun x S hS y hy => by
      rw [← hS] at hy; simpa using hy
    have npi := tr.nip
    have nqi := tr.niq
    have npq := tr.npq
    have n1 := tr.nhg
    have n2 := tr.nhz
    have n3 := tr.ngz
    have h_q : h q = 0 := hhq
    have h_sg : h sg = 0 := zero h _ eh sg (by simp [n1.symm, d4, d5])
    have h_sz : h sz = 0 := zero h _ eh sz (by simp [n2.symm, d7, d8])
    have g_sh : g sh = 0 := zero g _ eg sh (by simp [n1, d1, d3])
    have g_sz : g sz = 0 := zero g _ eg sz (by simp [n3.symm, d7, d9])
    have z_i : z i = 0 := zero z _ tr.sz' i (by simp [d7.symm, npi, nqi])
    have z_sh : z sh = 0 := zero z _ tr.sz' sh (by simp [n2, d2, d3])
    have z_sg : z sg = 0 := zero z _ tr.sz' sg (by simp [n3, d5, d6])
    have uz : ∀ y, y = i ∨ y = p ∨ y = q → u y = 0 := by
      intro y hy
      refine zero u _ hu.1 y ?_
      rcases hy with rfl | rfl | rfl
      · simp [d1.symm, d4.symm, d7.symm]
      · simp [d2.symm, d5.symm, d8.symm]
      · simp [d3.symm, d6.symm, d9.symm]
    have ri : a h * h i + a g * g i = 0 := by
      rw [← eval_two hu.2 ci hhT hgT hne hi0 gi0]; exact uz i (by simp)
    have rp : a h * h p + a z * z p = 0 := by
      rw [← eval_two hu.2 cp hhT tr.zT tr.hz hp0 zp0]; exact uz p (by simp)
    have rq : a g * g q + a z * z q = 0 := by
      rw [← eval_two hu.2 cq hgT tr.zT tr.gz gq0 zq0]; exact uz q (by simp)
    have hspan : ∀ w, w ∈ Submodule.span F (checksIn C 2 V) ↔
        ∃ b c d : F, w = b • h + c • g + d • z := by
      intro w
      constructor
      · intro hw
        refine Submodule.span_induction (p := fun w _ => ∃ b c d : F, w = b • h + c • g + d • z)
          ?_ ⟨0, 0, 0, by simp⟩ ?_ ?_ hw
        · intro x hx
          have : ∃ y, x y ≠ 0 := by
            by_contra hz; push Not at hz; exact hx.1.2.1 (funext hz)
          obtain ⟨y, hy⟩ := this
          exact hcombo x hx.1 y (hV' ▸ hx.2 (by simpa using hy)) hy
        · rintro x y - - ⟨b, c, d, rfl⟩ ⟨b', c', d', rfl⟩
          exact ⟨b + b', c + c', d + d', by simp only [add_smul]; abel⟩
        · rintro s x - ⟨b, c, d, rfl⟩
          exact ⟨s * b, s * c, s * d, by simp only [smul_add, smul_smul]⟩
      · rintro ⟨b, c, d, rfl⟩
        exact add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span hhV))
          (Submodule.smul_mem _ _ (Submodule.subset_span hgV)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (t2 tr.zT)))
    intro w
    rw [hspan]
    constructor
    · rintro ⟨b, c, d, rfl⟩
      refine ⟨hV' ▸ hspan3 b c d, ![b / a h, c / a g, d / a z, 0], fun k => ?_⟩
      fin_cases k
      · simp [e, k4l, k4r, z_i]; field_simp
        linear_combination c * ri
      · simp [e, k4l, k4r, hgp]; field_simp
        linear_combination d * rp
      · simp [e, k4l, k4r, g_sh, z_sh]; field_simp
      · simp [e, k4l, k4r, hhq]; field_simp
        linear_combination d * rq
      · simp [e, k4l, k4r, h_sg, z_sg]; field_simp
      · simp [e, k4l, k4r, h_sz, g_sz]; field_simp
    · rintro ⟨hsw, y, hy⟩
      have hy' : ∀ b c d : F, b = a h * (y 0 - y 3) → c = a g * (y 1 - y 3) → d = a z * (y 2 - y 3) →
          w = b • h + c • g + d • z := by
        intro b c d hb hc hd
        subst hb hc hd
        funext l
        by_cases hl : l ∈ V
        · rw [← heV] at hl
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hl
          have hk := hy k
          fin_cases k
          · simp [e, k4l, k4r, z_i] at hk ⊢
            field_simp at hk; linear_combination hk - (y 1 - y 3) * ri
          · simp [e, k4l, k4r, hgp] at hk ⊢
            field_simp at hk; linear_combination hk - (y 2 - y 3) * rp
          · simp [e, k4l, k4r, g_sh, z_sh] at hk ⊢
            field_simp at hk; linear_combination hk
          · simp [e, k4l, k4r, hhq] at hk ⊢
            field_simp at hk; linear_combination hk - (y 2 - y 3) * rq
          · simp [e, k4l, k4r, h_sg, z_sg] at hk ⊢
            field_simp at hk; linear_combination hk
          · simp [e, k4l, k4r, h_sz, g_sz] at hk ⊢
            field_simp at hk; linear_combination hk
        · have h1 : w l = 0 := by by_contra h'; exact hl (hsw (by simpa using h'))
          have h2 := (notMem_supp _ l).mp fun h' => hl (hV' ▸ hspan3 (a h * (y 0 - y 3))
            (a g * (y 1 - y 3)) (a z * (y 2 - y 3)) h')
          rw [h1, h2]
      exact ⟨_, _, _, hy' _ _ _ rfl rfl rfl⟩

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
