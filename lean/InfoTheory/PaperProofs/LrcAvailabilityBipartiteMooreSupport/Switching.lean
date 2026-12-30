import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Layers

/-! Degree-preserving switching: a biregular incidence system above the blocklength threshold
can be rewired until any `h` checks are cycle-free (`Sparse`). -/

open Finset

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {L R : Type*} [Fintype L] [Fintype R] {A : L → Finset R} {r : ℕ}

/-- `U` splits into two nonempty parts with disjoint neighbourhoods. -/
def Splits (A : L → Finset R) (U : Finset L) : Prop :=
  ∃ V ⊆ U, V.Nonempty ∧ (U \ V).Nonempty ∧ Disjoint (nbhd A V) (nbhd A (U \ V))

theorem split_of_far_coord {U : Finset L} {h : ℕ} (hU : U.card ≤ h) {x : L} (hx : x ∈ U) {y : R}
    (hy : y ∈ nbhd A U) (hfar : y ∉ Nb A {x} (A x) (h - 1)) : Splits A U := by
  let 𝒮 := U.powerset.filter (fun V => x ∈ V ∧ V ⊆ W A {x} (A x) (V.card - 1))
  have hne : 𝒮.Nonempty := ⟨{x}, by simp [𝒮, hx, W]⟩
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image 𝒮 Finset.card hne
  simp only [𝒮, Finset.mem_filter, Finset.mem_powerset] at hV hmax
  obtain ⟨hVU, hxV, hW⟩ := hV
  have hVc : 1 ≤ V.card := Finset.card_pos.mpr ⟨x, hxV⟩
  refine ⟨V, hVU, ⟨x, hxV⟩, ?_, ?_⟩
  · rw [Finset.sdiff_nonempty]
    intro hUV
    obtain ⟨c, hc, hyc⟩ := (mem_nbhd A).mp hy
    have h1 := Finset.card_le_card hVU
    exact hfar (subset_Nb (W_mono (by omega) (hW (hUV hc))) hyc)
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
    obtain ⟨c', hc', hvc'⟩ := (mem_nbhd A).mp hv'
    rw [Finset.mem_sdiff] at hc'
    have := hmax (insert c' V) ⟨Finset.insert_subset hc'.1 hVU, by simp [hxV], by
      rw [Finset.card_insert_of_notMem hc'.2, Nat.add_sub_cancel]
      refine Finset.insert_subset ?_ (hW.trans (W_mono (by omega)))
      have : V.card = V.card - 1 + 1 := by omega
      rw [this]
      exact mem_W_succ.mpr (Or.inr ⟨v, hvc', subset_Nb (hW hc) hvc⟩)⟩
    rw [Finset.card_insert_of_notMem hc'.2] at this
    omega

theorem split_of_far_check {U : Finset L} {h : ℕ} (hU : U.card ≤ h) {x : L} (hx : x ∈ U) {y : R}
    (hy : y ∈ nbhd A U) (hfar : x ∉ W A ∅ {y} h) : Splits A U := by
  let 𝒮 := U.powerset.filter (fun V => V ⊆ W A ∅ {y} V.card)
  have hne : 𝒮.Nonempty := ⟨∅, by simp [𝒮]⟩
  obtain ⟨V, hV, hmax⟩ := Finset.exists_max_image 𝒮 Finset.card hne
  simp only [𝒮, Finset.mem_filter, Finset.mem_powerset] at hV hmax
  obtain ⟨hVU, hW⟩ := hV
  have hcV := Finset.card_le_card hVU
  refine ⟨V, hVU, ?_, ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hxV => hfar (W_mono (by omega) (hW hxV))⟩⟩,
    ?_⟩
  · by_contra hV0
    rw [Finset.not_nonempty_iff_eq_empty] at hV0
    subst hV0
    obtain ⟨c, hc, hyc⟩ := (mem_nbhd A).mp hy
    have := hmax {c} ⟨by simpa using hc, by
      rw [Finset.singleton_subset_iff, Finset.card_singleton]
      exact mem_W_succ.mpr (Or.inr ⟨y, hyc, N₀_subset_Nb 0 (by simp)⟩)⟩
    simp at this
  · rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
    obtain ⟨c', hc', hvc'⟩ := (mem_nbhd A).mp hv'
    rw [Finset.mem_sdiff] at hc'
    have := hmax (insert c' V) ⟨Finset.insert_subset hc'.1 hVU, by
      rw [Finset.card_insert_of_notMem hc'.2]
      refine Finset.insert_subset ?_ (hW.trans (W_mono (by omega)))
      exact mem_W_succ.mpr (Or.inr ⟨v, hvc', subset_Nb (hW hc) hvc⟩)⟩
    rw [Finset.card_insert_of_notMem hc'.2] at this
    omega

theorem Splits.card_ge {a : ℕ} (hS : Sparse A r a) {U : Finset L} (hU : U.card ≤ a + 1)
    (h : Splits A U) : r * U.card + 2 ≤ (nbhd A U).card := by
  obtain ⟨V, hVU, h1, h2, hd⟩ := h
  have hc := Finset.card_sdiff_add_card_eq_card hVU
  have p1 := Finset.card_pos.mpr h1
  have p2 := Finset.card_pos.mpr h2
  have a1 := hS V h1 (by omega)
  have a2 := hS (U \ V) h2 (by omega)
  have : nbhd A U = nbhd A V ∪ nbhd A (U \ V) := by
    rw [← nbhd_union, Finset.union_sdiff_of_subset hVU]
  rw [this, Finset.card_union_of_disjoint hd, ← hc, Nat.mul_add]
  omega

/-- The switched system: edges `xy, x'y'` become `xy', x'y`. -/
noncomputable def switch (A : L → Finset R) (x x' : L) (y y' : R) (c : L) : Finset R :=
  if c = x then insert y' ((A x).erase y)
  else if c = x' then insert y ((A x').erase y') else A c

section Switch

variable {x x' : L} {y y' : R} (hy : y ∈ A x) (hy' : y' ∈ A x') (h1 : y' ∉ A x) (h2 : y ∉ A x')

include hy' h1 in
theorem switch_ne : x ≠ x' := fun e => h1 (e ▸ hy')

include hy hy' h1 h2

theorem mem_switch {c : L} {v : R} : v ∈ switch A x x' y y' c ↔
    (c = x ∧ (v = y' ∨ (v ≠ y ∧ v ∈ A x))) ∨ (c = x' ∧ (v = y ∨ (v ≠ y' ∧ v ∈ A x'))) ∨
      (c ≠ x ∧ c ≠ x' ∧ v ∈ A c) := by
  have hne := switch_ne (A := A) hy' h1
  unfold switch
  by_cases hx : c = x
  · subst hx; simp [hne]
  · by_cases hx' : c = x'
    · subst hx'; simp [hx]
    · simp [hx, hx']

theorem card_switch (hA : ∀ c, (A c).card = r + 1) (c : L) :
    (switch A x x' y y' c).card = r + 1 := by
  unfold switch
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp [h1]), Finset.card_erase_of_mem hy, hA]; rfl
  · rw [Finset.card_insert_of_notMem (by simp [h2]), Finset.card_erase_of_mem hy', hA]; rfl
  · exact hA c

theorem deg_switch (v : R) : deg (switch A x x' y y') v = deg A v := by
  have hne := switch_ne (A := A) hy' h1
  have hyy : y ≠ y' := fun e => h1 (e ▸ hy)
  unfold deg
  by_cases e1 : v = y
  · subst e1
    have : univ.filter (fun c => v ∈ switch A x x' v y' c) =
        insert x' ((univ.filter (fun c => v ∈ A c)).erase x) := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_switch hy hy' h1 h2,
        Finset.mem_insert, Finset.mem_erase]
      by_cases a : c = x <;> by_cases b : c = x' <;> simp_all
    rw [this, Finset.card_insert_of_notMem (by simp [h2]), Finset.card_erase_of_mem (by simp [hy])]
    have : 0 < (univ.filter (fun c => v ∈ A c)).card := Finset.card_pos.mpr ⟨x, by simp [hy]⟩
    omega
  · by_cases e2 : v = y'
    · subst e2
      have : univ.filter (fun c => v ∈ switch A x x' y v c) =
          insert x ((univ.filter (fun c => v ∈ A c)).erase x') := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_switch hy hy' h1 h2,
          Finset.mem_insert, Finset.mem_erase]
        by_cases a : c = x <;> by_cases b : c = x' <;> simp_all
      rw [this, Finset.card_insert_of_notMem (by simp [h1]),
        Finset.card_erase_of_mem (by simp [hy'])]
      have : 0 < (univ.filter (fun c => v ∈ A c)).card := Finset.card_pos.mpr ⟨x', by simp [hy']⟩
      omega
    · congr 1
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_switch hy hy' h1 h2]
      by_cases a : c = x <;> by_cases b : c = x' <;> simp_all

/-- Neighbourhoods of small check sets do not get worse. -/
theorem nbhd_switch_ge {a h : ℕ} (hS : Sparse A r a) (hah : a + 1 ≤ h)
    (f1 : y' ∉ Nb A {x} (A x) (h - 1)) (f2 : x' ∉ W A ∅ {y} h) {U : Finset L}
    (hU : U.card ≤ a + 1) :
    (nbhd A U).card ≤ (nbhd (switch A x x' y y') U).card ∨
      r * U.card + 1 ≤ (nbhd (switch A x x' y y') U).card := by
  have hne := switch_ne (A := A) hy' h1
  have hyy : y ≠ y' := fun e => h1 (e ▸ hy)
  have ms := fun c v => mem_switch (c := c) (v := v) hy hy' h1 h2
  -- one common computation for a set losing `p` and gaining `q`
  have main : ∀ p q : R, (∀ v ∈ nbhd A U, v ≠ p → v ∈ nbhd (switch A x x' y y') U) →
      q ∈ nbhd (switch A x x' y y') U → q ≠ p → (q ∈ nbhd A U → Splits A U) →
      (nbhd A U).card ≤ (nbhd (switch A x x' y y') U).card ∨
        r * U.card + 1 ≤ (nbhd (switch A x x' y y') U).card := by
    intro p q hsub hq hqp hsp
    have hs : (nbhd A U).erase p ⊆ nbhd (switch A x x' y y') U := fun v hv => by
      rw [Finset.mem_erase] at hv; exact hsub v hv.2 hv.1
    have hle := Finset.pred_card_le_card_erase (s := nbhd A U) (a := p)
    by_cases hqU : q ∈ nbhd A U
    · right
      have := (hsp hqU).card_ge hS hU
      have := Finset.card_le_card hs
      omega
    · left
      have h3 : insert q ((nbhd A U).erase p) ⊆ nbhd (switch A x x' y y') U :=
        Finset.insert_subset hq hs
      have := Finset.card_le_card h3
      rw [Finset.card_insert_of_notMem (by simp [hqU])] at this
      omega
  by_cases hx : x ∈ U
  · by_cases hx' : x' ∈ U
    · left
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
      rw [mem_nbhd]
      by_cases e1 : v = y
      · exact ⟨x', hx', (ms _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl e1⟩))⟩
      · by_cases e2 : v = y'
        · exact ⟨x, hx, (ms _ _).mpr (Or.inl ⟨rfl, Or.inl e2⟩)⟩
        · refine ⟨c, hc, (ms _ _).mpr ?_⟩
          by_cases a1 : c = x
          · subst a1; exact Or.inl ⟨rfl, Or.inr ⟨e1, hvc⟩⟩
          · by_cases a2 : c = x'
            · subst a2; exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨e2, hvc⟩⟩)
            · exact Or.inr (Or.inr ⟨a1, a2, hvc⟩)
    · refine main y y' ?_ ((mem_nbhd _).mpr ⟨x, hx, (ms _ _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩)
        hyy.symm (fun h3 => split_of_far_coord (by omega) hx h3 f1)
      intro v hv e1
      obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
      refine (mem_nbhd _).mpr ⟨c, hc, (ms _ _).mpr ?_⟩
      by_cases a1 : c = x
      · subst a1; exact Or.inl ⟨rfl, Or.inr ⟨e1, hvc⟩⟩
      · exact Or.inr (Or.inr ⟨a1, fun e => hx' (e ▸ hc), hvc⟩)
  · by_cases hx' : x' ∈ U
    · refine main y' y ?_
        ((mem_nbhd _).mpr ⟨x', hx', (ms _ _).mpr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩)
        hyy (fun h3 => split_of_far_check (by omega) hx' h3 f2)
      intro v hv e1
      obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
      refine (mem_nbhd _).mpr ⟨c, hc, (ms _ _).mpr ?_⟩
      by_cases a1 : c = x'
      · subst a1; exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨e1, hvc⟩⟩)
      · exact Or.inr (Or.inr ⟨fun e => hx (e ▸ hc), a1, hvc⟩)
    · left
      refine Finset.card_le_card fun v hv => ?_
      obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
      exact (mem_nbhd _).mpr ⟨c, hc, (ms _ _).mpr (Or.inr (Or.inr
        ⟨fun e => hx (e ▸ hc), fun e => hx' (e ▸ hc), hvc⟩))⟩

/-- A defective minimal set through `x, y` strictly improves. -/
theorem nbhd_switch_gt {a h : ℕ} (hS : Sparse A r a) (hah : a + 1 ≤ h)
    (f1 : y' ∉ Nb A {x} (A x) (h - 1)) {U : Finset L} (hU : U.card ≤ a + 1)
    (hbad : (nbhd A U).card ≤ r * U.card) (hx : x ∈ U) (hyU : y ∈ nbhd A (U.erase x)) :
    (nbhd A U).card < (nbhd (switch A x x' y y') U).card := by
  have hno : ¬ Splits A U := fun h3 => by have := h3.card_ge hS hU; omega
  have hy'U : y' ∉ nbhd A U := fun h3 => hno (split_of_far_coord (by omega) hx h3 f1)
  have hx' : x' ∉ U := fun h3 => hy'U ((mem_nbhd A).mpr ⟨x', h3, hy'⟩)
  have ms := fun c v => mem_switch (c := c) (v := v) hy hy' h1 h2
  have : insert y' (nbhd A U) ⊆ nbhd (switch A x x' y y') U := by
    refine Finset.insert_subset ((mem_nbhd _).mpr ⟨x, hx, (ms _ _).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)⟩)
      fun v hv => ?_
    rw [mem_nbhd]
    have other : ∀ c ∈ U, c ≠ x → v ∈ A c → ∃ c ∈ U, v ∈ switch A x x' y y' c := fun c hc hcx hvc =>
      ⟨c, hc, (ms _ _).mpr (Or.inr (Or.inr ⟨hcx, fun e => hx' (e ▸ hc), hvc⟩))⟩
    obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
    by_cases a1 : c = x
    · by_cases e1 : v = y
      · subst e1
        obtain ⟨c', hc', hvc'⟩ := (mem_nbhd A).mp hyU
        rw [Finset.mem_erase] at hc'
        exact other c' hc'.2 hc'.1 hvc'
      · subst a1; exact ⟨c, hc, (ms _ _).mpr (Or.inl ⟨rfl, Or.inr ⟨e1, hvc⟩⟩)⟩
    · exact other c hc a1 hvc
  have := Finset.card_le_card this
  rw [Finset.card_insert_of_notMem hy'U] at this
  omega

end Switch

/-- Edges counted by coordinates. -/
theorem edges_coord (A : L → Finset R) (Z : Finset R) :
    (univ.filter (fun e : L × R => e.2 ∈ A e.1 ∧ e.2 ∈ Z)).card = ∑ v ∈ Z, deg A v := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right, ← Finset.sum_subset (Finset.subset_univ Z)]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [deg, Finset.card_filter]; simp only [hv, and_true]
  · intro v _ hv; simp [hv]

/-- Edges counted by checks. -/
theorem edges_check (hA : ∀ c, (A c).card = r + 1) (Y : Finset L) :
    (univ.filter (fun e : L × R => e.2 ∈ A e.1 ∧ e.1 ∈ Y)).card = (r + 1) * Y.card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ Y)]
  · rw [Finset.sum_congr rfl (g := fun _ => r + 1)]
    · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · intro c hc
      rw [← hA c]; simp [hc]
  · intro c _ hc; simp [hc]

/-- An edge far from both ends of `xy` exists above the threshold. -/
theorem exists_far_edge {t b h : ℕ} (hr : 1 ≤ r) (ht2 : 2 ≤ t) (hA : ∀ c, (A c).card = r + 1)
    (ht : ∀ v, t ≤ deg A v) (hb : excess A t univ ≤ b) (hh : 1 ≤ h)
    (hL : 2 * ((r + 1) * (t + b) * ∑ i ∈ range h, (r * (t - 1)) ^ i) ≤ (r + 1) * Fintype.card L)
    {x : L} {y : R} (hy : y ∈ A x) :
    ∃ x' y', y' ∈ A x' ∧ y' ∉ Nb A {x} (A x) (h - 1) ∧ x' ∉ W A ∅ {y} h := by
  let E : Finset (L × R) := univ.filter (fun e => e.2 ∈ A e.1)
  let E1 := E.filter (fun e => e.2 ∈ Nb A {x} (A x) (h - 1))
  let E2 := E.filter (fun e => e.1 ∈ W A ∅ {y} h)
  have hE : E.card = (r + 1) * Fintype.card L := by
    have := edges_check hA univ
    simpa [E] using this
  have hE1 : E1.card = ∑ v ∈ Nb A {x} (A x) (h - 1), deg A v := by
    rw [← edges_coord]; simp only [E1, E, Finset.filter_filter]
  have hE2 : E2.card = (r + 1) * (W A ∅ {y} h).card := by
    rw [← edges_check hA]; simp only [E2, E, Finset.filter_filter]
  have b1 := ball_check hA ht hr ht2 x (h - 1)
  rw [Nat.sub_add_cancel hh, ← hE1] at b1
  have b2 := Nat.mul_le_mul_left (r + 1) (ball_coord hA ht hr ht2 y h)
  rw [← hE2, ← mul_assoc] at b2
  have hmono : (r + 1) * (t + excess A t univ) * ∑ i ∈ range h, (r * (t - 1)) ^ i ≤
      (r + 1) * (t + b) * ∑ i ∈ range h, (r * (t - 1)) ^ i := by gcongr
  have hx1 : (x, y) ∈ E1 := by
    simp only [E1, E, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hy, N₀_subset_Nb _ hy⟩
  have hx2 : (x, y) ∈ E2 := by
    simp only [E2, E, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hy, W_mono hh ?_⟩
    exact mem_W_succ.mpr (Or.inr ⟨y, hy, N₀_subset_Nb 0 (by simp)⟩)
  have h3 := Finset.card_union_add_card_inter E1 E2
  have h4 : 0 < (E1 ∩ E2).card := Finset.card_pos.mpr ⟨_, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
  have hlt : (E1 ∪ E2).card < E.card := by omega
  obtain ⟨e, he, hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨e.1, e.2, by simpa [E] using he, fun h5 => hne ?_, fun h5 => hne ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h5⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, h5⟩)

/-- Switching: above the threshold some system with the same degrees is sparse up to `h`. -/
theorem exists_sparse {t b h : ℕ} (hr : 1 ≤ r) (ht2 : 2 ≤ t) (hh : 1 ≤ h) (A₀ : L → Finset R)
    (hA₀ : ∀ c, (A₀ c).card = r + 1) (ht : ∀ v, t ≤ deg A₀ v) (hb : excess A₀ t univ ≤ b)
    (hL : 2 * ((r + 1) * (t + b) * ∑ i ∈ range h, (r * (t - 1)) ^ i) ≤
      (r + 1) * Fintype.card L) :
    ∃ A : L → Finset R, (∀ c, (A c).card = r + 1) ∧ (∀ v, deg A v = deg A₀ v) ∧ Sparse A r h := by
  suffices ∀ a ≤ h, ∃ A : L → Finset R, (∀ c, (A c).card = r + 1) ∧ (∀ v, deg A v = deg A₀ v) ∧
      Sparse A r a from this h le_rfl
  intro a
  induction a with
  | zero =>
    intro _
    refine ⟨A₀, hA₀, fun _ => rfl, fun U h1 h2 => ?_⟩
    have := Finset.card_pos.mpr h1; omega
  | succ a ih =>
    intro hah
    obtain ⟨A₁, g1, g2, g3⟩ := ih (by omega)
    let gap : (L → Finset R) → Finset L → ℕ := fun A U => r * U.card + 1 - (nbhd A U).card
    let Φ : (L → Finset R) → ℕ := fun A => ∑ U ∈ univ.filter (fun U : Finset L => U.card = a + 1),
      gap A U
    let 𝒜 : Finset (L → Finset R) := univ.filter (fun A =>
      (∀ c, (A c).card = r + 1) ∧ (∀ v, deg A v = deg A₀ v) ∧ Sparse A r a)
    obtain ⟨A, hA𝒜, hmin⟩ := Finset.exists_min_image 𝒜 Φ ⟨A₁, by simp [𝒜, g1, g2, g3]⟩
    simp only [𝒜, Finset.mem_filter, Finset.mem_univ, true_and] at hA𝒜 hmin
    obtain ⟨hA, hd, hS⟩ := hA𝒜
    refine ⟨A, hA, hd, ?_⟩
    by_contra hns
    -- a defective set of size `a + 1`
    have : ∃ U : Finset L, U.card = a + 1 ∧ (nbhd A U).card ≤ r * U.card := by
      unfold Sparse at hns
      push Not at hns
      obtain ⟨U, h1, h2, h3⟩ := hns
      refine ⟨U, ?_, by omega⟩
      by_contra hne
      have := hS U h1 (by omega); omega
    obtain ⟨U₀, hU₀, hbad⟩ := this
    have : ∃ x ∈ U₀, ∃ y ∈ A x, y ∈ nbhd A (U₀.erase x) := by
      by_contra hn
      push Not at hn
      obtain ⟨x, hx⟩ : U₀.Nonempty := Finset.card_pos.mp (by omega)
      have hdis : Disjoint (A x) (nbhd A (U₀.erase x)) :=
        Finset.disjoint_left.mpr fun y hy => hn x hx y hy
      have he : nbhd A U₀ = A x ∪ nbhd A (U₀.erase x) := by
        rw [← nbhd_insert, Finset.insert_erase hx]
      have hc : (U₀.erase x).card = a := by rw [Finset.card_erase_of_mem hx, hU₀]; rfl
      rw [he, Finset.card_union_of_disjoint hdis, hA, hU₀, Nat.mul_succ] at hbad
      rcases Finset.eq_empty_or_nonempty (U₀.erase x) with h0 | h0
      · rw [h0] at hc; simp at hc; subst hc; omega
      · have := hS _ h0 hc.le
        rw [hc] at this; omega
    obtain ⟨x, hx, y, hy, hyU⟩ := this
    have hbA : excess A t univ ≤ b := by
      simpa [excess, hd] using hb
    obtain ⟨x', y', hy', f1, f2⟩ := exists_far_edge hr ht2 hA (fun v => hd v ▸ ht v) hbA
      (show 1 ≤ h by omega) hL hy
    have h1 : y' ∉ A x := fun h3 => f1 (N₀_subset_Nb _ h3)
    have h2 : y ∉ A x' := fun h3 => f2 (W_mono hh
      (mem_W_succ.mpr (Or.inr ⟨y, h3, N₀_subset_Nb 0 (by simp)⟩)))
    have hge := fun U hU => nbhd_switch_ge hy hy' h1 h2 hS hah f1 f2 (U := U) hU
    have hlt : Φ (switch A x x' y y') < Φ A := by
      refine Finset.sum_lt_sum (fun U hU => ?_) ⟨U₀, by simp [hU₀], ?_⟩
      · have hU' : U.card = a + 1 := by simpa using hU
        have := hge U hU'.le
        simp only [gap]; omega
      · have := nbhd_switch_gt hy hy' h1 h2 hS hah f1 hU₀.le hbad hx hyU
        simp only [gap]; omega
    refine absurd (hmin (switch A x x' y y') ⟨card_switch hy hy' h1 h2 hA,
      fun v => (deg_switch hy hy' h1 h2 v).trans (hd v), fun U h3 h4 => ?_⟩) (not_le.mpr hlt)
    have h5 := hS U h3 h4
    have := hge U (by omega)
    omega

/-! ### The starting system -/

/-- The cyclic system: check `c` is joined to `c(r+1), …, c(r+1) + r` modulo `n`. -/
theorem exists_start {n m t b : ℕ} (hn : r + 1 ≤ n) (hb : b ≤ r) (hm : m * (r + 1) = n * t + b) :
    ∃ A : Fin m → Finset (Fin n), (∀ c, (A c).card = r + 1) ∧ (∀ v, t ≤ deg A v) ∧
      (∀ v, deg A v ≤ t + 1) ∧ excess A t univ = b := by
  have hn0 : 0 < n := by omega
  let f : Fin m → Fin (r + 1) → Fin n := fun c i => ⟨(c * (r + 1) + i) % n, Nat.mod_lt _ hn0⟩
  have hf : ∀ c, Function.Injective (f c) := by
    intro c i j hij
    have h1 : (c * (r + 1) + i) % n = (c * (r + 1) + j) % n := by simpa [f] using hij
    have h2 : (i : ℕ) ≡ j [MOD n] := Nat.ModEq.add_left_cancel' _ h1
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h2 (by omega) (by omega))
  let A : Fin m → Finset (Fin n) := fun c => univ.image (f c)
  have hdeg : ∀ v : Fin n, deg A v = t + if (v : ℕ) < b then 1 else 0 := by
    intro v
    have h1 : deg A v = ((range (m * (r + 1))).filter (fun e => e ≡ v [MOD n])).card := by
      unfold deg
      symm
      refine Finset.card_bij (fun e he => ⟨e / (r + 1), ?_⟩) ?_ ?_ ?_
      · rw [Finset.mem_filter, Finset.mem_range] at he
        exact (Nat.div_lt_iff_lt_mul (by omega)).mpr he.1
      · intro e he
        rw [Finset.mem_filter, Finset.mem_range] at he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_image]
        refine ⟨⟨e % (r + 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        simp only [f]
        rw [mul_comm, Nat.div_add_mod, he.2, Nat.mod_eq_of_lt v.2]
      · intro e he e' he' hee
        rw [Finset.mem_filter] at he he'
        have h2 : e / (r + 1) = e' / (r + 1) := by simpa using hee
        have h3 : e ≡ e' [MOD n] := he.2.trans he'.2.symm
        have d1 := Nat.div_add_mod e (r + 1)
        have d2 := Nat.div_add_mod e' (r + 1)
        rw [← h2] at d2
        rw [← d1, ← d2] at h3
        have h4 := Nat.ModEq.add_left_cancel' _ h3
        have m1 := Nat.mod_lt e (show 0 < r + 1 by omega)
        have m2 := Nat.mod_lt e' (show 0 < r + 1 by omega)
        have := Nat.ModEq.eq_of_lt_of_lt h4 (by omega) (by omega)
        omega
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_image] at hc
        obtain ⟨i, hi⟩ := hc
        have hi' : (c * (r + 1) + i) % n = v := by simpa [f] using congrArg Fin.val hi
        refine ⟨c * (r + 1) + i, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, by rw [Nat.ModEq, hi', Nat.mod_eq_of_lt v.2]⟩
          have := c.2; have := i.2
          calc (c : ℕ) * (r + 1) + i < c * (r + 1) + (r + 1) := by omega
            _ = (c + 1) * (r + 1) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
        · apply Fin.ext
          simp only
          rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt i.2, add_zero]
    rw [h1, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ hn0, hm,
      Nat.mul_add_div hn0, Nat.div_eq_of_lt (by omega), Nat.mul_add_mod, Nat.mod_eq_of_lt v.2,
      Nat.mod_eq_of_lt (show b < n by omega), add_zero]
  refine ⟨A, fun c => ?_, fun v => ?_, fun v => ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (hf c)]; simp
  · rw [hdeg]; omega
  · rw [hdeg]; split <;> omega
  · simp only [excess, hdeg, Nat.add_sub_cancel_left]
    rw [← Finset.card_filter]
    have : univ.filter (fun v : Fin n => (v : ℕ) < b) =
        (Finset.range b).attachFin (fun i hi => by have := Finset.mem_range.mp hi; omega) := by
      ext v; simp
    rw [this]; simp

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
