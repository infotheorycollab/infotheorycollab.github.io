import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.ConicPalette
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.SubtreeReduction
import Mathlib.Data.Real.Sqrt
import Mathlib.NumberTheory.Bertrand

/-!
# Lemma 5, Theorem 1, and Corollary 1: Potential-Guided Coloring and Min-Cut-Two Upper Bound

Formalizes:
- **Lemma 5** (`lem:potential`): Potential-guided backward topological coloring using
  `Φ(c) = 2 + ⌊(c - 3)² / 4⌋` by lexicographic induction on `(c, M)` (Cases 0, 1, 2, 3).
- **Theorem 1** (`thm:k2`): Min-cut-two parameterized field-size upper bound at rate three
  for `k₂ = 0` (general and even `q` via hyperoval), `k₂ = 1` (via Lemma 3), and general
  `k₂ ≥ 1` (via Lemma 4).
- **Corollary 1** (`cor:k2`): Necessary growth of `k₂` for super-`√N` lower bounds via
  Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`).
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators Classical

/-! ### Potential Function `Φ(c) = 2 + ⌊(c - 3)² / 4⌋` -/

/-- Potential function `Φ(c) = 2 + ⌊(c - 3)² / 4⌋` from Lemma 5. -/
def phiPotential (c : ℕ) : ℕ := 2 + (c - 3) ^ 2 / 4

lemma phiPotential_three : phiPotential 3 = 2 := rfl
lemma phiPotential_four : phiPotential 4 = 2 := rfl

lemma phiPotential_step (c : ℕ) (hc : 4 ≤ c) :
    phiPotential c = phiPotential (c - 1) + ((c + 1) / 2 - 2) := by
  unfold phiPotential
  rcases Nat.even_or_odd c with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- c = m + m, m ≥ 2
    have hm2 : 2 ≤ m := by omega
    have h1 : c - 3 = 2 * m - 3 := by omega
    have h2 : c - 1 - 3 = 2 * m - 4 := by omega
    have h3 : (c + 1) / 2 - 2 = m - 2 := by omega
    rw [h1, h2, h3]
    have hs1 : (2 * m - 3) ^ 2 = 4 * ((m - 2) * (m - 1)) + 1 := by
      cases m with
      | zero => omega
      | succ a => cases a with
        | zero => omega
        | succ b =>
          rw [show 2 * (b + 2) - 3 = 2 * b + 1 by omega, show b + 2 - 2 = b by omega,
            show b + 2 - 1 = b + 1 by omega]; ring
    have hs2 : (2 * m - 4) ^ 2 = 4 * ((m - 2) ^ 2) := by
      cases m with
      | zero => omega
      | succ a => cases a with
        | zero => omega
        | succ b =>
          rw [show 2 * (b + 2) - 4 = 2 * b by omega, show b + 2 - 2 = b by omega]; ring
    rw [hs1, hs2, Nat.mul_add_div (by decide : 0 < 4), Nat.mul_div_right _ (by decide : 0 < 4)]
    have hdiff : (m - 2) * (m - 1) = (m - 2) ^ 2 + (m - 2) := by
      cases m with
      | zero => omega
      | succ a => cases a with
        | zero => omega
        | succ b =>
          rw [show b + 2 - 2 = b by omega, show b + 2 - 1 = b + 1 by omega]; ring
    omega
  · -- c = 2*m + 1, m ≥ 2
    have hm2 : 2 ≤ m := by omega
    have h1 : c - 3 = 2 * m - 2 := by omega
    have h2 : c - 1 - 3 = 2 * m - 3 := by omega
    have h3 : (c + 1) / 2 - 2 = m - 1 := by omega
    rw [h1, h2, h3]
    have hs1 : (2 * m - 2) ^ 2 = 4 * ((m - 1) ^ 2) := by
      cases m with
      | zero => omega
      | succ a => cases a with
        | zero => omega
        | succ b =>
          rw [show 2 * (b + 2) - 2 = 2 * (b + 1) by omega, show b + 2 - 1 = b + 1 by omega]; ring
    have hs2 : (2 * m - 3) ^ 2 = 4 * ((m - 2) * (m - 1)) + 1 := by
      cases m with
      | zero => omega
      | succ a => cases a with
        | zero => omega
        | succ b =>
          rw [show 2 * (b + 2) - 3 = 2 * b + 1 by omega, show b + 2 - 2 = b by omega,
            show b + 2 - 1 = b + 1 by omega]; ring
    rw [hs1, hs2, Nat.mul_add_div (by decide : 0 < 4), Nat.mul_div_right _ (by decide : 0 < 4)]
    have hdiff : (m - 1) ^ 2 = (m - 2) * (m - 1) + (m - 1) := by
      cases m with
      | zero => omega
      | succ a => cases a with
        | zero => omega
        | succ b =>
          rw [show b + 2 - 2 = b by omega, show b + 2 - 1 = b + 1 by omega]; ring
    omega

/-! ### Helper: KeyProperty Non-Collinearity for Any Triple in `R ∪ S_pal` -/

lemma keyProperty_noncol_with_S {N : ℕ} {Γ : SubtreeDAG N 3} {F : Type*} [Field F]
    {R_nodes : Finset (Fin Γ.n)} {v : Fin Γ.n → (Fin 3 → F)} {S_pal : Finset (Fin 3 → F)}
    (hKP : KeyProperty Γ R_nodes v S_pal)
    {p : Fin 3 → F} (hp : p ∈ S_pal)
    {a b : Fin 3 → F}
    (ha : (∃ x ∈ R_nodes, a = v x) ∨ a ∈ S_pal)
    (hb : (∃ y ∈ R_nodes, b = v y) ∨ b ∈ S_pal)
    (hab : ¬ PropEq a b) (hpa : ¬ PropEq p a) (hpb : ¬ PropEq p b) :
    ¬ Collinear p a b := by
  rcases ha with ⟨x, hx, rfl⟩ | haS <;> rcases hb with ⟨y, hy, rfl⟩ | hbS
  · have hxy : x ≠ y := fun h => hab (h ▸ propEq_refl _)
    intro hcol
    apply hKP.RRS_noncol x hx y hy hxy p hp
    unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol
  · have hpb_ne : p ≠ b := fun h => hpb (h ▸ propEq_refl _)
    intro hcol
    apply hKP.RSS_noncol x hx p hp b hbS hpb_ne
    unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol
  · have hpa_ne : p ≠ a := fun h => hpa (h ▸ propEq_refl _)
    intro hcol
    apply hKP.RSS_noncol y hy p hp a haS hpa_ne
    unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol
  · have hpa_ne : p ≠ a := fun h => hpa (h ▸ propEq_refl _)
    have hpb_ne : p ≠ b := fun h => hpb (h ▸ propEq_refl _)
    have hab_ne : a ≠ b := fun h => hab (h ▸ propEq_refl _)
    exact hKP.SSS_noncol p hp a haS b hbS hpa_ne hpb_ne hab_ne

lemma keyProperty_erase {N : ℕ} {Γ : SubtreeDAG N 3} {F : Type*} [Field F]
    {R_nodes : Finset (Fin Γ.n)} {v : Fin Γ.n → (Fin 3 → F)} {S_pal : Finset (Fin 3 → F)}
    (hKP : KeyProperty Γ R_nodes v S_pal) (p : Fin 3 → F) :
    KeyProperty Γ R_nodes v (S_pal.erase p) where
  R_ne_zero := hKP.R_ne_zero
  S_ne_zero := fun q hq => hKP.S_ne_zero q (Finset.mem_of_mem_erase hq)
  R_inj := hKP.R_inj
  S_inj := fun q hq r hr => hKP.S_inj q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr)
  RS_disj := fun x hx q hq => hKP.RS_disj x hx q (Finset.mem_of_mem_erase hq)
  SSS_noncol := fun q hq r hr s hs =>
    hKP.SSS_noncol q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr) s (Finset.mem_of_mem_erase hs)
  RSS_noncol := fun x hx q hq r hr =>
    hKP.RSS_noncol x hx q (Finset.mem_of_mem_erase hq) r (Finset.mem_of_mem_erase hr)
  RRS_noncol := fun x hx y hy hxy q hq =>
    hKP.RRS_noncol x hx y hy hxy q (Finset.mem_of_mem_erase hq)
  RRR_noncol := hKP.RRR_noncol

/-! ### Lemma 5 (`lem:potential`): Potential-Guided Backward Topological Coloring -/

set_option maxHeartbeats 600000 in
/-- Core lexicographic induction on `(S_pal.card, W_free.card)` proving Lemma 5. -/
lemma potential_induction {N : ℕ} (Γ : SubtreeDAG N 3) {F : Type*} [Field F]
    (R_nodes : Finset (Fin Γ.n)) (v : Fin Γ.n → (Fin 3 → F)) :
    ∀ (c : ℕ), 3 ≤ c →
    ∀ (M : ℕ) (S_pal : Finset (Fin 3 → F)),
      S_pal.card = c →
      KeyProperty Γ R_nodes v S_pal →
      ∀ (W_free : Finset (Fin Γ.n)),
        W_free.card = M →
        W_free ⊆ Γ.U3 →
        Disjoint W_free R_nodes →
        (∀ w ∈ W_free, ∀ p ∈ Γ.parents w, p ∈ R_nodes ∪ Γ.sources ∪ W_free) →
        ∀ (T3 : List (Fin Γ.n × Fin Γ.n × Fin Γ.n)) (T2 : List (Fin Γ.n × Fin Γ.n)),
          (∀ t ∈ T3, kappa Γ ({t.1, t.2.1, t.2.2} : Finset (Fin Γ.n)) = 3 ∧
            t.1 ∈ R_nodes ∪ Γ.sources ∪ W_free ∧
            t.2.1 ∈ R_nodes ∪ Γ.sources ∪ W_free ∧
            t.2.2 ∈ R_nodes ∪ Γ.sources ∪ W_free) →
          (∀ p ∈ T2, kappa Γ ({p.1, p.2} : Finset (Fin Γ.n)) = 2 ∧
            p.1 ∈ R_nodes ∪ Γ.sources ∪ W_free ∧
            p.2 ∈ R_nodes ∪ Γ.sources ∪ W_free) →
          2 * T3.length + T2.length ≤ phiPotential c →
          ∃ v' : Fin Γ.n → (Fin 3 → F),
            (∀ x ∈ R_nodes, v' x = v x) ∧
            (∀ x ∈ R_nodes ∪ Γ.sources ∪ W_free, (∃ y ∈ R_nodes, v' x = v y) ∨ v' x ∈ S_pal) ∧
            (∀ w ∈ W_free, v' w ∈ Submodule.span F (v' '' (Γ.parents w : Set (Fin Γ.n)))) ∧
            (∀ t ∈ T3, ¬ Collinear (v' t.1) (v' t.2.1) (v' t.2.2)) ∧
            (∀ p ∈ T2, ¬ PropEq (v' p.1) (v' p.2)) := by
  classical
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih_c =>
    intro hc M
    induction M with
    | zero =>
      -- Base case M = 0: W_free = ∅; assign distinct points of S_pal to Γ.sources \ R_nodes
      intro S_pal hSc hKP W_free hWcard _ _ _ T3 T2 hT3 hT2 _
      have hWempty : W_free = ∅ := Finset.card_eq_zero.mp hWcard
      subst hWempty
      let S_free := Γ.sources \ R_nodes
      have hSfree_le : S_free.card ≤ S_pal.card := by
        have hsrc : Γ.sources.card ≤ 3 := by
          have : Γ.sources = Finset.univ.filter (fun i : Fin Γ.n => i.val < 3) := rfl
          rw [this]
          have hbij : (Finset.univ.filter (fun i : Fin Γ.n => i.val < 3)).card = 3 := by
            have : (Finset.univ.filter (fun i : Fin Γ.n => i.val < 3)).card =
                (Finset.univ : Finset (Fin 3)).card := by
              refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
              · intro b _
                exact ⟨⟨b.val, lt_of_lt_of_le b.isLt Γ.hn⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
            simpa using this
          omega
        calc S_free.card ≤ Γ.sources.card := Finset.card_le_card Finset.sdiff_subset
          _ ≤ 3 := hsrc
          _ ≤ S_pal.card := by omega
      obtain ⟨Psub, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hSfree_le
      let eFree : S_free ≃ Psub := Fintype.equivOfCardEq (by simp [hPcard])
      let v' : Fin Γ.n → (Fin 3 → F) := fun x =>
        if hx : x ∈ S_free then (eFree ⟨x, hx⟩).1 else v x
      have hv'_R : ∀ x ∈ R_nodes, v' x = v x := fun x hx => by
        have hnot : x ∉ S_free := fun h => (Finset.mem_sdiff.mp h).2 hx
        simp [v', hnot]
      have hv'_Sfree : ∀ x ∈ S_free, v' x ∈ S_pal := fun x hx => by
        simp only [v', hx, ↓reduceDIte]
        exact hPsub (eFree ⟨x, hx⟩).2
      have hv'_inj : ∀ x ∈ R_nodes ∪ Γ.sources, ∀ y ∈ R_nodes ∪ Γ.sources, x ≠ y →
          ¬ PropEq (v' x) (v' y) := by
        intro x hx y hy hxy
        by_cases hxR : x ∈ R_nodes <;> by_cases hyR : y ∈ R_nodes
        · rw [hv'_R x hxR, hv'_R y hyR]; exact hKP.R_inj x hxR y hyR hxy
        · have hyS : y ∈ S_free := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hy).resolve_left hyR, hyR⟩
          rw [hv'_R x hxR]; exact hKP.RS_disj x hxR (v' y) (hv'_Sfree y hyS)
        · have hxS : x ∈ S_free := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left hxR, hxR⟩
          rw [hv'_R y hyR]; exact fun h => hKP.RS_disj y hyR (v' x) (hv'_Sfree x hxS) (propEq_symm h)
        · have hxS : x ∈ S_free := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left hxR, hxR⟩
          have hyS : y ∈ S_free := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hy).resolve_left hyR, hyR⟩
          apply hKP.S_inj (v' x) (hv'_Sfree x hxS) (v' y) (hv'_Sfree y hyS)
          simp only [v', hxS, hyS, ↓reduceDIte]
          intro heq
          exact hxy (congr_arg Subtype.val (eFree.injective (Subtype.ext heq)))
      refine ⟨v', hv'_R, ?_, by simp, ?_, ?_⟩
      · intro x hx
        simp only [Finset.union_empty] at hx
        by_cases hxR : x ∈ R_nodes
        · exact Or.inl ⟨x, hxR, hv'_R x hxR⟩
        · exact Or.inr (hv'_Sfree x (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left hxR, hxR⟩))
      · rintro ⟨x, y, z⟩ ht
        rcases hT3 (x, y, z) ht with ⟨hkap, hx, hy, hz⟩
        simp only [Finset.union_empty] at hx hy hz
        have hcard3 : ({x, y, z} : Finset (Fin Γ.n)).card = 3 := by
          have h1 := kappa_le_card Γ ({x, y, z} : Finset (Fin Γ.n))
          have h2 : ({x, y, z} : Finset (Fin Γ.n)).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
          dsimp only at hkap; omega
        have hxy : x ≠ y := by
          intro h; rw [h, Finset.insert_idem] at hcard3
          have : ({y, z} : Finset _).card ≤ 2 := Finset.card_le_two; omega
        have hxz : x ≠ z := by
          intro h; rw [h] at hcard3
          have : ({z, y, z} : Finset _) = {z, y} := by ext w; simp; tauto
          rw [this] at hcard3
          have : ({z, y} : Finset _).card ≤ 2 := Finset.card_le_two; omega
        have hyz : y ≠ z := by
          intro h; rw [h] at hcard3
          have : ({x, z, z} : Finset _) = {x, z} := by ext w; simp
          rw [this] at hcard3
          have : ({x, z} : Finset _).card ≤ 2 := Finset.card_le_two; omega
        have hmem_RS : ∀ u ∈ R_nodes ∪ Γ.sources, (∃ r ∈ R_nodes, v' u = v r) ∨ v' u ∈ S_pal := by
          intro u hu
          by_cases huR : u ∈ R_nodes
          · exact Or.inl ⟨u, huR, hv'_R u huR⟩
          · exact Or.inr (hv'_Sfree u (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hu).resolve_left huR, huR⟩))
        by_cases hxR : x ∈ R_nodes
        · by_cases hyR : y ∈ R_nodes
          · by_cases hzR : z ∈ R_nodes
            · rw [hv'_R x hxR, hv'_R y hyR, hv'_R z hzR]
              exact hKP.RRR_noncol x hxR y hyR z hzR hkap
            · have hzS : v' z ∈ S_pal := hv'_Sfree z (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hz).resolve_left hzR, hzR⟩)
              intro hcol
              apply keyProperty_noncol_with_S hKP hzS (hmem_RS x hx) (hmem_RS y hy)
                (hv'_inj x hx y hy hxy) (hv'_inj z hz x hx hxz.symm) (hv'_inj z hz y hy hyz.symm)
              unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol
          · have hyS : v' y ∈ S_pal := hv'_Sfree y (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hy).resolve_left hyR, hyR⟩)
            intro hcol
            apply keyProperty_noncol_with_S hKP hyS (hmem_RS x hx) (hmem_RS z hz)
              (hv'_inj x hx z hz hxz) (hv'_inj y hy x hx hxy.symm) (hv'_inj y hy z hz hyz)
            unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol
        · have hxS : v' x ∈ S_pal := hv'_Sfree x (Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hx).resolve_left hxR, hxR⟩)
          exact keyProperty_noncol_with_S hKP hxS (hmem_RS y hy) (hmem_RS z hz)
            (hv'_inj y hy z hz hyz) (hv'_inj x hx y hy hxy) (hv'_inj x hx z hz hxz)
      · rintro ⟨x, y⟩ hp
        rcases hT2 (x, y) hp with ⟨hkap, hx, hy⟩
        simp only [Finset.union_empty] at hx hy
        have hxy : x ≠ y := by
          intro h; dsimp only at hkap; rw [h, Finset.pair_eq_singleton] at hkap
          have := kappa_le_card Γ {y}; simp at this; omega
        exact hv'_inj x hx y hy hxy
    | succ M ih_M =>
      -- Inductive step M + 1 ≥ 1: pick w = max' W_free (topologically last!)
      intro S_pal hSc hKP W_free hWcard hWU3 hWdisj hWpar T3 T2 hT3 hT2 hPhi
      have hWne : W_free.Nonempty := Finset.card_pos.mp (by omega)
      let w := W_free.max' hWne
      have hwW : w ∈ W_free := Finset.max'_mem W_free hWne
      have hwU3 : w ∈ Γ.U3 := hWU3 hwW
      have hw_ge3 : 3 ≤ w.val := (Finset.mem_filter.mp hwU3).2.1
      have hw_kap3 : kappa Γ (Γ.parents w) = 3 := (Finset.mem_filter.mp hwU3).2.2
      have hw_not_R : w ∉ R_nodes := Finset.disjoint_left.mp hWdisj hwW
      let W' := W_free.erase w
      have hW'card : W'.card = M := by rw [Finset.card_erase_of_mem hwW, hWcard]; omega
      have hW'U3 : W' ⊆ Γ.U3 := (Finset.erase_subset w W_free).trans hWU3
      have hW'disj : Disjoint W' R_nodes := Disjoint.mono_left (Finset.erase_subset w W_free) hWdisj
      -- Crucial topological property: no p ∈ parents x (for x ∈ W' ∪ {w}) can equal w!
      have hpar_not_w : ∀ x ∈ W_free, ∀ p ∈ Γ.parents x, p ≠ w := by
        intro x hx p hp hpw
        have hlt : p < x := Γ.parents_lt x p hp
        have hle : x ≤ w := Finset.le_max' W_free x hx
        rw [hpw] at hlt
        exact lt_irrefl w (lt_of_lt_of_le hlt hle)
      have hW'par : ∀ x ∈ W', ∀ p ∈ Γ.parents x, p ∈ R_nodes ∪ Γ.sources ∪ W' := by
        intro x hx p hp
        have hxW : x ∈ W_free := Finset.mem_of_mem_erase hx
        have hmem := hWpar x hxW p hp
        have hne := hpar_not_w x hxW p hp
        simp only [W', Finset.mem_union, Finset.mem_erase] at hmem ⊢
        tauto
      have hw_par_in : ∀ p ∈ Γ.parents w, p ∈ R_nodes ∪ Γ.sources ∪ W' := by
        intro p hp
        have hmem := hWpar w hwW p hp
        have hne := hpar_not_w w hwW p hp
        simp only [W', Finset.mem_union, Finset.mem_erase] at hmem ⊢
        tauto
      -- Partition T3 and T2 into constraints containing w vs not containing w
      let hasW3 : Fin Γ.n × Fin Γ.n × Fin Γ.n → Bool := fun t => decide (t.1 = w ∨ t.2.1 = w ∨ t.2.2 = w)
      let hasW2 : Fin Γ.n × Fin Γ.n → Bool := fun p => decide (p.1 = w ∨ p.2 = w)
      let T3_w := T3.filter hasW3
      let T3_no := T3.filter (fun t => !hasW3 t)
      let T2_w := T2.filter hasW2
      let T2_no := T2.filter (fun p => !hasW2 p)
      set d3 := T3_w.length with hd3_def
      set d2 := T2_w.length with hd2_def
      have hlist_split : ∀ {α : Type} (p : α → Bool) (l : List α),
          (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
        intro α p l
        induction l with
        | nil => simp
        | cons a t ih => cases hpa : p a <;> simp [hpa] <;> omega
      have hT3_len : T3_w.length + T3_no.length = T3.length := hlist_split hasW3 T3
      have hT2_len : T2_w.length + T2_no.length = T2.length := hlist_split hasW2 T2
      -- Helper: any node in R_nodes ∪ Γ.sources ∪ W_free that ≠ w lies in R_nodes ∪ Γ.sources ∪ W'
      have hmem_W' : ∀ x, x ∈ R_nodes ∪ Γ.sources ∪ W_free → x ≠ w → x ∈ R_nodes ∪ Γ.sources ∪ W' := by
        intro x hx hne
        simp only [W', Finset.mem_union, Finset.mem_erase] at hx ⊢
        tauto
      -- Helper: extract the two partners of w in a 3-constraint containing w
      let dropW3 (t : Fin Γ.n × Fin Γ.n × Fin Γ.n) : Fin Γ.n × Fin Γ.n :=
        if t.1 = w then (t.2.1, t.2.2)
        else if t.2.1 = w then (t.1, t.2.2)
        else (t.1, t.2.1)
      let dropW2 (p : Fin Γ.n × Fin Γ.n) : Fin Γ.n :=
        if p.1 = w then p.2 else p.1
      -- Case split on d3 + d2 = 0, d3 + d2 = 1, or d3 + d2 ≥ 2
      by_cases hcase0 : d3 + d2 = 0
      · -- Case 0: w appears in no active constraint
        have hT3_eq : T3_no = T3 := by
          have hw0 : T3_w = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hno : ∀ t ∈ T3, !hasW3 t = true := by
            intro t ht
            cases h3 : hasW3 t
            · rfl
            · exfalso
              have hmem : t ∈ T3_w := List.mem_filter.mpr ⟨ht, h3⟩
              rw [hw0] at hmem; exact List.not_mem_nil hmem
          exact List.filter_eq_self.mpr hno
        have hT2_eq : T2_no = T2 := by
          have hw0 : T2_w = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hno : ∀ p ∈ T2, !hasW2 p = true := by
            intro p hp
            cases h2 : hasW2 p
            · rfl
            · exfalso
              have hmem : p ∈ T2_w := List.mem_filter.mpr ⟨hp, h2⟩
              rw [hw0] at hmem; exact List.not_mem_nil hmem
          exact List.filter_eq_self.mpr hno
        have hT3' : ∀ t ∈ T3, kappa Γ {t.1, t.2.1, t.2.2} = 3 ∧
            t.1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ t.2.1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ t.2.2 ∈ R_nodes ∪ Γ.sources ∪ W' := by
          intro t ht
          have hnot : hasW3 t = false := by
            have := (List.mem_filter.mp (hT3_eq ▸ ht)).2; simpa using this
          simp only [hasW3, decide_eq_false_iff_not, not_or] at hnot
          rcases hT3 t ht with ⟨hkap, h1, h2, h3⟩
          exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2.1, hmem_W' _ h3 hnot.2.2⟩
        have hT2' : ∀ p ∈ T2, kappa Γ {p.1, p.2} = 2 ∧
            p.1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ p.2 ∈ R_nodes ∪ Γ.sources ∪ W' := by
          intro p hp
          have hnot : hasW2 p = false := by
            have := (List.mem_filter.mp (hT2_eq ▸ hp)).2; simpa using this
          simp only [hasW2, decide_eq_false_iff_not, not_or] at hnot
          rcases hT2 p hp with ⟨hkap, h1, h2⟩
          exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2⟩
        obtain ⟨v', hv'R, hv'img, hv'span, hv'T3, hv'T2⟩ :=
          ih_M S_pal hSc hKP W' hW'card hW'U3 hW'disj hW'par T3 T2 hT3' hT2' hPhi
        let p0 := (Γ.parents_nonempty w hw_ge3).choose
        have hp0 : p0 ∈ Γ.parents w := (Γ.parents_nonempty w hw_ge3).choose_spec
        have hp0_ne : p0 ≠ w := hpar_not_w w hwW p0 hp0
        refine ⟨Function.update v' w (v' p0), ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx; rw [Function.update_of_ne (show x ≠ w from fun h => hw_not_R (h ▸ hx)), hv'R x hx]
        · intro x hx
          by_cases hxw : x = w
          · rw [hxw, Function.update_self]; exact hv'img p0 (hw_par_in p0 hp0)
          · rw [Function.update_of_ne hxw]; exact hv'img x (hmem_W' x hx hxw)
        · intro x hx
          by_cases hxw : x = w
          · rw [hxw, Function.update_self]
            apply Submodule.subset_span
            exact ⟨p0, hp0, Function.update_of_ne hp0_ne _ _⟩
          · rw [Function.update_of_ne hxw]
            have hxW' : x ∈ W' := Finset.mem_erase.mpr ⟨hxw, hx⟩
            have hsp := hv'span x hxW'
            have himg : v' '' (Γ.parents x : Set (Fin Γ.n)) =
                (Function.update v' w (v' p0)) '' (Γ.parents x : Set (Fin Γ.n)) := by
              ext y; simp only [Set.mem_image, Finset.mem_coe]
              exact exists_congr fun p => and_congr_right fun hp => by
                rw [Function.update_of_ne (hpar_not_w x hx p hp)]
            rwa [← himg]
        · intro t ht
          have hnot : hasW3 t = false := by
            have := (List.mem_filter.mp (hT3_eq ▸ ht)).2; simpa using this
          simp only [hasW3, decide_eq_false_iff_not, not_or] at hnot
          rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
          exact hv'T3 t ht
        · intro p hp
          have hnot : hasW2 p = false := by
            have := (List.mem_filter.mp (hT2_eq ▸ hp)).2; simpa using this
          simp only [hasW2, decide_eq_false_iff_not, not_or] at hnot
          rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
          exact hv'T2 p hp
      · by_cases hcase1 : d3 + d2 = 1
        · -- Case 1: w appears in exactly one active constraint!
          -- Either d3 = 1, d2 = 0 (replace w by p_w ∈ parents w in that 3-sink via Lemma 2)
          -- or d3 = 0, d2 = 1 (replace w by p_w ∈ parents w in that 2-constraint via Lemma 2).
          by_cases hd3_1 : d3 = 1
          · -- Unique 3-sink t0 ∈ T3_w, and d2 = 0
            obtain ⟨t0, ht0_eq⟩ := List.length_eq_one_iff.mp hd3_1
            have ht0_mem : t0 ∈ T3 := (List.mem_filter.mp (ht0_eq ▸ List.mem_singleton_self t0)).1
            have ht0_w : hasW3 t0 = true := (List.mem_filter.mp (ht0_eq ▸ List.mem_singleton_self t0)).2
            rcases hT3 t0 ht0_mem with ⟨ht0_kap, ht0_1, ht0_2, ht0_3⟩
            -- The other two vertices form B = {a, b} with κ(B) = 2 and {t0.1, t0.2.1, t0.2.2} = insert w B
            let ab := dropW3 t0
            have hset_eq : ({t0.1, t0.2.1, t0.2.2} : Finset (Fin Γ.n)) = insert w {ab.1, ab.2} := by
              simp only [hasW3, decide_eq_true_eq] at ht0_w
              dsimp only [ab, dropW3]
              split_ifs with h1 h2
              · rw [h1]
              · rw [h2]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
              · have h3 : t0.2.2 = w := by tauto
                rw [h3]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            have hkap_ab : kappa Γ {ab.1, ab.2} = 2 := by
              have h1 : kappa Γ (insert w {ab.1, ab.2}) ≤ kappa Γ {ab.1, ab.2} + 1 :=
                kappa_insert_le_add_one Γ w _
              have h2 : kappa Γ {ab.1, ab.2} ≤ ({ab.1, ab.2} : Finset _).card := kappa_le_card Γ _
              have h3 : ({ab.1, ab.2} : Finset _).card ≤ 2 := Finset.card_le_two
              rw [hset_eq] at ht0_kap
              omega
            have hgt : kappa Γ {ab.1, ab.2} < kappa Γ (insert w {ab.1, ab.2}) := by
              rw [hset_eq] at ht0_kap; omega
            obtain ⟨pw, hpw_par, hpw_kap⟩ := exists_parent_kappa_insert_eq Γ hw_ge3 {ab.1, ab.2} hgt
            have hab_ne_w : ab.1 ≠ w ∧ ab.2 ≠ w := by
              have hcard3 : (insert w ({ab.1, ab.2} : Finset (Fin Γ.n))).card = 3 := by
                have h1 := kappa_le_card Γ (insert w {ab.1, ab.2})
                have h2 : (insert w ({ab.1, ab.2} : Finset (Fin Γ.n))).card ≤ 3 :=
                  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
                rw [hset_eq] at ht0_kap; omega
              constructor <;> intro h <;> rw [h] at hcard3
              · have : insert w ({w, ab.2} : Finset _) = {w, ab.2} := by ext z; simp
                rw [this] at hcard3; have := Finset.card_le_two (a := w) (b := ab.2); omega
              · have : insert w ({ab.1, w} : Finset _) = {ab.1, w} := by ext z; simp
                rw [this] at hcard3; have := Finset.card_le_two (a := ab.1) (b := w); omega
            have hab_in_W' : ab.1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ ab.2 ∈ R_nodes ∪ Γ.sources ∪ W' := by
              have hmem_ab : ab.1 ∈ R_nodes ∪ Γ.sources ∪ W_free ∧ ab.2 ∈ R_nodes ∪ Γ.sources ∪ W_free := by
                dsimp only [ab, dropW3]
                split_ifs
                · exact ⟨ht0_2, ht0_3⟩
                · exact ⟨ht0_1, ht0_3⟩
                · exact ⟨ht0_1, ht0_2⟩
              exact ⟨hmem_W' _ hmem_ab.1 hab_ne_w.1, hmem_W' _ hmem_ab.2 hab_ne_w.2⟩
            let T3' := (pw, ab.1, ab.2) :: T3_no
            have hT3'_len : T3'.length = T3.length := by simp [T3']; omega
            have hT2_eq : T2_no = T2 := by
              have hw0 : T2_w = [] := List.eq_nil_of_length_eq_zero (by omega)
              refine List.filter_eq_self.mpr fun p hp => ?_
              cases h2 : hasW2 p
              · rfl
              · exfalso
                have hmem : p ∈ T2_w := List.mem_filter.mpr ⟨hp, h2⟩
                rw [hw0] at hmem; exact List.not_mem_nil hmem
            obtain ⟨v', hv'R, hv'img, hv'span, hv'T3, hv'T2⟩ :=
              ih_M S_pal hSc hKP W' hW'card hW'U3 hW'disj hW'par T3' T2
                (by
                  intro t ht
                  rcases List.mem_cons.mp ht with rfl | htno
                  · exact ⟨by simpa [hkap_ab] using hpw_kap, hw_par_in pw hpw_par, hab_in_W'.1, hab_in_W'.2⟩
                  · rcases List.mem_filter.mp htno with ⟨htT3, hnot⟩
                    simp only [Bool.not_eq_true', hasW3, decide_eq_false_iff_not, not_or] at hnot
                    rcases hT3 t htT3 with ⟨hkap, h1, h2, h3⟩
                    exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2.1, hmem_W' _ h3 hnot.2.2⟩)
                (by
                  intro p hp
                  have hnot : hasW2 p = false := by
                    have := (List.mem_filter.mp (hT2_eq ▸ hp)).2; simpa using this
                  simp only [hasW2, decide_eq_false_iff_not, not_or] at hnot
                  rcases hT2 p hp with ⟨hkap, h1, h2⟩
                  exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2⟩)
                (by rw [hT3'_len]; exact hPhi)
            refine ⟨Function.update v' w (v' pw), ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx; rw [Function.update_of_ne (show x ≠ w from fun h => hw_not_R (h ▸ hx)), hv'R x hx]
            · intro x hx
              by_cases hxw : x = w
              · rw [hxw, Function.update_self]; exact hv'img pw (hw_par_in pw hpw_par)
              · rw [Function.update_of_ne hxw]; exact hv'img x (hmem_W' x hx hxw)
            · intro x hx
              by_cases hxw : x = w
              · rw [hxw, Function.update_self]
                apply Submodule.subset_span
                exact ⟨pw, hpw_par, Function.update_of_ne (hpar_not_w w hwW pw hpw_par) _ _⟩
              · rw [Function.update_of_ne hxw]
                have hsp := hv'span x (Finset.mem_erase.mpr ⟨hxw, hx⟩)
                have himg : v' '' (Γ.parents x : Set (Fin Γ.n)) =
                    (Function.update v' w (v' pw)) '' (Γ.parents x : Set (Fin Γ.n)) := by
                  ext y; simp only [Set.mem_image, Finset.mem_coe]
                  exact exists_congr fun p => and_congr_right fun hp => by
                    rw [Function.update_of_ne (hpar_not_w x hx p hp)]
                rwa [← himg]
            · intro t ht
              by_cases htw : hasW3 t = true
              · have ht_eq : t = t0 := by
                  have : t ∈ T3_w := List.mem_filter.mpr ⟨ht, htw⟩
                  rw [ht0_eq] at this; exact List.mem_singleton.mp this
                subst ht_eq
                have hnc := hv'T3 (pw, ab.1, ab.2) List.mem_cons_self
                simp only [hasW3, decide_eq_true_eq] at ht0_w
                dsimp only [ab, dropW3] at hnc hab_ne_w
                split_ifs at hnc hab_ne_w with h1 h2
                · rw [h1, Function.update_self, Function.update_of_ne hab_ne_w.1, Function.update_of_ne hab_ne_w.2]
                  exact hnc
                · rw [h2, Function.update_self, Function.update_of_ne hab_ne_w.1, Function.update_of_ne hab_ne_w.2]
                  intro hcol; apply hnc; unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol
                · have h3 : t.2.2 = w := by tauto
                  rw [h3, Function.update_self, Function.update_of_ne hab_ne_w.1, Function.update_of_ne hab_ne_w.2]
                  intro hcol; apply hnc; unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol
              · have hnot : hasW3 t = false := Bool.eq_false_iff.mpr htw
                have htno : t ∈ T3_no := List.mem_filter.mpr ⟨ht, by simp [hnot]⟩
                simp only [hasW3, decide_eq_false_iff_not, not_or] at hnot
                rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
                exact hv'T3 t (List.mem_cons_of_mem _ htno)
            · intro p hp
              have hnot : hasW2 p = false := by
                have := (List.mem_filter.mp (hT2_eq ▸ hp)).2; simpa using this
              simp only [hasW2, decide_eq_false_iff_not, not_or] at hnot
              rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
              exact hv'T2 p hp
          · -- d3 = 0, d2 = 1: unique 2-constraint p0 ∈ T2_w
            have hd2_1 : d2 = 1 := by omega
            obtain ⟨p0, hp0_eq⟩ := List.length_eq_one_iff.mp hd2_1
            have hp0_mem : p0 ∈ T2 := (List.mem_filter.mp (hp0_eq ▸ List.mem_singleton_self p0)).1
            have hp0_w : hasW2 p0 = true := (List.mem_filter.mp (hp0_eq ▸ List.mem_singleton_self p0)).2
            rcases hT2 p0 hp0_mem with ⟨hp0_kap, hp0_1, hp0_2⟩
            let z0 := dropW2 p0
            have hset_eq : ({p0.1, p0.2} : Finset (Fin Γ.n)) = insert w {z0} := by
              simp only [hasW2, decide_eq_true_eq] at hp0_w
              dsimp only [z0, dropW2]
              split_ifs with h1
              · rw [h1]
              · have h2 : p0.2 = w := by tauto
                rw [h2]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            have hkap_z0 : kappa Γ {z0} = 1 := by
              have h1 := kappa_insert_le_add_one Γ w {z0}
              have h2 := kappa_le_card Γ {z0}
              rw [hset_eq] at hp0_kap; simp at h2; omega
            have hgt : kappa Γ {z0} < kappa Γ (insert w {z0}) := by rw [hset_eq] at hp0_kap; omega
            obtain ⟨pw, hpw_par, hpw_kap⟩ := exists_parent_kappa_insert_eq Γ hw_ge3 {z0} hgt
            have hz0_ne : z0 ≠ w := by
              intro h; rw [h] at hset_eq
              have : insert w ({w} : Finset _) = {w} := by ext z; simp
              rw [this] at hset_eq
              rw [hset_eq] at hp0_kap; have := kappa_le_card Γ {w}; simp at this; omega
            have hz0_in_W' : z0 ∈ R_nodes ∪ Γ.sources ∪ W' := by
              have hmem_z0 : z0 ∈ R_nodes ∪ Γ.sources ∪ W_free := by
                dsimp only [z0, dropW2]
                split_ifs
                · exact hp0_2
                · exact hp0_1
              exact hmem_W' _ hmem_z0 hz0_ne
            let T2' := (pw, z0) :: T2_no
            have hT2'_len : T2'.length = T2.length := by simp [T2']; omega
            have hT3_eq : T3_no = T3 := by
              have hw0 : T3_w = [] := List.eq_nil_of_length_eq_zero (by omega)
              refine List.filter_eq_self.mpr fun t ht => ?_
              cases h3 : hasW3 t
              · rfl
              · exfalso
                have hmem : t ∈ T3_w := List.mem_filter.mpr ⟨ht, h3⟩
                rw [hw0] at hmem; exact List.not_mem_nil hmem
            obtain ⟨v', hv'R, hv'img, hv'span, hv'T3, hv'T2⟩ :=
              ih_M S_pal hSc hKP W' hW'card hW'U3 hW'disj hW'par T3 T2'
                (by
                  intro t ht
                  have hnot : hasW3 t = false := by
                    have := (List.mem_filter.mp (hT3_eq ▸ ht)).2; simpa using this
                  simp only [hasW3, decide_eq_false_iff_not, not_or] at hnot
                  rcases hT3 t ht with ⟨hkap, h1, h2, h3⟩
                  exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2.1, hmem_W' _ h3 hnot.2.2⟩)
                (by
                  intro p hp
                  rcases List.mem_cons.mp hp with rfl | hpno
                  · exact ⟨by simpa [hkap_z0] using hpw_kap, hw_par_in pw hpw_par, hz0_in_W'⟩
                  · rcases List.mem_filter.mp hpno with ⟨hpT2, hnot⟩
                    simp only [Bool.not_eq_true', hasW2, decide_eq_false_iff_not, not_or] at hnot
                    rcases hT2 p hpT2 with ⟨hkap, h1, h2⟩
                    exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2⟩)
                (by rw [hT2'_len]; exact hPhi)
            refine ⟨Function.update v' w (v' pw), ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx; rw [Function.update_of_ne (show x ≠ w from fun h => hw_not_R (h ▸ hx)), hv'R x hx]
            · intro x hx
              by_cases hxw : x = w
              · rw [hxw, Function.update_self]; exact hv'img pw (hw_par_in pw hpw_par)
              · rw [Function.update_of_ne hxw]; exact hv'img x (hmem_W' x hx hxw)
            · intro x hx
              by_cases hxw : x = w
              · rw [hxw, Function.update_self]
                apply Submodule.subset_span
                exact ⟨pw, hpw_par, Function.update_of_ne (hpar_not_w w hwW pw hpw_par) _ _⟩
              · rw [Function.update_of_ne hxw]
                have hsp := hv'span x (Finset.mem_erase.mpr ⟨hxw, hx⟩)
                have himg : v' '' (Γ.parents x : Set (Fin Γ.n)) =
                    (Function.update v' w (v' pw)) '' (Γ.parents x : Set (Fin Γ.n)) := by
                  ext y; simp only [Set.mem_image, Finset.mem_coe]
                  exact exists_congr fun p => and_congr_right fun hp => by
                    rw [Function.update_of_ne (hpar_not_w x hx p hp)]
                rwa [← himg]
            · intro t ht
              have hnot : hasW3 t = false := by
                have := (List.mem_filter.mp (hT3_eq ▸ ht)).2; simpa using this
              simp only [hasW3, decide_eq_false_iff_not, not_or] at hnot
              rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
              exact hv'T3 t ht
            · intro p hp
              by_cases hpw' : hasW2 p = true
              · have hp_eq : p = p0 := by
                  have : p ∈ T2_w := List.mem_filter.mpr ⟨hp, hpw'⟩
                  rw [hp0_eq] at this; exact List.mem_singleton.mp this
                subst hp_eq
                have hnp := hv'T2 (pw, z0) List.mem_cons_self
                simp only [hasW2, decide_eq_true_eq] at hp0_w
                dsimp only [z0, dropW2] at hnp hz0_ne
                split_ifs at hnp hz0_ne with h1
                · rw [h1, Function.update_self, Function.update_of_ne hz0_ne]; exact hnp
                · have h2 : p.2 = w := by tauto
                  rw [h2, Function.update_self, Function.update_of_ne hz0_ne]
                  exact fun h => hnp (propEq_symm h)
              · have hnot : hasW2 p = false := Bool.eq_false_iff.mpr hpw'
                have hpno : p ∈ T2_no := List.mem_filter.mpr ⟨hp, by simp [hnot]⟩
                simp only [hasW2, decide_eq_false_iff_not, not_or] at hnot
                rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
                exact hv'T2 p (List.mem_cons_of_mem _ hpno)
        · -- Cases 2 & 3: d3 + d2 ≥ 2!
          -- Select 3 parents {q1, q2, q3} ⊆ parents w with κ({q1, q2, q3}) = 3 via Lemma 2!
          have h3_le : 3 ≤ kappa Γ (Γ.parents w) := le_of_eq hw_kap3.symm
          obtain ⟨Q3, hQ3sub, hQ3card, hQ3kap⟩ := exists_subset_kappa_eq Γ h3_le
          rw [Finset.card_eq_three] at hQ3card
          rcases hQ3card with ⟨q1, q2, q3, _, _, _, rfl⟩
          have hq1 : q1 ∈ Γ.parents w := hQ3sub (by simp)
          have hq2 : q2 ∈ Γ.parents w := hQ3sub (by simp)
          have hq3 : q3 ∈ Γ.parents w := hQ3sub (by simp)
          -- Build the updated constraint lists T3' and T2'
          let T3' := (q1, q2, q3) :: T3_no
          let T2' := T3_w.map dropW3 ++ T2_no
          -- Verify invariants on T3' and T2'
          have hT3'_valid : ∀ t ∈ T3', kappa Γ {t.1, t.2.1, t.2.2} = 3 ∧
              t.1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ t.2.1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ t.2.2 ∈ R_nodes ∪ Γ.sources ∪ W' := by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | htno
            · exact ⟨hQ3kap, hw_par_in q1 hq1, hw_par_in q2 hq2, hw_par_in q3 hq3⟩
            · rcases List.mem_filter.mp htno with ⟨htT3, hnot⟩
              simp only [Bool.not_eq_true', hasW3, decide_eq_false_iff_not, not_or] at hnot
              rcases hT3 t htT3 with ⟨hkap, h1, h2, h3⟩
              exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2.1, hmem_W' _ h3 hnot.2.2⟩
          have hdrop3_valid : ∀ t ∈ T3_w, kappa Γ {(dropW3 t).1, (dropW3 t).2} = 2 ∧
              (dropW3 t).1 ≠ w ∧ (dropW3 t).2 ≠ w ∧
              (dropW3 t).1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ (dropW3 t).2 ∈ R_nodes ∪ Γ.sources ∪ W' := by
            intro t ht
            rcases List.mem_filter.mp ht with ⟨htT3, htw⟩
            rcases hT3 t htT3 with ⟨hkap, h1, h2, h3⟩
            simp only [hasW3, decide_eq_true_eq] at htw
            have hset_eq : ({t.1, t.2.1, t.2.2} : Finset (Fin Γ.n)) = insert w {(dropW3 t).1, (dropW3 t).2} := by
              dsimp only [dropW3]
              split_ifs with h1' h2'
              · rw [h1']
              · rw [h2']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
              · have h3' : t.2.2 = w := by tauto
                rw [h3']; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
            rw [hset_eq] at hkap
            have hkap2 : kappa Γ {(dropW3 t).1, (dropW3 t).2} = 2 := by
              have := kappa_insert_le_add_one Γ w {(dropW3 t).1, (dropW3 t).2}
              have := kappa_le_card Γ {(dropW3 t).1, (dropW3 t).2}
              have := Finset.card_le_two (a := (dropW3 t).1) (b := (dropW3 t).2)
              omega
            have hcard3 : (insert w ({(dropW3 t).1, (dropW3 t).2} : Finset (Fin Γ.n))).card = 3 := by
              have := kappa_le_card Γ (insert w {(dropW3 t).1, (dropW3 t).2})
              have : (insert w ({(dropW3 t).1, (dropW3 t).2} : Finset (Fin Γ.n))).card ≤ 3 :=
                le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
              omega
            have hne1 : (dropW3 t).1 ≠ w := by
              intro h; rw [h] at hcard3
              have : insert w ({w, (dropW3 t).2} : Finset _) = {w, (dropW3 t).2} := by ext z; simp
              rw [this] at hcard3; have := Finset.card_le_two (a := w) (b := (dropW3 t).2); omega
            have hne2 : (dropW3 t).2 ≠ w := by
              intro h; rw [h] at hcard3
              have : insert w ({(dropW3 t).1, w} : Finset _) = {(dropW3 t).1, w} := by ext z; simp
              rw [this] at hcard3; have := Finset.card_le_two (a := (dropW3 t).1) (b := w); omega
            refine ⟨hkap2, hne1, hne2, ?_, ?_⟩
            · have hmem1 : (dropW3 t).1 ∈ R_nodes ∪ Γ.sources ∪ W_free := by
                dsimp only [dropW3]; split_ifs <;> assumption
              exact hmem_W' _ hmem1 hne1
            · have hmem2 : (dropW3 t).2 ∈ R_nodes ∪ Γ.sources ∪ W_free := by
                dsimp only [dropW3]; split_ifs <;> assumption
              exact hmem_W' _ hmem2 hne2
          have hT2'_valid : ∀ p ∈ T2', kappa Γ {p.1, p.2} = 2 ∧
              p.1 ∈ R_nodes ∪ Γ.sources ∪ W' ∧ p.2 ∈ R_nodes ∪ Γ.sources ∪ W' := by
            intro p hp
            rcases List.mem_append.mp hp with hmap | hpno
            · rcases List.mem_map.mp hmap with ⟨t, ht, rfl⟩
              have hv := hdrop3_valid t ht
              exact ⟨hv.1, hv.2.2.2.1, hv.2.2.2.2⟩
            · rcases List.mem_filter.mp hpno with ⟨hpT2, hnot⟩
              simp only [Bool.not_eq_true', hasW2, decide_eq_false_iff_not, not_or] at hnot
              rcases hT2 p hpT2 with ⟨hkap, h1, h2⟩
              exact ⟨hkap, hmem_W' _ h1 hnot.1, hmem_W' _ h2 hnot.2⟩
          -- New potential: 2 * |T3'| + |T2'| = 2 * |T3| + |T2| + 2 - (d3 + d2)
          have hPhi_new : 2 * T3'.length + T2'.length + (d3 + d2) = 2 * T3.length + T2.length + 2 := by
            simp only [T3', T2', List.length_cons, List.length_append, List.length_map]
            omega
          -- Helper: once we have a recursive solution v' on S_pal' ⊆ S_pal and a chosen point p* ∈ S_pal
          -- avoiding v'(partners), setting v'' = update v' w p* satisfies everything!
          have hfinish : ∀ (v' : Fin Γ.n → (Fin 3 → F)) (pstar : Fin 3 → F),
              pstar ∈ S_pal →
              (∀ x ∈ R_nodes, v' x = v x) →
              (∀ x ∈ R_nodes ∪ Γ.sources ∪ W', (∃ y ∈ R_nodes, v' x = v y) ∨ v' x ∈ S_pal) →
              (∀ x ∈ W', v' x ∈ Submodule.span F (v' '' (Γ.parents x : Set (Fin Γ.n)))) →
              (∀ t ∈ T3', ¬ Collinear (v' t.1) (v' t.2.1) (v' t.2.2)) →
              (∀ p ∈ T2', ¬ PropEq (v' p.1) (v' p.2)) →
              (∀ t ∈ T3_w, ¬ PropEq pstar (v' (dropW3 t).1) ∧ ¬ PropEq pstar (v' (dropW3 t).2)) →
              (∀ p ∈ T2_w, ¬ PropEq pstar (v' (dropW2 p))) →
              ∃ v'' : Fin Γ.n → (Fin 3 → F),
                (∀ x ∈ R_nodes, v'' x = v x) ∧
                (∀ x ∈ R_nodes ∪ Γ.sources ∪ W_free, (∃ y ∈ R_nodes, v'' x = v y) ∨ v'' x ∈ S_pal) ∧
                (∀ x ∈ W_free, v'' x ∈ Submodule.span F (v'' '' (Γ.parents x : Set (Fin Γ.n)))) ∧
                (∀ t ∈ T3, ¬ Collinear (v'' t.1) (v'' t.2.1) (v'' t.2.2)) ∧
                (∀ p ∈ T2, ¬ PropEq (v'' p.1) (v'' p.2)) := by
            intro v' pstar hpstar hv'R hv'img hv'span hv'T3 hv'T2 hav3 hav2
            refine ⟨Function.update v' w pstar, ?_, ?_, ?_, ?_, ?_⟩
            · intro x hx; rw [Function.update_of_ne (show x ≠ w from fun h => hw_not_R (h ▸ hx)), hv'R x hx]
            · intro x hx
              by_cases hxw : x = w
              · rw [hxw, Function.update_self]; exact Or.inr hpstar
              · rw [Function.update_of_ne hxw]; exact hv'img x (hmem_W' x hx hxw)
            · intro x hx
              by_cases hxw : x = w
              · rw [hxw, Function.update_self]
                -- v' q1, v' q2, v' q3 are non-collinear, hence span ⊤!
                have hnc := hv'T3 (q1, q2, q3) List.mem_cons_self
                have hli : LinearIndependent F ![v' q1, v' q2, v' q3] :=
                  (linearIndependent_fin3_iff_det_ne_zero _ _ _).mpr hnc
                have htop : Submodule.span F (Set.range ![v' q1, v' q2, v' q3]) = ⊤ :=
                  LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp)
                have hmem_top : pstar ∈ Submodule.span F (Set.range ![v' q1, v' q2, v' q3]) := by
                  rw [htop]; trivial
                refine Submodule.span_mono ?_ hmem_top
                rintro _ ⟨k, rfl⟩
                fin_cases k
                · exact ⟨q1, hq1, Function.update_of_ne (hpar_not_w w hwW q1 hq1) _ _⟩
                · exact ⟨q2, hq2, Function.update_of_ne (hpar_not_w w hwW q2 hq2) _ _⟩
                · exact ⟨q3, hq3, Function.update_of_ne (hpar_not_w w hwW q3 hq3) _ _⟩
              · rw [Function.update_of_ne hxw]
                have hsp := hv'span x (Finset.mem_erase.mpr ⟨hxw, hx⟩)
                have himg : v' '' (Γ.parents x : Set (Fin Γ.n)) =
                    (Function.update v' w pstar) '' (Γ.parents x : Set (Fin Γ.n)) := by
                  ext y; simp only [Set.mem_image, Finset.mem_coe]
                  exact exists_congr fun p => and_congr_right fun hp => by
                    rw [Function.update_of_ne (hpar_not_w x hx p hp)]
                rwa [← himg]
            · intro t ht
              by_cases htw : hasW3 t = true
              · have ht_w : t ∈ T3_w := List.mem_filter.mpr ⟨ht, htw⟩
                have hdv := hdrop3_valid t ht_w
                have hnp_ab := hv'T2 (dropW3 t) (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht_w, rfl⟩))
                have hnc := keyProperty_noncol_with_S hKP hpstar
                  (hv'img (dropW3 t).1 hdv.2.2.2.1) (hv'img (dropW3 t).2 hdv.2.2.2.2)
                  hnp_ab (hav3 t ht_w).1 (hav3 t ht_w).2
                simp only [hasW3, decide_eq_true_eq] at htw
                have hne1 := hdv.2.1; have hne2 := hdv.2.2.1
                dsimp only [dropW3] at hnc hne1 hne2
                split_ifs at hnc hne1 hne2 with h1 h2
                · rw [h1, Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2]
                  exact hnc
                · rw [h2, Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2]
                  intro hcol; apply hnc; unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol
                · have h3 : t.2.2 = w := by tauto
                  rw [h3, Function.update_self, Function.update_of_ne hne1, Function.update_of_ne hne2]
                  intro hcol; apply hnc; unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol
              · have hnot : hasW3 t = false := Bool.eq_false_iff.mpr htw
                have htno : t ∈ T3_no := List.mem_filter.mpr ⟨ht, by simp [hnot]⟩
                simp only [hasW3, decide_eq_false_iff_not, not_or] at hnot
                rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2.1, Function.update_of_ne hnot.2.2]
                exact hv'T3 t (List.mem_cons_of_mem _ htno)
            · intro p hp
              by_cases hpw' : hasW2 p = true
              · have hp_w : p ∈ T2_w := List.mem_filter.mpr ⟨hp, hpw'⟩
                have hav := hav2 p hp_w
                rcases hT2 p hp with ⟨hkap, _, _⟩
                have hp_ne : p.1 ≠ p.2 := by
                  intro h; rw [h, Finset.pair_eq_singleton] at hkap
                  have := kappa_le_card Γ {p.2}; simp at this; omega
                simp only [hasW2, decide_eq_true_eq] at hpw'
                dsimp only [dropW2] at hav
                split_ifs at hav with h1
                · have hne2 : p.2 ≠ w := h1 ▸ hp_ne.symm
                  rw [h1, Function.update_self, Function.update_of_ne hne2]; exact hav
                · have h2 : p.2 = w := by tauto
                  rw [h2, Function.update_self, Function.update_of_ne h1]
                  exact fun h => hav (propEq_symm h)
              · have hnot : hasW2 p = false := Bool.eq_false_iff.mpr hpw'
                have hpno : p ∈ T2_no := List.mem_filter.mpr ⟨hp, by simp [hnot]⟩
                simp only [hasW2, decide_eq_false_iff_not, not_or] at hnot
                rw [Function.update_of_ne hnot.1, Function.update_of_ne hnot.2]
                exact hv'T2 p (List.mem_append_right _ hpno)
          -- Split into Case 2 (2*d3 + d2 < c) vs Case 3 (2*d3 + d2 ≥ c)
          by_cases hcase2 : 2 * d3 + d2 < c
          · -- Case 2: solve recursively on same S_pal, then pick pstar ∈ S_pal avoiding ≤ 2*d3 + d2 points!
            obtain ⟨v', hv'R, hv'img, hv'span, hv'T3, hv'T2⟩ :=
              ih_M S_pal hSc hKP W' hW'card hW'U3 hW'disj hW'par T3' T2' hT3'_valid hT2'_valid (by omega)
            let forbList : List (Fin 3 → F) :=
              T3_w.map (fun t => v' (dropW3 t).1) ++
              T3_w.map (fun t => v' (dropW3 t).2) ++
              T2_w.map (fun p => v' (dropW2 p))
            have hforb_le : forbList.toFinset.card ≤ 2 * d3 + d2 := by
              calc forbList.toFinset.card ≤ forbList.length := List.toFinset_card_le _
                _ = 2 * d3 + d2 := by simp [forbList]; omega
            have hne_rem : (S_pal \ forbList.toFinset).Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              intro hemp
              have hsub : S_pal ⊆ forbList.toFinset := Finset.sdiff_eq_empty_iff_subset.mp hemp
              have := Finset.card_le_card hsub
              omega
            rcases hne_rem with ⟨pstar, hpstar_mem⟩
            rcases Finset.mem_sdiff.mp hpstar_mem with ⟨hpstar_S, hpstar_notF⟩
            -- Helper: if u ∈ R ∪ S_pal and u ≠ pstar, then ¬ PropEq pstar u!
            have hnot_prop : ∀ x ∈ R_nodes ∪ Γ.sources ∪ W', v' x ∉ forbList → False → True := by tauto
            have havoid_pt : ∀ x ∈ R_nodes ∪ Γ.sources ∪ W', v' x ∈ forbList → ¬ PropEq pstar (v' x) := by
              intro x hx hxf
              have hne : pstar ≠ v' x := fun h => hpstar_notF (List.mem_toFinset.mpr (h ▸ hxf))
              rcases hv'img x hx with ⟨r, hr, heq⟩ | hxS
              · rw [heq]; exact fun h => hKP.RS_disj r hr pstar hpstar_S (propEq_symm h)
              · exact hKP.S_inj pstar hpstar_S (v' x) hxS hne
            exact hfinish v' pstar hpstar_S hv'R hv'img hv'span hv'T3 hv'T2
              (fun t ht => ⟨
                havoid_pt _ (hdrop3_valid t ht).2.2.2.1 (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem ht))),
                havoid_pt _ (hdrop3_valid t ht).2.2.2.2 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ht)))⟩)
              (fun p hp => by
                have hpT2 := (List.mem_filter.mp hp).1
                have hpw' := (List.mem_filter.mp hp).2
                rcases hT2 p hpT2 with ⟨hkap, h1, h2⟩
                have hp_ne : p.1 ≠ p.2 := by
                  intro h; rw [h, Finset.pair_eq_singleton] at hkap
                  have := kappa_le_card Γ {p.2}; simp at this; omega
                have hdrop_in : dropW2 p ∈ R_nodes ∪ Γ.sources ∪ W' := by
                  simp only [hasW2, decide_eq_true_eq] at hpw'
                  dsimp only [dropW2]
                  split_ifs with h1'
                  · exact hmem_W' _ h2 (h1' ▸ hp_ne.symm)
                  · exact hmem_W' _ h1 h1'
                exact havoid_pt _ hdrop_in (List.mem_append_right _ (List.mem_map_of_mem hp)))
          · -- Case 3: 2 * d3 + d2 ≥ c! Since Φ(3) = Φ(4) = 2 < c, we must have c ≥ 5!
            have hc5 : 5 ≤ c := by
              have hDw_le : 2 * d3 + d2 ≤ phiPotential c := by omega
              by_contra hlt5
              have : c = 3 ∨ c = 4 := by omega
              rcases this with rfl | rfl <;> simp [phiPotential] at hDw_le <;> omega
            have hd_ge : (c + 1) / 2 ≤ d3 + d2 := by omega
            have hPhi_c1 : 2 * T3'.length + T2'.length ≤ phiPotential (c - 1) := by
              have hstep := phiPotential_step c (by omega)
              omega
            obtain ⟨pstar, hpstar_S⟩ := Finset.card_pos.mp (by omega : 0 < S_pal.card)
            let S_pal' := S_pal.erase pstar
            have hSc' : S_pal'.card = c - 1 := by rw [Finset.card_erase_of_mem hpstar_S, hSc]
            obtain ⟨v', hv'R, hv'img', hv'span, hv'T3, hv'T2⟩ :=
              ih_c (c - 1) (by omega) (by omega) M S_pal' hSc' (keyProperty_erase hKP pstar)
                W' hW'card hW'U3 hW'disj hW'par T3' T2' hT3'_valid hT2'_valid hPhi_c1
            have hv'img : ∀ x ∈ R_nodes ∪ Γ.sources ∪ W', (∃ y ∈ R_nodes, v' x = v y) ∨ v' x ∈ S_pal :=
              fun x hx => (hv'img' x hx).imp_right Finset.mem_of_mem_erase
            have havoid_all : ∀ x ∈ R_nodes ∪ Γ.sources ∪ W', ¬ PropEq pstar (v' x) := by
              intro x hx
              rcases hv'img' x hx with ⟨r, hr, heq⟩ | hxS'
              · rw [heq]; exact fun h => hKP.RS_disj r hr pstar hpstar_S (propEq_symm h)
              · exact hKP.S_inj pstar hpstar_S (v' x) (Finset.mem_of_mem_erase hxS')
                  (Finset.ne_of_mem_erase hxS').symm
            exact hfinish v' pstar hpstar_S hv'R hv'img hv'span hv'T3 hv'T2
              (fun t ht => ⟨havoid_all _ (hdrop3_valid t ht).2.2.2.1, havoid_all _ (hdrop3_valid t ht).2.2.2.2⟩)
              (fun p hp => by
                have hpT2 := (List.mem_filter.mp hp).1
                have hpw' := (List.mem_filter.mp hp).2
                rcases hT2 p hpT2 with ⟨hkap, h1, h2⟩
                have hp_ne : p.1 ≠ p.2 := by
                  intro h; rw [h, Finset.pair_eq_singleton] at hkap
                  have := kappa_le_card Γ {p.2}; simp at this; omega
                have hdrop_in : dropW2 p ∈ R_nodes ∪ Γ.sources ∪ W' := by
                  simp only [hasW2, decide_eq_true_eq] at hpw'
                  dsimp only [dropW2]
                  split_ifs with h1'
                  · exact hmem_W' _ h2 (h1' ▸ hp_ne.symm)
                  · exact hmem_W' _ h1 h1'
                exact havoid_all _ hdrop_in)

/-- **Lemma 5** (`lem:potential`): If `R ∪ S_pal` satisfies Property (KP) with `c = |S_pal| ≥ 3`
and `Φ(c) ≥ 2N + 4k₂`, then the pre-assignment on `R_nodes` extends to a valid scalar linear
code of `Γ` over `F`. -/
theorem lemma5_potential_coloring {N : ℕ} (Γ : SubtreeDAG N 3) {F : Type*} [Field F]
    (hkap_nonSrc : ∀ i : Fin Γ.n, 3 ≤ i.val → 2 ≤ kappa Γ (Γ.parents i))
    (hkap_sink : ∀ j : Fin N, kappa Γ (Γ.sinkSet j) = 3)
    (p1 p2 : Fin Γ.n → Fin Γ.n)
    (hp1 : ∀ u ∈ Γ.U2, p1 u ∈ Γ.parents u)
    (hp2 : ∀ u ∈ Γ.U2, p2 u ∈ Γ.parents u)
    (v : Fin Γ.n → (Fin 3 → F)) (S_pal : Finset (Fin 3 → F))
    (hv_U2 : ∀ u ∈ Γ.U2, v u ∈ Submodule.span F ({v (p1 u), v (p2 u)} : Set (Fin 3 → F)))
    (hSc : 3 ≤ S_pal.card)
    (hKP : KeyProperty Γ (((Γ.sources ∪ Γ.U3).filter fun p => ∃ u ∈ Γ.U2, p = p1 u ∨ p = p2 u) ∪ Γ.U2) v S_pal)
    (hPhi : 2 * N + 4 * Γ.k2 ≤ phiPotential S_pal.card) :
    ∃ A : ValidSubtreeAssignment Γ F,
      ∀ i ∈ ((Γ.sources ∪ Γ.U3).filter fun p => ∃ u ∈ Γ.U2, p = p1 u ∨ p = p2 u) ∪ Γ.U2,
        A.vec i = v i := by
  classical
  let P_in := (Γ.sources ∪ Γ.U3).filter fun p => ∃ u ∈ Γ.U2, p = p1 u ∨ p = p2 u
  let R_nodes := P_in ∪ Γ.U2
  let W_free := Γ.U3 \ P_in
  -- Every node of Γ lies in R_nodes ∪ Γ.sources ∪ W_free
  have hall : ∀ x : Fin Γ.n, x ∈ R_nodes ∪ Γ.sources ∪ W_free := by
    intro x
    by_cases hx3 : x.val < 3
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩))
    · have hge2 := hkap_nonSrc x (by omega)
      have hle3 := kappa_le_h Γ (Γ.parents x)
      have h23 : kappa Γ (Γ.parents x) = 2 ∨ kappa Γ (Γ.parents x) = 3 := by omega
      rcases h23 with h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩)))
      · have hxU3 : x ∈ Γ.U3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h3⟩
        by_cases hxP : x ∈ P_in
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hxP))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxU3, hxP⟩)
  -- For each x ∈ P_in ∩ U3, pick 3 parents with κ = 3
  let PinU3 := P_in ∩ Γ.U3
  have hpick3 : ∀ x ∈ PinU3, ∃ q1 q2 q3 : Fin Γ.n,
      q1 ∈ Γ.parents x ∧ q2 ∈ Γ.parents x ∧ q3 ∈ Γ.parents x ∧ kappa Γ {q1, q2, q3} = 3 := by
    intro x hx
    have hxU3 := (Finset.mem_inter.mp hx).2
    have hkap := (Finset.mem_filter.mp hxU3).2.2
    obtain ⟨Q, hQsub, hQcard, hQkap⟩ := exists_subset_kappa_eq Γ (le_of_eq hkap.symm)
    rw [Finset.card_eq_three] at hQcard
    rcases hQcard with ⟨q1, q2, q3, _, _, _, rfl⟩
    exact ⟨q1, q2, q3, hQsub (by simp), hQsub (by simp), hQsub (by simp), hQkap⟩
  choose q1 q2 q3 hq1 hq2 hq3 hqkap using hpick3
  -- Build initial T3: N original sinks + virtual 3-sinks for PinU3
  let T3_orig : List (Fin Γ.n × Fin Γ.n × Fin Γ.n) :=
    (List.finRange N).map fun j => (Γ.sinks j 0, Γ.sinks j 1, Γ.sinks j 2)
  let T3_virt : List (Fin Γ.n × Fin Γ.n × Fin Γ.n) :=
    PinU3.attach.toList.map fun x => (q1 x.1 x.2, q2 x.1 x.2, q3 x.1 x.2)
  let T3 := T3_orig ++ T3_virt
  have hPin_le : P_in.card ≤ 2 * Γ.k2 := by
    have hsub : P_in ⊆ Γ.U2.image p1 ∪ Γ.U2.image p2 := by
      intro p hp
      rcases (Finset.mem_filter.mp hp).2 with ⟨u, hu, rfl | rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)
    calc P_in.card ≤ (Γ.U2.image p1 ∪ Γ.U2.image p2).card := Finset.card_le_card hsub
      _ ≤ (Γ.U2.image p1).card + (Γ.U2.image p2).card := Finset.card_union_le _ _
      _ ≤ Γ.U2.card + Γ.U2.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * Γ.k2 := by change Γ.U2.card + Γ.U2.card = 2 * Γ.U2.card; omega
  have hT3_len : T3.length ≤ N + 2 * Γ.k2 := by
    have h1 : T3_orig.length = N := by simp [T3_orig]
    have h2 : T3_virt.length = PinU3.card := by simp [T3_virt]
    have h3 : PinU3.card ≤ P_in.card := Finset.card_le_card Finset.inter_subset_left
    simp only [T3, List.length_append, h1, h2]
    omega
  have hWdisj : Disjoint W_free R_nodes := by
    rw [Finset.disjoint_left]
    intro x hxW hxR
    rcases Finset.mem_sdiff.mp hxW with ⟨hxU3, hxnotP⟩
    rcases Finset.mem_union.mp hxR with hxP | hxU2
    · exact hxnotP hxP
    · have h1 := (Finset.mem_filter.mp hxU3).2.2
      have h2 := (Finset.mem_filter.mp hxU2).2.2
      omega
  obtain ⟨v', hv'R, hv'img, hv'span, hv'T3, _⟩ :=
    potential_induction Γ R_nodes v S_pal.card hSc W_free.card S_pal rfl hKP W_free rfl
      Finset.sdiff_subset hWdisj (fun w _ p _ => hall p) T3 []
      (by
        intro t ht
        rcases List.mem_append.mp ht with ho | hv
        · rcases List.mem_map.mp ho with ⟨j, _, rfl⟩
          refine ⟨?_, hall _, hall _, hall _⟩
          have hset : ({Γ.sinks j 0, Γ.sinks j 1, Γ.sinks j 2} : Finset (Fin Γ.n)) = Γ.sinkSet j := by
            ext x; simp only [SubtreeDAG.sinkSet, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨0, rfl⟩
              · exact ⟨1, rfl⟩
              · exact ⟨2, rfl⟩
            · rintro ⟨k, rfl⟩; fin_cases k <;> simp
          rw [hset]; exact hkap_sink j
        · rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
          exact ⟨hqkap x.1 x.2, hall _, hall _, hall _⟩)
      (by simp)
      (by simp only [List.length_nil, add_zero]; omega)
  refine ⟨⟨v', ?_, ?_, ?_⟩, hv'R⟩
  · intro i
    rcases hv'img i (hall i) with ⟨r, hr, heq⟩ | hiS
    · rw [heq]; exact hKP.R_ne_zero r hr
    · exact hKP.S_ne_zero (v' i) hiS
  · intro i hi
    have hge2 := hkap_nonSrc i hi
    have hle3 := kappa_le_h Γ (Γ.parents i)
    have h23 : kappa Γ (Γ.parents i) = 2 ∨ kappa Γ (Γ.parents i) = 3 := by omega
    rcases h23 with h2 | h3
    · have hiU2 : i ∈ Γ.U2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, h2⟩
      have hiR : i ∈ R_nodes := Finset.mem_union_right _ hiU2
      have hp_in_R : ∀ p, (p = p1 i ∨ p = p2 i) → p ∈ R_nodes := by
        intro p hpeq
        by_cases hpU2 : p ∈ Γ.U2
        · exact Finset.mem_union_right _ hpU2
        · apply Finset.mem_union_left
          refine Finset.mem_filter.mpr ⟨?_, i, hiU2, hpeq⟩
          by_cases hp3 : p.val < 3
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp3⟩)
          · have hg := hkap_nonSrc p (by omega)
            have hl := kappa_le_h Γ (Γ.parents p)
            have hkp : kappa Γ (Γ.parents p) = 3 := by
              by_contra hne3
              have hkp2 : kappa Γ (Γ.parents p) = 2 := by omega
              exact hpU2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hkp2⟩)
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hkp⟩)
      rw [hv'R i hiR]
      refine Submodule.span_mono ?_ (hv_U2 i hiU2)
      rintro _ (rfl | rfl)
      · exact ⟨p1 i, hp1 i hiU2, hv'R (p1 i) (hp_in_R _ (Or.inl rfl))⟩
      · exact ⟨p2 i, hp2 i hiU2, hv'R (p2 i) (hp_in_R _ (Or.inr rfl))⟩
    · have hiU3 : i ∈ Γ.U3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, h3⟩
      by_cases hiP : i ∈ P_in
      · have hiPU : i ∈ PinU3 := Finset.mem_inter.mpr ⟨hiP, hiU3⟩
        have hnc := hv'T3 (q1 i hiPU, q2 i hiPU, q3 i hiPU)
          (List.mem_append_right _ (List.mem_map.mpr ⟨⟨i, hiPU⟩, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩))
        have hli : LinearIndependent F ![v' (q1 i hiPU), v' (q2 i hiPU), v' (q3 i hiPU)] :=
          (linearIndependent_fin3_iff_det_ne_zero _ _ _).mpr hnc
        have htop : Submodule.span F (Set.range ![v' (q1 i hiPU), v' (q2 i hiPU), v' (q3 i hiPU)]) = ⊤ :=
          LinearIndependent.span_eq_top_of_card_eq_finrank hli (by simp [Module.finrank_pi])
        have hmem_top : v' i ∈ Submodule.span F (Set.range ![v' (q1 i hiPU), v' (q2 i hiPU), v' (q3 i hiPU)]) := by
          rw [htop]; trivial
        refine Submodule.span_mono ?_ hmem_top
        rintro _ ⟨k, rfl⟩
        fin_cases k
        · exact ⟨q1 i hiPU, hq1 i hiPU, rfl⟩
        · exact ⟨q2 i hiPU, hq2 i hiPU, rfl⟩
        · exact ⟨q3 i hiPU, hq3 i hiPU, rfl⟩
      · exact hv'span i (Finset.mem_sdiff.mpr ⟨hiU3, hiP⟩)
  · intro j
    have hdet := hv'T3 (Γ.sinks j 0, Γ.sinks j 1, Γ.sinks j 2)
      (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    have hli := (linearIndependent_fin3_iff_det_ne_zero (v' (Γ.sinks j 0)) (v' (Γ.sinks j 1)) (v' (Γ.sinks j 2))).mpr hdet
    have heq : (fun k : Fin 3 => v' (Γ.sinks j k)) = ![v' (Γ.sinks j 0), v' (Γ.sinks j 1), v' (Γ.sinks j 2)] := by
      ext k; fin_cases k <;> rfl
    rw [heq]; exact hli

/-! ### Theorem 1 (`thm:k2`): Min-Cut-Two Parameterized Bound at Rate Three -/

/-- Arithmetic helper: if `t ≥ ⌈√(8N + 16k₂ - 8)⌉`, then `2N + 4k₂ ≤ 2 + ⌊t² / 4⌋`. -/
lemma phi_ge_of_ceil_sqrt (N k2 t : ℕ) (hN : 1 ≤ N)
    (ht : Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8)) ≤ t) :
    2 * N + 4 * k2 ≤ 2 + t ^ 2 / 4 := by
  have harg : (0 : ℝ) ≤ 8 * (N : ℝ) + 16 * (k2 : ℝ) - 8 := by
    have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    linarith
  have hle : Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8) ≤ t :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ht)
  have hsq : 8 * (N : ℝ) + 16 * (k2 : ℝ) - 8 ≤ (t : ℝ) ^ 2 := by
    calc 8 * (N : ℝ) + 16 * (k2 : ℝ) - 8
        = (Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8)) ^ 2 := (Real.sq_sqrt harg).symm
      _ ≤ (t : ℝ) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8)]) hle
  have hsq_nat : 8 * N + 16 * k2 - 8 ≤ t ^ 2 := by
    have h1 : ((8 * N + 16 * k2 : ℕ) : ℝ) ≤ ((t ^ 2 + 8 : ℕ) : ℝ) := by
      push_cast; linarith
    have h2 : 8 * N + 16 * k2 ≤ t ^ 2 + 8 := Nat.cast_le.mp h1
    omega
  omega

/-- **Theorem 1(a)** (`thm:k2`): `k₂ = 0` bound (general `q`, `q ≥ 2 + ⌈√(8N - 8)⌉`, and even `q`). -/
theorem theorem1_k2_zero {N : ℕ} (hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (R : ReducedSubtreeDAGOf 𝒩) (hk0 : R.dag.k2 = 0)
    (F : Type*) [Field F] [Fintype F] :
    (2 * N ≤ 2 + (Fintype.card F - 2) ^ 2 / 4 → IsSolvableOver 𝒩 F) ∧
    (2 + Nat.ceil (Real.sqrt (8 * (N : ℝ) - 8)) ≤ Fintype.card F → IsSolvableOver 𝒩 F) ∧
    (Even (Fintype.card F) → 2 * N ≤ 2 + (Fintype.card F - 1) ^ 2 / 4 → IsSolvableOver 𝒩 F) := by
  classical
  have hU2_empty : R.dag.U2 = ∅ := Finset.card_eq_zero.mp hk0
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpart1 : 2 * N ≤ 2 + (Fintype.card F - 2) ^ 2 / 4 → IsSolvableOver 𝒩 F := by
    intro hphi
    let S_pal : Finset (Fin 3 → F) := Finset.univ.image (conicMap F)
    have hconic_inj : Function.Injective (conicMap F) := fun a b h => by
      by_contra hne; exact conicMap_not_propEq hne (h ▸ propEq_refl _)
    have hSc : S_pal.card = Fintype.card F + 1 := by
      rw [Finset.card_image_of_injective _ hconic_inj, Finset.card_univ, Fintype.card_option]
    have hKP : KeyProperty R.dag (((R.dag.sources ∪ R.dag.U3).filter fun p =>
        ∃ u ∈ R.dag.U2, p = u ∨ p = u) ∪ R.dag.U2) (fun _ => ![1, 0, 0]) S_pal := by
      have hRempty : ((R.dag.sources ∪ R.dag.U3).filter fun p =>
          ∃ u ∈ R.dag.U2, p = u ∨ p = u) ∪ R.dag.U2 = ∅ := by simp [hU2_empty]
      rw [hRempty]
      refine ⟨by simp, ?_, by simp, ?_, by simp, ?_, by simp, by simp, by simp⟩
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩; exact conicMap_ne_zero F t
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨t1, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨t2, _, rfl⟩
        exact conicMap_not_propEq fun h => hpq (congr_arg _ h)
      · intro p hp q hq r hr hpq hpr hqr
        rcases Finset.mem_image.mp hp with ⟨t1, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨t2, _, rfl⟩
        rcases Finset.mem_image.mp hr with ⟨t3, _, rfl⟩
        exact conicMap_noncollinear (fun h => hpq (congr_arg _ h))
          (fun h => hpr (congr_arg _ h)) (fun h => hqr (congr_arg _ h))
    have hPhi_eq : phiPotential S_pal.card = 2 + (Fintype.card F - 2) ^ 2 / 4 := by
      unfold phiPotential; rw [hSc]; simp
    obtain ⟨A, _⟩ := lemma5_potential_coloring R.dag R.nonSource_kappa R.sink_kappa id id
      (by simp [hU2_empty]) (by simp [hU2_empty]) (fun _ => ![1, 0, 0]) S_pal
      (by simp [hU2_empty]) (by omega) hKP (by rw [hPhi_eq, hk0]; omega)
    exact lemma1_part1 R A
  refine ⟨hpart1, ?_, ?_⟩
  · intro hq
    apply hpart1
    have h1 := phi_ge_of_ceil_sqrt N 0 (Fintype.card F - 2) hN (by
      have : (8 * (N : ℝ) + 16 * (0 : ℕ) - 8) = 8 * (N : ℝ) - 8 := by ring
      rw [this]; omega)
    simpa using h1
  · intro heven hphi
    -- Even prime power => char F = 2, so (2 : F) = 0 and hyperoval A_hyp has size q + 2!
    have hchar2 : (2 : F) = 0 := by
      rcases CharP.exists F with ⟨p, hp⟩
      rcases FiniteField.card F p with ⟨n, hp_prime, hcard_eq⟩
      have h2dvd : 2 ∣ p ^ (n : ℕ) := by
        rw [← hcard_eq]; exact even_iff_two_dvd.mp heven
      have hp2 : p = 2 := by
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
        exact (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp this |>.symm
      simpa [hp2] using CharP.cast_eq_zero F p
    let S_pal : Finset (Fin 3 → F) := Finset.univ.image (hyperovalMap F)
    have hhyp_inj : Function.Injective (hyperovalMap F) := fun a b h => by
      by_contra hne; exact hyperovalMap_not_propEq hne (h ▸ propEq_refl _)
    have hSc : S_pal.card = Fintype.card F + 2 := by
      rw [Finset.card_image_of_injective _ hhyp_inj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_option, Fintype.card_unit]
    have hKP : KeyProperty R.dag (((R.dag.sources ∪ R.dag.U3).filter fun p =>
        ∃ u ∈ R.dag.U2, p = u ∨ p = u) ∪ R.dag.U2) (fun _ => ![1, 0, 0]) S_pal := by
      have hRempty : ((R.dag.sources ∪ R.dag.U3).filter fun p =>
          ∃ u ∈ R.dag.U2, p = u ∨ p = u) ∪ R.dag.U2 = ∅ := by simp [hU2_empty]
      rw [hRempty]
      refine ⟨by simp, ?_, by simp, ?_, by simp, ?_, by simp, by simp, by simp⟩
      · intro p hp; rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩; exact hyperovalMap_ne_zero F t
      · intro p hp q hq hpq
        rcases Finset.mem_image.mp hp with ⟨t1, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨t2, _, rfl⟩
        exact hyperovalMap_not_propEq fun h => hpq (congr_arg _ h)
      · intro p hp q hq r hr hpq hpr hqr
        rcases Finset.mem_image.mp hp with ⟨t1, _, rfl⟩
        rcases Finset.mem_image.mp hq with ⟨t2, _, rfl⟩
        rcases Finset.mem_image.mp hr with ⟨t3, _, rfl⟩
        exact hyperovalMap_noncollinear hchar2 (fun h => hpq (congr_arg _ h))
          (fun h => hpr (congr_arg _ h)) (fun h => hqr (congr_arg _ h))
    have hPhi_eq : phiPotential S_pal.card = 2 + (Fintype.card F - 1) ^ 2 / 4 := by
      unfold phiPotential; rw [hSc]
      have : Fintype.card F + 2 - 3 = Fintype.card F - 1 := by omega
      rw [this]
    obtain ⟨A, _⟩ := lemma5_potential_coloring R.dag R.nonSource_kappa R.sink_kappa id id
      (by simp [hU2_empty]) (by simp [hU2_empty]) (fun _ => ![1, 0, 0]) S_pal
      (by simp [hU2_empty]) (by omega) hKP (by rw [hPhi_eq, hk0]; omega)
    exact lemma1_part1 R A

/-- **Theorem 1(b)** (`thm:k2`): `k₂ = 1` bound:
`q ≥ 2 * (3 + ⌈√(8N + 8)⌉) + 1` suffices. -/
theorem theorem1_k2_one {N : ℕ} (hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (R : ReducedSubtreeDAGOf 𝒩) (hk1 : R.dag.k2 = 1)
    (F : Type*) [Field F] [Fintype F]
    (hq : 2 * (3 + Nat.ceil (Real.sqrt (8 * (N : ℝ) + 8))) + 1 ≤ Fintype.card F) :
    IsSolvableOver 𝒩 F := by
  classical
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hk1
  have huU2 : u ∈ R.dag.U2 := hu_eq ▸ Finset.mem_singleton_self u
  have hu_ge3 : 3 ≤ u.val := (Finset.mem_filter.mp huU2).2.1
  have hu_kap2 : kappa R.dag (R.dag.parents u) = 2 := (Finset.mem_filter.mp huU2).2.2
  obtain ⟨P2, hP2sub, hP2card, hP2kap⟩ := exists_subset_kappa_eq R.dag (le_of_eq hu_kap2.symm)
  rw [Finset.card_eq_two] at hP2card
  rcases hP2card with ⟨a, b, hab, rfl⟩
  have ha_par : a ∈ R.dag.parents u := hP2sub (by simp)
  have hb_par : b ∈ R.dag.parents u := hP2sub (by simp)
  have hau : a ≠ u := ne_of_lt (R.dag.parents_lt u a ha_par)
  have hbu : b ≠ u := ne_of_lt (R.dag.parents_lt u b hb_par)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hq3 : 3 ≤ Fintype.card F := by omega
  have hL3 := lemma3_arc_k1 hq3 g hg
  set r := (Fintype.card F - 1) / 2
  let v_a : Fin 3 → F := ![1, 0, 0]
  let v_b : Fin 3 → F := ![0, 0, 1]
  let v_u : Fin 3 → F := ![1, 0, -((g : F) ^ (2 * r))]
  let pal : Fin r → (Fin 3 → F) := fun i => conicPt ((g : F) ^ (i.val + 1))
  let v : Fin R.dag.n → (Fin 3 → F) := fun x =>
    if x = a then v_a else if x = b then v_b else v_u
  let S_pal : Finset (Fin 3 → F) := Finset.univ.image pal
  have hpal_inj : Function.Injective pal := fun i j h => by
    by_contra hne; exact hL3.2.2.2.2.1 i j hne (by change PropEq (pal i) (pal j); rw [h]; exact propEq_refl _)
  have hSc : S_pal.card = r := by rw [Finset.card_image_of_injective _ hpal_inj, Finset.card_fin]
  have hr_ge : 3 + Nat.ceil (Real.sqrt (8 * (N : ℝ) + 8)) ≤ r := by omega
  -- Note R_nodes = {a, b, u}
  let p1 : Fin R.dag.n → Fin R.dag.n := fun _ => a
  let p2 : Fin R.dag.n → Fin R.dag.n := fun _ => b
  have hR_sub : ((R.dag.sources ∪ R.dag.U3).filter fun p => ∃ w ∈ R.dag.U2, p = p1 w ∨ p = p2 w) ∪ R.dag.U2 ⊆ {a, b, u} := by
    intro x hx
    simp only [hu_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, p1, p2] at hx
    rcases hx with ⟨_, _, rfl, rfl | rfl⟩ | rfl <;> simp
  have hv_a : v a = v_a := by simp [v]
  have hv_b : v b = v_b := by simp [v, hab.symm]
  have hv_u : v u = v_u := by simp [v, hau.symm, hbu.symm]
  have hKP : KeyProperty R.dag (((R.dag.sources ∪ R.dag.U3).filter fun p =>
      ∃ w ∈ R.dag.U2, p = p1 w ∨ p = p2 w) ∪ R.dag.U2) v S_pal := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have := hR_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · rw [hv_a]; exact hL3.1.1
      · rw [hv_b]; exact hL3.1.2.1
      · rw [hv_u]; exact hL3.1.2.2.1
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; exact hL3.1.2.2.2 i
    · intro x hx y hy hxy
      have hx' := hR_sub hx; have hy' := hR_sub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      all_goals try (exact absurd rfl hxy)
      · rw [hv_a, hv_b]; exact hL3.2.2.1.1
      · rw [hv_a, hv_u]; exact hL3.2.2.1.2.1
      · rw [hv_b, hv_a]; exact fun h => hL3.2.2.1.1 (propEq_symm h)
      · rw [hv_b, hv_u]; exact hL3.2.2.1.2.2
      · rw [hv_u, hv_a]; exact fun h => hL3.2.2.1.2.1 (propEq_symm h)
      · rw [hv_u, hv_b]; exact fun h => hL3.2.2.1.2.2 (propEq_symm h)
    · intro p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      exact hL3.2.2.2.2.1 i j (fun h => hpq (congr_arg _ h))
    · intro x hx p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      have hx' := hR_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · rw [hv_a]; exact (hL3.2.2.2.1 i).1
      · rw [hv_b]; exact (hL3.2.2.2.1 i).2.1
      · rw [hv_u]; exact (hL3.2.2.2.1 i).2.2
    · intro p hp q hq s hs hpq hps hqs
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      rcases Finset.mem_image.mp hs with ⟨k, _, rfl⟩
      exact hL3.2.2.2.2.2.2.2 i j k (fun h => hpq (congr_arg _ h))
        (fun h => hps (congr_arg _ h)) (fun h => hqs (congr_arg _ h))
    · intro x hx p hp q hq hpq
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨j, _, rfl⟩
      have hij : i ≠ j := fun h => hpq (congr_arg _ h)
      have hx' := hR_sub hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · rw [hv_a]; exact (hL3.2.2.2.2.2.2.1 i j hij).1
      · rw [hv_b]; exact (hL3.2.2.2.2.2.2.1 i j hij).2.1
      · rw [hv_u]; exact (hL3.2.2.2.2.2.2.1 i j hij).2.2
    · intro x hx y hy hxy p hp
      rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
      have hx' := hR_sub hx; have hy' := hR_sub hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx' with rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl
      all_goals try (exact absurd rfl hxy)
      · rw [hv_a, hv_b]; exact (hL3.2.2.2.2.2.1 i).1
      · rw [hv_a, hv_u]; exact (hL3.2.2.2.2.2.1 i).2.1
      · rw [hv_b, hv_a]; intro h; apply (hL3.2.2.2.2.2.1 i).1; unfold Collinear at h ⊢; rw [det3_eq] at h ⊢; linear_combination -h
      · rw [hv_b, hv_u]; exact (hL3.2.2.2.2.2.1 i).2.2
      · rw [hv_u, hv_a]; intro h; apply (hL3.2.2.2.2.2.1 i).2.1; unfold Collinear at h ⊢; rw [det3_eq] at h ⊢; linear_combination -h
      · rw [hv_u, hv_b]; intro h; apply (hL3.2.2.2.2.2.1 i).2.2; unfold Collinear at h ⊢; rw [det3_eq] at h ⊢; linear_combination -h
    · intro x hx y hy z hz hkap
      -- Since R_nodes ⊆ {a, b, u}, any triple in R_nodes is ⊆ {a, b, u} ⊆ parents u ∪ {u}, which has κ = 2 by Lemma 2(1)!
      exfalso
      have hsub : ({x, y, z} : Finset (Fin R.dag.n)) ⊆ R.dag.parents u ∪ {u} := by
        intro w hw
        have hw' : w ∈ ({a, b, u} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl
          · exact hR_sub hx
          · exact hR_sub hy
          · exact hR_sub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with h1 | h2 | h3
        · rw [h1]; exact Finset.mem_union_left _ ha_par
        · rw [h2]; exact Finset.mem_union_left _ hb_par
        · rw [h3]; exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
      have hle := kappa_mono R.dag hsub
      rw [lemma2_part1 R.dag u hu_ge3, hu_kap2] at hle
      omega
  have hPhi : 2 * N + 4 * R.dag.k2 ≤ phiPotential S_pal.card := by
    rw [hk1, hSc]
    have h1 := phi_ge_of_ceil_sqrt N 1 (r - 3) hN (by
      have : (8 * (N : ℝ) + 16 * (1 : ℕ) - 8) = 8 * (N : ℝ) + 8 := by ring
      rw [this]; omega)
    unfold phiPotential; simpa using h1
  obtain ⟨A, _⟩ := lemma5_potential_coloring R.dag R.nonSource_kappa R.sink_kappa p1 p2
    (fun w hw => by rw [hu_eq, Finset.mem_singleton] at hw; subst hw; exact ha_par)
    (fun w hw => by rw [hu_eq, Finset.mem_singleton] at hw; subst hw; exact hb_par)
    v S_pal
    (fun w hw => by
      rw [hu_eq, Finset.mem_singleton] at hw; subst hw
      simp only [p1, p2, hv_u, hv_a, hv_b]
      exact hL3.2.1)
    (by omega) hKP hPhi
  exact lemma1_part1 R A

/-- **Theorem 1(c)** (`thm:k2`): General `k₂ ≥ 1` bound:
`q ≥ (k₂ + 1) * (3 + ⌈√(8N + 16k₂ - 8)⌉) + 5k₂²` suffices. -/
theorem theorem1_k2_general {N : ℕ} (hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (R : ReducedSubtreeDAGOf 𝒩) (hk2 : 1 ≤ R.dag.k2)
    (F : Type*) [Field F] [Fintype F]
    (hq : (R.dag.k2 + 1) * (3 + Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (R.dag.k2 : ℝ) - 8))) +
      5 * R.dag.k2 ^ 2 ≤ Fintype.card F) :
    IsSolvableOver 𝒩 F := by
  classical
  -- For each u ∈ U2, pick two parents p1 u, p2 u with κ({p1 u, p2 u}) = 2
  have hpick2 : ∀ u : Fin R.dag.n, u ∈ R.dag.U2 →
      ∃ a b : Fin R.dag.n, a ∈ R.dag.parents u ∧ b ∈ R.dag.parents u ∧ kappa R.dag {a, b} = 2 := by
    intro u hu
    have hkap := (Finset.mem_filter.mp hu).2.2
    obtain ⟨P2, hP2sub, hP2card, hP2kap⟩ := exists_subset_kappa_eq R.dag (le_of_eq hkap.symm)
    rw [Finset.card_eq_two] at hP2card
    rcases hP2card with ⟨a, b, _, rfl⟩
    exact ⟨a, b, hP2sub (by simp), hP2sub (by simp), hP2kap⟩
  let p1 : Fin R.dag.n → Fin R.dag.n := fun u =>
    if hu : u ∈ R.dag.U2 then (hpick2 u hu).choose else u
  let p2 : Fin R.dag.n → Fin R.dag.n := fun u =>
    if hu : u ∈ R.dag.U2 then (hpick2 u hu).choose_spec.choose else u
  have hp1 : ∀ u ∈ R.dag.U2, p1 u ∈ R.dag.parents u := fun u hu => by
    simp only [p1, hu, ↓reduceDIte]; exact (hpick2 u hu).choose_spec.choose_spec.1
  have hp2 : ∀ u ∈ R.dag.U2, p2 u ∈ R.dag.parents u := fun u hu => by
    simp only [p2, hu, ↓reduceDIte]; exact (hpick2 u hu).choose_spec.choose_spec.2.1
  have hpkap : ∀ u ∈ R.dag.U2, kappa R.dag {p1 u, p2 u} = 2 := fun u hu => by
    simp only [p1, p2, hu, ↓reduceDIte]; exact (hpick2 u hu).choose_spec.choose_spec.2.2
  have hall_dom : ∀ x : Fin R.dag.n, x ∈ R.dag.sources ∪ R.dag.U2 ∪ R.dag.U3 := by
    intro x
    by_cases hx3 : x.val < 3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3⟩))
    · have hge2 := R.nonSource_kappa x (by omega)
      have hle3 := kappa_le_h R.dag (R.dag.parents x)
      have h23 : kappa R.dag (R.dag.parents x) = 2 ∨ kappa R.dag (R.dag.parents x) = 3 := by omega
      rcases h23 with h2 | h3
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h3⟩)
  obtain ⟨v, S_pal, hv_span, hSpal_card, hKP, _⟩ :=
    lemma4_palette_general (F := F) R.dag hk2 (by omega) p1 p2 hp1 hp2 hpkap (fun u _ => ⟨hall_dom _, hall_dom _⟩)
  set c0 := 3 + Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (R.dag.k2 : ℝ) - 8))
  have hc0_le : c0 ≤ S_pal.card := by
    have h1 : (R.dag.k2 + 1) * c0 ≤ (R.dag.k2 + 1) * S_pal.card := by
      have h2 : 3 * R.dag.k2 ^ 2 + R.dag.k2 ≤ 5 * R.dag.k2 ^ 2 := by nlinarith
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hPhi : 2 * N + 4 * R.dag.k2 ≤ phiPotential S_pal.card := by
    unfold phiPotential
    exact phi_ge_of_ceil_sqrt N R.dag.k2 (S_pal.card - 3) hN (by omega)
  obtain ⟨A, _⟩ := lemma5_potential_coloring R.dag R.nonSource_kappa R.sink_kappa p1 p2
    hp1 hp2 v S_pal hv_span (by omega) hKP hPhi
  exact lemma1_part1 R A

/-! ### Corollary 1 (`cor:k2`): Necessary Growth of `k₂` via Bertrand's Postulate -/

/-- **Corollary 1** (`cor:k2`): Let `𝒩` be a rate-3 multicast network with `N ≥ 1` sinks,
`q(𝒩) ≥ 3`, and a reduced subtree DAG achieving `k₂ = k₂(𝒩)`.
- If `k₂ = 0`, then `q(𝒩) ≤ 2 * (1 + ⌈√(8N - 8)⌉)`.
- If `k₂ ≥ 1`, then `k₂ ≥ min(q(𝒩) / (24 √N), √(q(𝒩) / 84))`. -/
theorem corollary1_k2_growth_of_count {N : ℕ} (hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (R : ReducedSubtreeDAGOf 𝒩) (count : ℕ) (hRmin : R.dag.k2 = count)
    (hq3 : 3 ≤ qMinNet 𝒩) :
    (count = 0 → qMinNet 𝒩 ≤ 2 * (1 + Nat.ceil (Real.sqrt (8 * (N : ℝ) - 8)))) ∧
    (1 ≤ count →
      min ((qMinNet 𝒩 : ℝ) / (24 * Real.sqrt N)) (Real.sqrt ((qMinNet 𝒩 : ℝ) / 84)) ≤
        (count : ℝ)) := by
  -- Bertrand's postulate: pick a prime p with q(𝒩)/2 ≤ p < q(𝒩)
  set m := qMinNet 𝒩 with hm_def
  set n := (m - 1) / 2 with hn_def
  have hn1 : 1 ≤ n := by omega
  obtain ⟨p, hp_prime, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hp_lt_m : p < m := by omega
  have hm_le_2p : m ≤ 2 * p := by omega
  -- Since p < qMinNet 𝒩, 𝒩 is NOT solvable over ZMod p!
  haveI : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hnot_solv : ¬ IsSolvableOver 𝒩 (ZMod p) := by
    intro hsolv
    have hmem : p ∈ { q : ℕ | IsSolvableOverFieldSize 𝒩 q } :=
      ⟨ZMod p, inferInstance, inferInstance, ZMod.card p, hsolv⟩
    have hle : m ≤ p := Nat.sInf_le hmem
    omega
  constructor
  · intro hk0
    have hlt_bound : p < 2 + Nat.ceil (Real.sqrt (8 * (N : ℝ) - 8)) := by
      by_contra hge
      push_neg at hge
      have hsolv := (theorem1_k2_zero hN 𝒩 R (hRmin.trans hk0) (ZMod p)).2.1 (by rw [ZMod.card p]; exact hge)
      exact hnot_solv hsolv
    omega
  · intro hk1
    set k2 := count with hk2_def
    have hlt_bound : p < (k2 + 1) * (3 + Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8))) + 5 * k2 ^ 2 := by
      by_contra hge
      push_neg at hge
      have hsolv := theorem1_k2_general hN 𝒩 R (by omega) (ZMod p) (by rw [ZMod.card p, hRmin]; exact hge)
      exact hnot_solv hsolv
    -- Bound ⌈√(8N + 16k₂ - 8)⌉ ≤ 3√N + 4k₂ + 1
    have hceil_le : (Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8)) : ℝ) ≤
        3 * Real.sqrt N + 4 * k2 + 1 := by
      have hsqrt_le : Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8) ≤ 3 * Real.sqrt N + 4 * k2 := by
        have hrhs : (0 : ℝ) ≤ 3 * Real.sqrt N + 4 * k2 := by positivity
        rw [Real.sqrt_le_left hrhs]
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hk0' : (1 : ℝ) ≤ k2 := Nat.one_le_cast.mpr hk1
        have hsqN : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN0
        nlinarith [Real.sqrt_nonneg N]
      have hceil_lt : (Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8)) : ℝ) <
          Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8) + 1 :=
        Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
      linarith
    have hp_real : (p : ℝ) <
        ((k2 : ℝ) + 1) * (3 + (Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (k2 : ℝ) - 8)) : ℝ)) +
          5 * (k2 : ℝ) ^ 2 := by
      exact_mod_cast hlt_bound
    have hm_real : (m : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hm_le_2p
    have hk1_real : (1 : ℝ) ≤ k2 := Nat.one_le_cast.mpr hk1
    have hsqrtN_nn : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg N
    -- Algebra: (k₂ + 1) * (4 + 3√N + 4k₂) + 5k₂² ≤ 6k₂√N + 21k₂²
    have hrhs_le : ((k2 : ℝ) + 1) * (3 + (3 * Real.sqrt N + 4 * k2 + 1)) + 5 * (k2 : ℝ) ^ 2 ≤
        6 * k2 * Real.sqrt N + 21 * (k2 : ℝ) ^ 2 := by
      nlinarith
    have hm_lt : (m : ℝ) < 12 * k2 * Real.sqrt N + 42 * (k2 : ℝ) ^ 2 := by nlinarith
    -- Either 12*k₂*√N > m/2 or 42*k₂² > m/2
    by_cases h1 : (m : ℝ) / 2 < 12 * k2 * Real.sqrt N
    · refine le_trans (min_le_left _ _) ?_
      have hNpos : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < N))
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 24 * Real.sqrt N)]
      linarith
    · refine le_trans (min_le_right _ _) ?_
      have h2 : (m : ℝ) / 2 < 42 * (k2 : ℝ) ^ 2 := by linarith
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 84)]
      linarith

theorem corollary1_k2_growth {N : ℕ} (hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (R : ReducedSubtreeDAGOf 𝒩) (hRmin : R.dag.k2 = k2Net 𝒩) (hq3 : 3 ≤ qMinNet 𝒩) :
    (k2Net 𝒩 = 0 → qMinNet 𝒩 ≤ 2 * (1 + Nat.ceil (Real.sqrt (8 * (N : ℝ) - 8)))) ∧
    (1 ≤ k2Net 𝒩 →
      min ((qMinNet 𝒩 : ℝ) / (24 * Real.sqrt N)) (Real.sqrt ((qMinNet 𝒩 : ℝ) / 84)) ≤
        (k2Net 𝒩 : ℝ)) :=
  corollary1_k2_growth_of_count hN 𝒩 R _ hRmin hq3

/-- Theorem 1 for the attained minimum over reduced subtree representations. -/
theorem theorem1_minimal_subtree_bounds {N : ℕ} (hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (hsink : ∀ j, 𝒩.sinks j ≠ 𝒩.source) (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    let k := k2NetOfPaths 𝒩 hsink
    (k = 0 →
      (2 * N ≤ 2 + (q - 2) ^ 2 / 4 → IsSolvableOver 𝒩 F) ∧
      (2 + Nat.ceil (Real.sqrt (8 * (N : ℝ) - 8)) ≤ q → IsSolvableOver 𝒩 F) ∧
      (Even q → 2 * N ≤ 2 + (q - 1) ^ 2 / 4 → IsSolvableOver 𝒩 F)) ∧
    (k = 1 → 2 * (3 + Nat.ceil (Real.sqrt (8 * (N : ℝ) + 8))) + 1 ≤ q →
      IsSolvableOver 𝒩 F) ∧
    (1 ≤ k → (k + 1) * (3 + Nat.ceil (Real.sqrt (8 * (N : ℝ) + 16 * (k : ℝ) - 8))) +
      5 * k ^ 2 ≤ q → IsSolvableOver 𝒩 F) := by
  obtain ⟨P, hR⟩ := exists_path_subtree_minimizer 𝒩 hsink
  let R := (rawSubtreeDAGOfPaths (by decide) 𝒩 hsink P).reduce
  change R.dag.k2 = k2NetOfPaths 𝒩 hsink at hR
  dsimp only
  rw [← hR]
  exact ⟨fun hk => theorem1_k2_zero hN 𝒩 R hk F,
    fun hk => theorem1_k2_one hN 𝒩 R hk F, fun hk => theorem1_k2_general hN 𝒩 R hk F⟩

/-- Corollary 1 without a supplied minimizing subtree representation. -/
theorem corollary1_minimal_k2_growth {N : ℕ} (hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (hsink : ∀ j, 𝒩.sinks j ≠ 𝒩.source) (hq3 : 3 ≤ qMinNet 𝒩) :
    (k2NetOfPaths 𝒩 hsink = 0 → qMinNet 𝒩 ≤ 2 * (1 + Nat.ceil (Real.sqrt (8 * (N : ℝ) - 8)))) ∧
    (1 ≤ k2NetOfPaths 𝒩 hsink →
      min ((qMinNet 𝒩 : ℝ) / (24 * Real.sqrt N)) (Real.sqrt ((qMinNet 𝒩 : ℝ) / 84)) ≤
        (k2NetOfPaths 𝒩 hsink : ℝ)) := by
  obtain ⟨P, hR⟩ := exists_path_subtree_minimizer 𝒩 hsink
  let R := (rawSubtreeDAGOfPaths (by decide) 𝒩 hsink P).reduce
  change R.dag.k2 = k2NetOfPaths 𝒩 hsink at hR
  exact corollary1_k2_growth_of_count hN 𝒩 R _ hR hq3

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
