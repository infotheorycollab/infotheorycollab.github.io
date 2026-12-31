import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import InfoTheory.PaperProofs.QuantumMdsLengthGeometryBoundsSupport.TernaryOvoids

/-!
# Section IV (Part 2): Two-Dichotomy 10-Vertex Lemma and 11-Vertex `P(9)` Obstruction

Formalizes Lemma 4 (`lem:p9_tensor`) of `paper/quantum-mds-length-geometry-bounds/main.tex`:
- **Self-complementarity of `P(9)` (`paley9_self_complementary`)**: `-P(9) ≅ P(9)` via
  `(x₁, x₂) ↦ (x₁ + x₂, x₁ - x₂)`.
- **Lemma 4(a) (`ten_vertex_paley_dichotomy`)**: For any symmetric `{+1, -1}`-valued 3-tensor `T`
  on `Fin 10` whose every 1-link is isomorphic to `P(9)`, the 4-subset type counts
  `(N₄, N₃, N₂, N₁, N₀)` equal either `(15, 0, 180, 0, 15)` (Case 1, `T` is a 2-graph)
  or `(0, 60, 90, 60, 0)` (Case 2).
- **Lemma 4(b) (`eleven_vertex_paley_obstruction`, `four_tensor_two_graph_constant`)**:
  No symmetric `{+1, -1}`-valued 4-tensor on `Fin 11` has every 2-link isomorphic to `P(9)`.
  More generally, for every `N ≥ 5`, any symmetric `{+1, -1}`-valued 4-tensor on `Fin N` whose
  every 1-link is a 2-graph is constant.
-/

namespace InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds

open scoped BigOperators

/-- Self-complementarity of `P(9) = K₃ □ K₃`: `(x₁, x₂) ↦ (x₁ + x₂, x₁ - x₂)` is a bijection
on `F3 × F3` satisfying `paley9 (e x) (e y) = -paley9 x y`. -/
theorem paley9_self_complementary :
    ∃ e : (F3 × F3) ≃ (F3 × F3), ∀ x y : F3 × F3, paley9 (e x) (e y) = -paley9 x y := by
  let e : (F3 × F3) ≃ (F3 × F3) :=
    { toFun := fun p => (p.1 + p.2, p.1 - p.2)
      invFun := fun p => (2 * (p.1 + p.2), 2 * (p.1 - p.2))
      left_inv := by
        have h : ∀ p : F3 × F3, (2 * ((p.1 + p.2) + (p.1 - p.2)), 2 * ((p.1 + p.2) - (p.1 - p.2))) = p := by decide
        exact h
      right_inv := by
        have h : ∀ p : F3 × F3, (2 * (p.1 + p.2) + 2 * (p.1 - p.2), 2 * (p.1 + p.2) - 2 * (p.1 - p.2)) = p := by decide
        exact h }
  refine ⟨e, ?_⟩
  have h : ∀ x y : F3 × F3, paley9 (x.1 + x.2, x.1 - x.2) (y.1 + y.2, y.1 - y.2) = -paley9 x y := by decide
  exact h

/-- Triangle counts of `paley9` on `F3 × F3`: for each `k ∈ {0, 1, 2, 3}`, the number of
3-subsets `{x, y, z}` of `F3 × F3` with exactly `k` pairs having `paley9 = 1` is:
`k = 3 → 6`, `k = 2 → 36`, `k = 1 → 36`, `k = 0 → 6`. -/
lemma paley9_triangle_counts (k : ℕ) :
    ((Finset.univ.powersetCard 3).filter (fun S : Finset (F3 × F3) =>
      ((S.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ paley9 x y = 1)).card = k)).card =
    match k with
    | 3 => 6
    | 2 => 36
    | 1 => 36
    | 0 => 6
    | _ => 0 := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | n + 4 =>
    apply Finset.card_eq_zero.mpr
    rw [Finset.filter_eq_empty_iff]
    intro S hS hcard
    have hS3 : S.card = 3 := (Finset.mem_powersetCard.mp hS).2
    have hle : ((S.powersetCard 2).filter (fun e => ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ paley9 x y = 1)).card ≤ (S.powersetCard 2).card :=
      Finset.card_filter_le _ _
    rw [Finset.card_powersetCard, hS3] at hle
    have hch : Nat.choose 3 2 = 3 := by decide
    rw [hch] at hle
    omega

/-- A symmetric `{+1, -1}`-valued 3-tensor on `Finset α` of cardinality 3. -/
structure Sym3Tensor (α : Type*) [DecidableEq α] where
  val : Finset α → F3
  pm : ∀ E : Finset α, E.card = 3 → val E = 1 ∨ val E = -1

/-- The 1-link of a 3-tensor `T` at vertex `v`: on distinct `x, y ≠ v`, `G_v(x, y) = T({v, x, y})`. -/
def Sym3Tensor.link {α : Type*} [DecidableEq α] (T : Sym3Tensor α) (v : α)
    (x y : {u : α // u ≠ v}) : F3 :=
  if x = y then 0 else T.val {v, x.1, y.1}

/-- A 3-tensor `T` on `Fin 10` has all 1-links isomorphic to `P(9)`. -/
def Sym3Tensor.AllLinksPaley9 (T : Sym3Tensor (Fin 10)) : Prop :=
  ∀ v : Fin 10, ∃ e : {u : Fin 10 // u ≠ v} ≃ F3 × F3,
    ∀ x y : {u : Fin 10 // u ≠ v}, T.link v x y = paley9 (e x) (e y)

/-- Number of 4-subsets `Q` of `Fin 10` having exactly `k` 3-subsets with `T = 1`. -/
def Sym3Tensor.Ncount (T : Sym3Tensor (Fin 10)) (k : ℕ) : ℕ :=
  ((Finset.univ.powersetCard 4).filter (fun Q : Finset (Fin 10) =>
    ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card = k)).card

/-- A 3-tensor `T` is a 2-graph if `∏_{E ∈ Q.powersetCard 3} T E = 1` for every 4-subset `Q`. -/
def Sym3Tensor.IsTwoGraph {α : Type*} [DecidableEq α] (T : Sym3Tensor α) : Prop :=
  ∀ Q : Finset α, Q.card = 4 → ∏ E ∈ Q.powersetCard 3, T.val E = 1

/-- Double-counting equations Eq. (14) for any 3-tensor on `Fin 10` whose 1-links are `P(9)`:
`4 N₄ + N₃ = 60`, `3 N₃ + 2 N₂ = 360`, `2 N₂ + 3 N₁ = 360`, `N₁ + 4 N₀ = 60`. -/
lemma ten_vertex_double_count (T : Sym3Tensor (Fin 10)) (hP : T.AllLinksPaley9) :
    4 * T.Ncount 4 + T.Ncount 3 = 60 ∧
    3 * T.Ncount 3 + 2 * T.Ncount 2 = 360 ∧
    2 * T.Ncount 2 + 3 * T.Ncount 1 = 360 ∧
    T.Ncount 1 + 4 * T.Ncount 0 = 60 := by
  -- For each m ∈ {0, 1, 2, 3}, count pairs (v, Q) with v ∈ Q, |Q| = 4, and Q \ {v} having m +1-edges in G_v
  have hcount : ∀ m : ℕ, m ≤ 3 →
      ∑ Q ∈ Finset.univ.powersetCard 4,
        (Q.filter (fun v => ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m)).card =
      10 * (match m with | 3 => 6 | 2 => 36 | 1 => 36 | 0 => 6 | _ => 0) := by
    intro m hm
    -- Swap sum over Q and v: ∑_v #{Q ∋ v : ...} = ∑_v #{S ⊆ [10]\{v} of size 3 : ...}
    have hswap : ∑ Q ∈ Finset.univ.powersetCard 4,
        (Q.filter (fun v => ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m)).card =
        ∑ v : Fin 10,
          (((Finset.univ.powersetCard 4).filter (fun Q => v ∈ Q ∧
            ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m))).card := by
      calc ∑ Q ∈ Finset.univ.powersetCard 4,
            (Q.filter (fun v => ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m)).card
          = ∑ Q ∈ Finset.univ.powersetCard 4, ∑ v : Fin 10,
              if v ∈ Q ∧ ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m then 1 else 0 := by
            refine Finset.sum_congr rfl fun Q _ => ?_
            rw [Finset.card_filter]
            have hf : (Finset.univ : Finset (Fin 10)).filter (fun v => v ∈ Q) = Q := by ext x; simp
            rw [← hf, Finset.sum_filter]
            refine Finset.sum_congr rfl fun v _ => by by_cases hv : v ∈ Q <;> simp [hv]
        _ = ∑ v : Fin 10, ∑ Q ∈ Finset.univ.powersetCard 4,
              if v ∈ Q ∧ ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m then 1 else 0 :=
            Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_filter]
    rw [hswap]
    have hper_v : ∀ v : Fin 10,
        ((Finset.univ.powersetCard 4).filter (fun Q => v ∈ Q ∧
          ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m)).card =
        (match m with | 3 => 6 | 2 => 36 | 1 => 36 | 0 => 6 | _ => 0) := by
      intro v
      obtain ⟨e, he⟩ := hP v
      rw [← paley9_triangle_counts m]
      -- Bijection Q ↦ (Q.erase v).attach.image (e ∘ subtype)
      refine Finset.card_bij
        (fun Q hQ => ((Q.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩)))
        ?_ ?_ ?_
      · intro Q hQ
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
        obtain ⟨⟨_, hQ4⟩, hvQ, hcnt⟩ := hQ
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hS_card : ((Q.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩)).card = 3 := by
          have hinj : Function.Injective (fun x : {y // y ∈ Q.erase v} => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) :=
            fun a b hab => Subtype.ext (congr_arg (fun y : {u : Fin 10 // u ≠ v} => y.1) (e.injective hab))
          rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_erase_of_mem hvQ, hQ4]
        refine ⟨⟨Finset.subset_univ _, hS_card⟩, ?_⟩
        rw [← hcnt]
        -- Bijection between 2-subsets of image with paley9 = 1 and 3-subsets E ⊆ Q with v ∈ E and T E = 1
        refine Finset.card_bij
          (fun pair hpair => insert v (pair.image (fun p => (e.symm p).1)))
          ?_ ?_ ?_
        · intro pair hpair
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hpair
          obtain ⟨⟨hsub, hp2⟩, x, hxp, y, hyp, hxy, hpal⟩ := hpair
          have hpair_eq : pair = {x, y} := by
            apply (Finset.eq_of_subset_of_card_le _ (by rw [hp2, Finset.card_pair hxy])).symm
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          have hx_in : (e.symm x).1 ∈ Q.erase v := by
            have := hsub hxp
            rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
            have : e.symm x = ⟨a.1, Finset.ne_of_mem_erase a.2⟩ := by rw [← ha, Equiv.symm_apply_apply]
            rw [this]; exact a.2
          have hy_in : (e.symm y).1 ∈ Q.erase v := by
            have := hsub hyp
            rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
            have : e.symm y = ⟨a.1, Finset.ne_of_mem_erase a.2⟩ := by rw [← ha, Equiv.symm_apply_apply]
            rw [this]; exact a.2
          have himg_eq : insert v (pair.image (fun p => (e.symm p).1)) = {v, (e.symm x).1, (e.symm y).1} := by
            rw [hpair_eq, Finset.image_insert, Finset.image_singleton]
          rw [Finset.mem_filter, Finset.mem_powersetCard, himg_eq]
          have hne_xy : (e.symm x).1 ≠ (e.symm y).1 := fun h => hxy (e.symm.injective (Subtype.ext h))
          have hvx : v ≠ (e.symm x).1 := (e.symm x).2.symm
          have hvy : v ≠ (e.symm y).1 := (e.symm y).2.symm
          refine ⟨⟨?_, ?_⟩, Finset.mem_insert_self v _, ?_⟩
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact hvQ
            · exact Finset.mem_of_mem_erase hx_in
            · exact Finset.mem_of_mem_erase hy_in
          · rw [Finset.card_insert_of_notMem (by simp [hvx, hvy]), Finset.card_pair hne_xy]
          · have hlink := he (e.symm x) (e.symm y)
            simp only [Sym3Tensor.link, Equiv.apply_symm_apply, hpal,
              show e.symm x ≠ e.symm y from fun h => hxy (e.symm.injective h), ↓reduceIte] at hlink
            exact hlink
        · intro p₁ hp₁ p₂ hp₂ heq
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hp₁ hp₂
          have hv_not : ∀ p : Finset (F3 × F3), v ∉ p.image (fun q => (e.symm q).1) := by
            intro p hmem
            rcases Finset.mem_image.mp hmem with ⟨q, _, hq⟩
            exact (e.symm q).2 hq
          have himg_eq : p₁.image (fun q => (e.symm q).1) = p₂.image (fun q => (e.symm q).1) := by
            have := congr_arg (fun s => s.erase v) heq
            rwa [Finset.erase_insert (hv_not p₁), Finset.erase_insert (hv_not p₂)] at this
          ext q
          constructor
          · intro hq
            have : (e.symm q).1 ∈ p₂.image (fun q => (e.symm q).1) := by
              rw [← himg_eq]; exact Finset.mem_image_of_mem _ hq
            rcases Finset.mem_image.mp this with ⟨q', hq', heq'⟩
            have : q' = q := e.symm.injective (Subtype.ext heq')
            rwa [← this]
          · intro hq
            have : (e.symm q).1 ∈ p₁.image (fun q => (e.symm q).1) := by
              rw [himg_eq]; exact Finset.mem_image_of_mem _ hq
            rcases Finset.mem_image.mp this with ⟨q', hq', heq'⟩
            have : q' = q := e.symm.injective (Subtype.ext heq')
            rwa [← this]
        · intro E hE
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
          obtain ⟨⟨hEQ, hE3⟩, hvE, hTE1⟩ := hE
          let pair : Finset (F3 × F3) := (E.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩)
          have hp2 : pair.card = 2 := by
            have hinj : Function.Injective (fun x : {y // y ∈ E.erase v} => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) :=
              fun a b hab => Subtype.ext (congr_arg (fun y : {u : Fin 10 // u ≠ v} => y.1) (e.injective hab))
            rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_erase_of_mem hvE, hE3]
          obtain ⟨x, y, hxy, hpair_xy⟩ := Finset.card_eq_two.mp hp2
          refine ⟨pair, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨?_, hp2⟩, x, by rw [hpair_xy]; simp, y, by rw [hpair_xy]; simp, hxy, ?_⟩
            · intro z hz
              rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
              exact Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase a.2, hEQ (Finset.mem_of_mem_erase a.2)⟩⟩,
                Finset.mem_attach _ _, rfl⟩
            · have hx_in : (e.symm x).1 ∈ E.erase v := by
                have : x ∈ pair := by rw [hpair_xy]; simp
                rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
                have : e.symm x = ⟨a.1, Finset.ne_of_mem_erase a.2⟩ := by rw [← ha, Equiv.symm_apply_apply]
                rw [this]; exact a.2
              have hy_in : (e.symm y).1 ∈ E.erase v := by
                have : y ∈ pair := by rw [hpair_xy]; simp
                rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
                have : e.symm y = ⟨a.1, Finset.ne_of_mem_erase a.2⟩ := by rw [← ha, Equiv.symm_apply_apply]
                rw [this]; exact a.2
              have hE_eq : E = {v, (e.symm x).1, (e.symm y).1} := by
                have hne_xy : (e.symm x).1 ≠ (e.symm y).1 := fun h => hxy (e.symm.injective (Subtype.ext h))
                have hvx : v ≠ (e.symm x).1 := (e.symm x).2.symm
                have hvy : v ≠ (e.symm y).1 := (e.symm y).2.symm
                apply (Finset.eq_of_subset_of_card_le _ (by
                  rw [hE3, Finset.card_insert_of_notMem (by simp [hvx, hvy]), Finset.card_pair hne_xy])).symm
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact hvE
                · exact Finset.mem_of_mem_erase hx_in
                · exact Finset.mem_of_mem_erase hy_in
              have hlink := he (e.symm x) (e.symm y)
              simp only [Sym3Tensor.link, Equiv.apply_symm_apply,
                show e.symm x ≠ e.symm y from fun h => hxy (e.symm.injective h), ↓reduceIte] at hlink
              rw [← hlink, ← hE_eq, hTE1]
          · ext z
            simp only [pair, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
              Subtype.exists]
            constructor
            · rintro (hz | ⟨p, ⟨w, hw, rfl⟩, hzp⟩)
              · rw [hz]; exact hvE
              · simp only [Equiv.symm_apply_apply] at hzp
                rw [← hzp]; exact Finset.mem_of_mem_erase hw
            · intro hz
              by_cases hzv : z = v
              · exact Or.inl hzv
              · right; exact ⟨e ⟨z, hzv⟩, ⟨z, Finset.mem_erase.mpr ⟨hzv, hz⟩, rfl⟩, by simp⟩
      · intro Q₁ hQ₁ Q₂ hQ₂ heq
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ₁ hQ₂
        ext z
        by_cases hzv : z = v
        · subst hzv; simp [hQ₁.2.1, hQ₂.2.1]
        · constructor
          · intro hz1
            have : e ⟨z, hzv⟩ ∈ (Q₂.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := by
              rw [← heq]
              exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzv, hz1⟩⟩, Finset.mem_attach _ _, rfl⟩
            rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
            have hza : a.1 = z := congr_arg Subtype.val (e.injective ha)
            exact hza ▸ Finset.mem_of_mem_erase a.2
          · intro hz2
            have : e ⟨z, hzv⟩ ∈ (Q₁.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := by
              rw [heq]
              exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzv, hz2⟩⟩, Finset.mem_attach _ _, rfl⟩
            rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
            have hza : a.1 = z := congr_arg Subtype.val (e.injective ha)
            exact hza ▸ Finset.mem_of_mem_erase a.2
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        obtain ⟨⟨_, hS3⟩, hScnt⟩ := hS
        let Q : Finset (Fin 10) := insert v (S.image (fun p => (e.symm p).1))
        have hv_not : v ∉ S.image (fun p => (e.symm p).1) := by
          intro hmem; rcases Finset.mem_image.mp hmem with ⟨p, _, hp⟩; exact (e.symm p).2 hp
        have hQ4 : Q.card = 4 := by
          rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ (fun a b h => e.symm.injective (Subtype.ext h)), hS3]
        have himg_S : (Q.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) = S := by
          ext p
          simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨w, hw, rfl⟩
            have hwne : w ≠ v := Finset.ne_of_mem_erase hw
            have hw' : w ∈ S.image (fun p => (e.symm p).1) := by rwa [Finset.erase_insert hv_not] at hw
            rcases Finset.mem_image.mp hw' with ⟨q, hq, hqw⟩
            have : (⟨w, hwne⟩ : {u : Fin 10 // u ≠ v}) = e.symm q := Subtype.ext hqw.symm
            rw [this, Equiv.apply_symm_apply]; exact hq
          · intro hp
            refine ⟨(e.symm p).1, ?_, by simp⟩
            rw [Finset.erase_insert hv_not]; exact Finset.mem_image_of_mem _ hp
        refine ⟨Q, ?_, himg_S⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, hQ4⟩, Finset.mem_insert_self v _, ?_⟩
        rw [← hScnt]
        -- Reverse bijection (same as above)
        refine Finset.card_bij
          (fun E hE => (E.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩))
          ?_ ?_ ?_
        · intro E hE
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
          obtain ⟨⟨hEQ, hE3⟩, hvE, hTE1⟩ := hE
          have hp2 : ((E.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩)).card = 2 := by
            have hinj : Function.Injective (fun x : {y // y ∈ E.erase v} => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) :=
              fun a b hab => Subtype.ext (congr_arg (fun y : {u : Fin 10 // u ≠ v} => y.1) (e.injective hab))
            rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_erase_of_mem hvE, hE3]
          obtain ⟨x, y, hxy, hpair_xy⟩ := Finset.card_eq_two.mp hp2
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨?_, hp2⟩, x, by rw [hpair_xy]; simp, y, by rw [hpair_xy]; simp, hxy, ?_⟩
          · intro z hz
            rw [← himg_S]
            rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
            exact Finset.mem_image.mpr ⟨⟨a.1, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase a.2, hEQ (Finset.mem_of_mem_erase a.2)⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · have hx_in : (e.symm x).1 ∈ E.erase v := by
              have : x ∈ (E.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := by rw [hpair_xy]; simp
              rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
              have : e.symm x = ⟨a.1, Finset.ne_of_mem_erase a.2⟩ := by rw [← ha, Equiv.symm_apply_apply]
              rw [this]; exact a.2
            have hy_in : (e.symm y).1 ∈ E.erase v := by
              have : y ∈ (E.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := by rw [hpair_xy]; simp
              rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
              have : e.symm y = ⟨a.1, Finset.ne_of_mem_erase a.2⟩ := by rw [← ha, Equiv.symm_apply_apply]
              rw [this]; exact a.2
            have hE_eq : E = {v, (e.symm x).1, (e.symm y).1} := by
              have hne_xy : (e.symm x).1 ≠ (e.symm y).1 := fun h => hxy (e.symm.injective (Subtype.ext h))
              have hvx : v ≠ (e.symm x).1 := (e.symm x).2.symm
              have hvy : v ≠ (e.symm y).1 := (e.symm y).2.symm
              apply (Finset.eq_of_subset_of_card_le _ (by
                rw [hE3, Finset.card_insert_of_notMem (by simp [hvx, hvy]), Finset.card_pair hne_xy])).symm
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hvE
              · exact Finset.mem_of_mem_erase hx_in
              · exact Finset.mem_of_mem_erase hy_in
            have hlink := he (e.symm x) (e.symm y)
            simp only [Sym3Tensor.link, Equiv.apply_symm_apply,
              show e.symm x ≠ e.symm y from fun h => hxy (e.symm.injective h), ↓reduceIte] at hlink
            rw [← hlink, ← hE_eq, hTE1]
        · intro E₁ hE₁ E₂ hE₂ heq
          rw [Finset.mem_filter] at hE₁ hE₂
          ext z
          by_cases hzv : z = v
          · subst hzv; simp [hE₁.2.1, hE₂.2.1]
          · constructor
            · intro hz1
              have : e ⟨z, hzv⟩ ∈ (E₂.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := by
                rw [← heq]; exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzv, hz1⟩⟩, Finset.mem_attach _ _, rfl⟩
              rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
              have hza : a.1 = z := congr_arg Subtype.val (e.injective ha)
              exact hza ▸ Finset.mem_of_mem_erase a.2
            · intro hz2
              have : e ⟨z, hzv⟩ ∈ (E₁.erase v).attach.image (fun x => e ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := by
                rw [heq]; exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzv, hz2⟩⟩, Finset.mem_attach _ _, rfl⟩
              rcases Finset.mem_image.mp this with ⟨a, _, ha⟩
              have hza : a.1 = z := congr_arg Subtype.val (e.injective ha)
              exact hza ▸ Finset.mem_of_mem_erase a.2
        · intro pair hpair
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hpair
          obtain ⟨⟨hsub, hp2⟩, x, hxp, y, hyp, hxy, hpal⟩ := hpair
          have hpair_eq : pair = {x, y} := by
            apply (Finset.eq_of_subset_of_card_le _ (by rw [hp2, Finset.card_pair hxy])).symm
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          let E : Finset (Fin 10) := {v, (e.symm x).1, (e.symm y).1}
          have hne_xy : (e.symm x).1 ≠ (e.symm y).1 := fun h => hxy (e.symm.injective (Subtype.ext h))
          have hvx : v ≠ (e.symm x).1 := (e.symm x).2.symm
          have hvy : v ≠ (e.symm y).1 := (e.symm y).2.symm
          have hE3 : E.card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hvx, hvy]), Finset.card_pair hne_xy]
          refine ⟨E, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨?_, hE3⟩, Finset.mem_insert_self v _, ?_⟩
            · intro z hz
              simp only [E, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hz | hz | hz
              · rw [hz]; exact Finset.mem_insert_self v _
              · rw [hz]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsub hxp))
              · rw [hz]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hsub hyp))
            · have hlink := he (e.symm x) (e.symm y)
              simp only [Sym3Tensor.link, Equiv.apply_symm_apply, hpal,
                show e.symm x ≠ e.symm y from fun h => hxy (e.symm.injective h), ↓reduceIte] at hlink
              exact hlink
          · rw [hpair_eq]
            ext p
            simp only [E, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_erase]
            constructor
            · rintro ⟨w, ⟨hwv, hw | hwx | hwy⟩, rfl⟩
              · exact absurd hw hwv
              · left; have : (⟨w, hwv⟩ : {u : Fin 10 // u ≠ v}) = e.symm x := Subtype.ext hwx
                rw [this, Equiv.apply_symm_apply]
              · right; have : (⟨w, hwv⟩ : {u : Fin 10 // u ≠ v}) = e.symm y := Subtype.ext hwy
                rw [this, Equiv.apply_symm_apply]
            · rintro (hp | hp)
              · rw [hp]; exact ⟨(e.symm x).1, ⟨(e.symm x).2, Or.inr (Or.inl rfl)⟩, by simp⟩
              · rw [hp]; exact ⟨(e.symm y).1, ⟨(e.symm y).2, Or.inr (Or.inr rfl)⟩, by simp⟩
    rw [Finset.sum_congr rfl (fun v _ => hper_v v), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  -- Now relate the LHS of hcount m to Ncount k:
  -- For a 4-subset Q with k +1-triples, v ∈ Q lies in k of them if T(Q \ {v}) = -1 and k - 1 if T(Q \ {v}) = 1!
  have hQ_contrib : ∀ (Q : Finset (Fin 10)), Q.card = 4 → ∀ (m : ℕ),
      (Q.filter (fun v => ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m)).card =
      let k := ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card
      (if k = m then 4 - k else 0) + (if k = m + 1 then k else 0) := by
    intro Q hQ4 m
    set S1 := (Q.powersetCard 3).filter (fun E => T.val E = 1)
    set k := S1.card
    -- For each v ∈ Q, {E ∈ S1 | v ∈ E} = S1.erase (Q.erase v)
    have hv_cnt : ∀ v ∈ Q,
        ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card =
        if Q.erase v ∈ S1 then k - 1 else k := by
      intro v hv
      have hfilt : (Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1) = S1.erase (Q.erase v) := by
        ext E
        simp only [S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hEQ, hE3⟩, hvE, hT1⟩
          refine ⟨fun h => (Finset.notMem_erase v Q) (h ▸ hvE), ⟨hEQ, hE3⟩, hT1⟩
        · rintro ⟨hne, ⟨hEQ, hE3⟩, hT1⟩
          refine ⟨⟨hEQ, hE3⟩, ?_, hT1⟩
          by_contra hv_not
          apply hne
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hv_not (h ▸ hx), hEQ hx⟩
          · rw [Finset.card_erase_of_mem hv, hQ4, hE3]
      rw [hfilt]
      by_cases hmem : Q.erase v ∈ S1
      · rw [if_pos hmem, Finset.card_erase_of_mem hmem]
      · rw [if_neg hmem, Finset.erase_eq_of_notMem hmem]
    have hbij_S1 : (Q.filter (fun v => Q.erase v ∈ S1)).card = k := by
      refine Finset.card_bij (fun v _ => Q.erase v) ?_ ?_ ?_
      · intro v hv; exact (Finset.mem_filter.mp hv).2
      · intro v₁ hv₁ v₂ hv₂ heq
        by_contra hne
        have : v₁ ∈ Q.erase v₂ := Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hv₁).1⟩
        rw [← heq] at this; exact Finset.notMem_erase v₁ Q this
      · intro E hE
        have hEQ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).1
        have hE3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2
        have hdiff_card : (Q \ E).card = 1 := by
          rw [Finset.card_sdiff_of_subset hEQ, hQ4, hE3]
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hvQ : v ∈ Q := (Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)).1
        have hvE : v ∉ E := (Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v)).2
        have hEeq : Q.erase v = E := by
          apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_erase_of_mem hvQ, hQ4, hE3])).symm
          intro x hx; exact Finset.mem_erase.mpr ⟨fun h => hvE (h ▸ hx), hEQ hx⟩
        exact ⟨v, Finset.mem_filter.mpr ⟨hvQ, hEeq ▸ hE⟩, hEeq⟩
    have hbij_not : (Q.filter (fun v => Q.erase v ∉ S1)).card = 4 - k := by
      have := Finset.card_filter_add_card_filter_not (s := Q) (p := fun v => Q.erase v ∈ S1)
      rw [hbij_S1, hQ4] at this; omega
    have hk_le : k ≤ 4 := by
      have : S1.card ≤ (Q.powersetCard 3).card := Finset.card_filter_le _ _
      rw [Finset.card_powersetCard, hQ4] at this; simpa using this
    dsimp only
    change (Q.filter (fun v => ((Q.powersetCard 3).filter (fun E => v ∈ E ∧ T.val E = 1)).card = m)).card =
      (if k = m then 4 - k else 0) + (if k = m + 1 then k else 0)
    by_cases hkm : k = m
    · have hkm1 : k ≠ m + 1 := by omega
      rw [if_pos hkm, if_neg hkm1, add_zero, ← hbij_not]
      congr 1; ext v; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, hcnt⟩
        rw [hv_cnt v hv] at hcnt
        refine ⟨hv, fun hmem => ?_⟩
        rw [if_pos hmem] at hcnt
        -- k - 1 = m = k forces k = 0, contradicting Q.erase v ∈ S1
        have : k = 0 := by omega
        have := Finset.card_pos.mpr ⟨Q.erase v, hmem⟩
        omega
      · rintro ⟨hv, hnot⟩
        exact ⟨hv, by rw [hv_cnt v hv, if_neg hnot, hkm]⟩
    · by_cases hkm1 : k = m + 1
      · rw [if_neg hkm, if_pos hkm1, zero_add, ← hbij_S1]
        congr 1; ext v; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hv, hcnt⟩
          rw [hv_cnt v hv] at hcnt
          refine ⟨hv, ?_⟩
          by_contra hnot
          rw [if_neg hnot] at hcnt; omega
        · rintro ⟨hv, hmem⟩
          exact ⟨hv, by rw [hv_cnt v hv, if_pos hmem]; omega⟩
      · rw [if_neg hkm, if_neg hkm1, add_zero]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv hcnt
        rw [hv_cnt v hv] at hcnt
        split_ifs at hcnt <;> omega
  have heq_m : ∀ m : ℕ, m ≤ 3 →
      (4 - m) * T.Ncount m + (m + 1) * T.Ncount (m + 1) =
      10 * (match m with | 3 => 6 | 2 => 36 | 1 => 36 | 0 => 6 | _ => 0) := by
    intro m hm
    rw [← hcount m hm]
    rw [Finset.sum_congr rfl (fun Q hQ => hQ_contrib Q (Finset.mem_powersetCard.mp hQ).2 m),
      Finset.sum_add_distrib]
    have h1 : ∑ Q ∈ Finset.univ.powersetCard 4,
        (if ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card = m then
          4 - ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card else 0) =
        (4 - m) * T.Ncount m := by
      rw [← Finset.sum_filter]
      calc _ = ∑ _Q ∈ (Finset.univ.powersetCard 4).filter (fun Q =>
              ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card = m), (4 - m) :=
            Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2])
        _ = (4 - m) * T.Ncount m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    have h2 : ∑ Q ∈ Finset.univ.powersetCard 4,
        (if ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card = m + 1 then
          ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card else 0) =
        (m + 1) * T.Ncount (m + 1) := by
      rw [← Finset.sum_filter]
      calc _ = ∑ _Q ∈ (Finset.univ.powersetCard 4).filter (fun Q =>
              ((Q.powersetCard 3).filter (fun E => T.val E = 1)).card = m + 1), (m + 1) :=
            Finset.sum_congr rfl (fun Q hQ => by rw [(Finset.mem_filter.mp hQ).2])
        _ = (m + 1) * T.Ncount (m + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]; rfl
    rw [h1, h2]
  have e3 := heq_m 3 (by omega)
  have e2 := heq_m 2 (by omega)
  have e1 := heq_m 1 (by omega)
  have e0 := heq_m 0 (by omega)
  simp only [Nat.reduceAdd, Nat.reduceSub] at e3 e2 e1 e0
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Finite structural properties of `paley9` on `F3 × F3` (proved by `decide`):
1. Symmetry `paley9 x y = paley9 y x`, diagonal `paley9 x x = 0`, off-diagonal `±1`.
2. For every `z`, its 4 `(+1)`-neighbors induce `2K₂` (every `x ∈ N^+(z)` has a unique `y ∈ N^+(z)` with `paley9 x y = 1`).
3. For every `z` and every `w ∈ N^-(z)` (`w ≠ z ∧ paley9 z w = -1`), `w` has a unique `(+1)`-neighbor in each edge `{a, b}` of the `2K₂` inside `N^+(z)`.
4. For every `z` and distinct `w₁, w₂ ∈ N^-(z)`, `paley9 w₁ w₂ = 1` iff `∃ a, paley9 z a = 1 ∧ paley9 w₁ a = 1 ∧ paley9 w₂ a = 1`. -/
lemma paley9_struct :
    (∀ x y : F3 × F3, paley9 x y = paley9 y x) ∧
    (∀ z a b c d : F3 × F3,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      paley9 z a = 1 → paley9 z b = 1 → paley9 z c = 1 → paley9 z d = 1 →
      (paley9 a b = 1 ↔ paley9 c d = 1) ∧
      (paley9 a b = 1 → paley9 a c = -1 ∧ paley9 a d = -1 ∧ paley9 b c = -1 ∧ paley9 b d = -1) ∧
      (paley9 a b = -1 → (paley9 a c = 1 ∨ paley9 a d = 1))) ∧
    (∀ z a b w : F3 × F3,
      paley9 z a = 1 → paley9 z b = 1 → paley9 a b = 1 →
      w ≠ z → paley9 z w = -1 →
      (paley9 a w = -1 → paley9 b w = 1) ∧ (paley9 a w = 1 → paley9 b w = -1)) ∧
    (∀ z w₁ w₂ : F3 × F3,
      w₁ ≠ z → w₂ ≠ z → w₁ ≠ w₂ → paley9 z w₁ = -1 → paley9 z w₂ = -1 →
      (paley9 w₁ w₂ = 1 ↔ ∃ a : F3 × F3, paley9 z a = 1 ∧ paley9 w₁ a = 1 ∧ paley9 w₂ a = 1)) := by
  have htrans : ∀ x y t : F3 × F3, paley9 (x - t) (y - t) = paley9 x y := by decide
  have hpos0 : ∀ x : F3 × F3, paley9 (0, 0) x = 1 →
      x = (1, 1) ∨ x = (1, 2) ∨ x = (2, 1) ∨ x = (2, 2) := by decide
  have hneg0 : ∀ x : F3 × F3, x ≠ (0, 0) → paley9 (0, 0) x = -1 →
      x = (0, 1) ∨ x = (0, 2) ∨ x = (1, 0) ∨ x = (2, 0) := by decide
  have h2_0 : ∀ a b c d : F3 × F3,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      paley9 (0, 0) a = 1 → paley9 (0, 0) b = 1 → paley9 (0, 0) c = 1 → paley9 (0, 0) d = 1 →
      (paley9 a b = 1 ↔ paley9 c d = 1) ∧
      (paley9 a b = 1 → paley9 a c = -1 ∧ paley9 a d = -1 ∧ paley9 b c = -1 ∧ paley9 b d = -1) ∧
      (paley9 a b = -1 → (paley9 a c = 1 ∨ paley9 a d = 1)) := by
    intro a b c d hab hac had hbc hbd hcd ha hb hc hd
    rcases hpos0 a ha with rfl | rfl | rfl | rfl <;>
    rcases hpos0 b hb with rfl | rfl | rfl | rfl <;>
    rcases hpos0 c hc with rfl | rfl | rfl | rfl <;>
    rcases hpos0 d hd with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl had
          | exact absurd rfl hbc | exact absurd rfl hbd | exact absurd rfl hcd
          | exact ⟨by decide, by decide, by decide⟩
  have h4_0 : ∀ w₁ w₂ : F3 × F3,
      w₁ ≠ (0, 0) → w₂ ≠ (0, 0) → w₁ ≠ w₂ → paley9 (0, 0) w₁ = -1 → paley9 (0, 0) w₂ = -1 →
      (paley9 w₁ w₂ = 1 ↔ ∃ a : F3 × F3, paley9 (0, 0) a = 1 ∧ paley9 w₁ a = 1 ∧ paley9 w₂ a = 1) := by
    intro w₁ w₂ h1 h2 h12 hw1 hw2
    rcases hneg0 w₁ h1 hw1 with rfl | rfl | rfl | rfl <;>
    rcases hneg0 w₂ h2 hw2 with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl h12
          | exact ⟨fun _ => ⟨(1, 1), by decide⟩, fun _ => by decide⟩
          | exact ⟨fun _ => ⟨(1, 2), by decide⟩, fun _ => by decide⟩
          | exact ⟨fun _ => ⟨(2, 1), by decide⟩, fun _ => by decide⟩
          | exact ⟨fun _ => ⟨(2, 2), by decide⟩, fun _ => by decide⟩
          | exact ⟨fun h => absurd h (by decide), by
              rintro ⟨a, ha1, ha2, ha3⟩
              rcases hpos0 a ha1 with rfl | rfl | rfl | rfl <;> first | exact absurd ha2 (by decide) | exact absurd ha3 (by decide)⟩
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro z a b c d hab hac had hbc hbd hcd hza hzb hzc hzd
    have h0 : (0 : F3 × F3) = (0, 0) := rfl
    have hsub_ne : ∀ u v : F3 × F3, u ≠ v → u - z ≠ v - z := fun u v huv h => huv (sub_left_injective h)
    have h := h2_0 (a - z) (b - z) (c - z) (d - z)
      (hsub_ne a b hab) (hsub_ne a c hac) (hsub_ne a d had)
      (hsub_ne b c hbc) (hsub_ne b d hbd) (hsub_ne c d hcd)
      (by have := htrans z a z; simpa [h0] using this.trans hza)
      (by have := htrans z b z; simpa [h0] using this.trans hzb)
      (by have := htrans z c z; simpa [h0] using this.trans hzc)
      (by have := htrans z d z; simpa [h0] using this.trans hzd)
    simp only [htrans] at h
    exact h
  · intro z w₁ w₂ h1 h2 h12 hw1 hw2
    have h0 : (0 : F3 × F3) = (0, 0) := rfl
    have hsub_ne0 : ∀ u : F3 × F3, u ≠ z → u - z ≠ (0, 0) := fun u hu h => hu (sub_eq_zero.mp h)
    have h := h4_0 (w₁ - z) (w₂ - z) (hsub_ne0 w₁ h1) (hsub_ne0 w₂ h2)
      (fun h => h12 (sub_left_injective h))
      (by have := htrans z w₁ z; simpa [h0] using this.trans hw1)
      (by have := htrans z w₂ z; simpa [h0] using this.trans hw2)
    rw [htrans] at h
    constructor
    · intro h12'
      obtain ⟨a, ha1, ha2, ha3⟩ := h.mp h12'
      refine ⟨a + z, ?_, ?_, ?_⟩
      · rw [← htrans z (a + z) z, sub_self, add_sub_cancel_right]; exact ha1
      · rw [← htrans w₁ (a + z) z, add_sub_cancel_right]; exact ha2
      · rw [← htrans w₂ (a + z) z, add_sub_cancel_right]; exact ha3
    · rintro ⟨a, ha1, ha2, ha3⟩
      refine h.mpr ⟨a - z, ?_, ?_, ?_⟩
      · have := htrans z a z; simpa [h0] using this.trans ha1
      · rw [htrans]; exact ha2
      · rw [htrans]; exact ha3

private lemma prod_four_triples (T : Sym3Tensor (Fin 10))
    (a b c d : Fin 10) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∏ E ∈ ({a, b, c, d} : Finset (Fin 10)).powersetCard 3, T.val E =
    T.val {a, b, c} * T.val {a, b, d} * T.val {a, c, d} * T.val {b, c, d} := by
  have hQ4 : ({a, b, c, d} : Finset (Fin 10)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
        Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hpc : ({a, b, c, d} : Finset (Fin 10)).powersetCard 3 =
      {{a, b, c}, {a, b, d}, {a, c, d}, {b, c, d}} := by
    ext E; simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hE3⟩
      have h1 : (({a, b, c, d} : Finset (Fin 10)) \ E).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, hE3, hQ4]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
      have hw_in : w ∈ ({a, b, c, d} : Finset (Fin 10)) := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).1
      have hw_not : w ∉ E := (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
      have hE_eq : E = ({a, b, c, d} : Finset (Fin 10)).erase w := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; exact Finset.mem_erase.mpr ⟨fun h => hw_not (h ▸ hz), hsub hz⟩
        · rw [Finset.card_erase_of_mem hw_in, hQ4, hE3]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl | rfl
      · right; right; right; rw [hE_eq]; ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | h⟩
          · exact absurd rfl hz
          · exact h
        · rintro (rfl | rfl | rfl)
          · exact ⟨hab.symm, Or.inr (Or.inl rfl)⟩
          · exact ⟨hac.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨had.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · right; right; left; rw [hE_eq]; ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | h⟩
          · exact Or.inl rfl
          · exact absurd rfl hz
          · exact Or.inr h
        · rintro (rfl | rfl | rfl)
          · exact ⟨hab, Or.inl rfl⟩
          · exact ⟨hbc.symm, Or.inr (Or.inr (Or.inl rfl))⟩
          · exact ⟨hbd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · right; left; rw [hE_eq]; ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hz
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact ⟨hac, Or.inl rfl⟩
          · exact ⟨hbc, Or.inr (Or.inl rfl)⟩
          · exact ⟨hcd.symm, Or.inr (Or.inr (Or.inr rfl))⟩
      · left; rw [hE_eq]; ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hz
        · rintro (rfl | rfl | rfl)
          · exact ⟨had, Or.inl rfl⟩
          · exact ⟨hbd, Or.inr (Or.inl rfl)⟩
          · exact ⟨hcd, Or.inr (Or.inr (Or.inl rfl))⟩
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨by intro z hz; simp at hz ⊢; tauto, by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩
      · exact ⟨by intro z hz; simp at hz ⊢; tauto, by rw [Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]⟩
      · exact ⟨by intro z hz; simp at hz ⊢; tauto, by rw [Finset.card_insert_of_notMem (by simp [hac, had]), Finset.card_pair hcd]⟩
      · exact ⟨by intro z hz; simp at hz ⊢; tauto, by rw [Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]⟩
  have hne1 : ({a, b, c} : Finset (Fin 10)) ∉ ({{a, b, d}, {a, c, d}, {b, c, d}} : Finset (Finset (Fin 10))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have : d ∈ ({a, b, c} : Finset (Fin 10)) := h ▸ by simp
      simp [had.symm, hbd.symm, hcd.symm] at this
    · have : d ∈ ({a, b, c} : Finset (Fin 10)) := h ▸ by simp
      simp [had.symm, hbd.symm, hcd.symm] at this
    · have : d ∈ ({a, b, c} : Finset (Fin 10)) := h ▸ by simp
      simp [had.symm, hbd.symm, hcd.symm] at this
  have hne2 : ({a, b, d} : Finset (Fin 10)) ∉ ({{a, c, d}, {b, c, d}} : Finset (Finset (Fin 10))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have : c ∈ ({a, b, d} : Finset (Fin 10)) := h ▸ by simp
      simp [hac.symm, hbc.symm, hcd] at this
    · have : c ∈ ({a, b, d} : Finset (Fin 10)) := h ▸ by simp
      simp [hac.symm, hbc.symm, hcd] at this
  have hne3 : ({a, c, d} : Finset (Fin 10)) ≠ {b, c, d} := by
    intro h
    have : a ∈ ({b, c, d} : Finset (Fin 10)) := h ▸ by simp
    simp [hab, hac, had] at this
  rw [hpc, Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_pair hne3]
  ring

/-- Helper: in any 3-tensor `T` on `Fin 10` with all 1-links isomorphic to `P(9)`,
fixing any vertex `v₀ : Fin 10` and an isomorphism `e₀ : {u // u ≠ v₀} ≃ F3 × F3` where
`T.link v₀ x y = -paley9 (e₀ x) (e₀ y)` (so `+1`-edges of `G_{v₀}` are precisely the rows and columns):
all 6 rows and columns of `G_{v₀}` share the SAME `T`-value `t₀ ∈ {+1, -1}`!
Moreover, if `t₀ = 1` then `T` is a 2-graph, and if `t₀ = -1` then every `(+1,+1,+1)`-triangle of `G_{v₀}` has `T = -1`. -/
private lemma ten_vertex_base_constant (T : Sym3Tensor (Fin 10)) (hP : T.AllLinksPaley9)
    (v₀ : Fin 10) :
    (∀ x y z : Fin 10, x ≠ v₀ → y ≠ v₀ → z ≠ v₀ → x ≠ y → x ≠ z → y ≠ z →
      T.val {v₀, x, y} = 1 → T.val {v₀, y, z} = 1 → T.val {v₀, z, x} = 1 → T.val {x, y, z} = 1) ∧ T.IsTwoGraph
    ∨
    (∀ x y z : Fin 10, x ≠ v₀ → y ≠ v₀ → z ≠ v₀ → x ≠ y → x ≠ z → y ≠ z →
      T.val {v₀, x, y} = 1 → T.val {v₀, y, z} = 1 → T.val {v₀, z, x} = 1 → T.val {x, y, z} = -1) := by
  obtain ⟨hPsym, hPmatch, hPopp, hPnonadj⟩ := paley9_struct
  obtain ⟨e0_raw, he0_raw⟩ := hP v₀
  obtain ⟨eself, heself⟩ := paley9_self_complementary
  let e0 : {u : Fin 10 // u ≠ v₀} ≃ F3 × F3 := e0_raw.trans eself
  have he0 : ∀ x y : {u : Fin 10 // u ≠ v₀}, T.link v₀ x y = -paley9 (e0 x) (e0 y) := fun x y => by
    simp only [e0, Equiv.trans_apply, heself, neg_neg, he0_raw]
  let v (p : F3 × F3) : Fin 10 := (e0.symm p).1
  have hv_ne0 : ∀ p, v p ≠ v₀ := fun p => (e0.symm p).2
  have hv_inj : Function.Injective v := fun p q h => e0.symm.injective (Subtype.ext h)
  have hval_ne : ∀ {w : Fin 10} {a b : F3 × F3} (ha : v a ≠ w) (hb : v b ≠ w),
      a ≠ b → (⟨v a, ha⟩ : {u : Fin 10 // u ≠ w}) ≠ ⟨v b, hb⟩ := by
    intro w a b ha hb hab h
    have hvab : v a = v b := congr_arg (fun z : {u : Fin 10 // u ≠ w} => z.1) h
    exact hab (hv_inj hvab)
  have heu_ne : ∀ {w : Fin 10} (ew : {u : Fin 10 // u ≠ w} ≃ F3 × F3)
      {a b : F3 × F3} (ha : v a ≠ w) (hb : v b ≠ w),
      a ≠ b → ew ⟨v a, ha⟩ ≠ ew ⟨v b, hb⟩ := by
    intro w ew a b ha hb hab h
    exact hval_ne ha hb hab (ew.injective h)
  have hG0 : ∀ x y : F3 × F3, x ≠ y →
      T.val {v₀, v x, v y} = if x.1 = y.1 ∨ x.2 = y.2 then 1 else -1 := by
    intro x y hxy
    have h1 := he0 (e0.symm x) (e0.symm y)
    simp only [Sym3Tensor.link, Equiv.apply_symm_apply,
      show e0.symm x ≠ e0.symm y from fun h => hxy (e0.symm.injective h), ↓reduceIte,
      paley9, hxy] at h1
    rw [h1]; split_ifs <;> decide
  have hcard3 : ∀ x y z : F3 × F3, x ≠ y → x ≠ z → y ≠ z → ({v x, v y, v z} : Finset (Fin 10)).card = 3 := by
    intro x y z hxy hxz hyz
    rw [Finset.card_insert_of_notMem (by simp [hv_inj.eq_iff, hxy, hxz]),
        Finset.card_pair (by simp [hv_inj.eq_iff, hyz])]
  -- Helper: in G_{v u} (with isomorphism eu), the 4 (+1)-neighbors of v₀ are {v(r,c+1), v(r,c+2), v(r+1,c), v(r+2,c)}!
  have hnb4 : ∀ (u : F3 × F3) (eu : {w : Fin 10 // w ≠ v u} ≃ F3 × F3),
      (∀ a b, T.link (v u) a b = paley9 (eu a) (eu b)) →
      let z := eu ⟨v₀, (hv_ne0 u).symm⟩
      ∀ (x : F3 × F3) (hx : x ≠ u),
        paley9 z (eu ⟨v x, fun h => hx (hv_inj h)⟩) = if u.1 = x.1 ∨ u.2 = x.2 then 1 else -1 := by
    intro u eu heu z x hx
    rw [← heu ⟨v₀, (hv_ne0 u).symm⟩ ⟨v x, fun h => hx (hv_inj h)⟩]
    have hne : (⟨v₀, (hv_ne0 u).symm⟩ : {w : Fin 10 // w ≠ v u}) ≠ ⟨v x, fun h => hx (hv_inj h)⟩ :=
      fun h => hv_ne0 x (congr_arg Subtype.val h).symm
    simp only [Sym3Tensor.link, if_neg hne]
    have hset : ({v u, v₀, v x} : Finset (Fin 10)) = {v₀, v u, v x} := by
      ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    rw [hset, hG0 u x hx.symm]
  -- Every row r and column c share the same T-value!
  have hrow_eq_col : ∀ (r c : F3),
      T.val {v (r, 0), v (r, 1), v (r, 2)} = T.val {v (0, c), v (1, c), v (2, c)} := by
    intro r c
    let u : F3 × F3 := (r, c)
    let r1 : F3 × F3 := (r, c + 1); let r2 : F3 × F3 := (r, c + 2)
    let c1 : F3 × F3 := (r + 1, c); let c2 : F3 × F3 := (r + 2, c)
    have h3r : ∀ r c : F3, ({(r, 0), (r, 1), (r, 2)} : Finset (F3 × F3)) = {(r, c), (r, c + 1), (r, c + 2)} := by decide
    have h3c : ∀ r c : F3, ({(0, c), (1, c), (2, c)} : Finset (F3 × F3)) = {(r, c), (r + 1, c), (r + 2, c)} := by decide
    have hsr : ({v (r, 0), v (r, 1), v (r, 2)} : Finset (Fin 10)) = {v u, v r1, v r2} := by
      simpa [Finset.image_insert, Finset.image_singleton, u, r1, r2] using congr_arg (Finset.image v) (h3r r c)
    have hsc : ({v (0, c), v (1, c), v (2, c)} : Finset (Fin 10)) = {v u, v c1, v c2} := by
      simpa [Finset.image_insert, Finset.image_singleton, u, c1, c2] using congr_arg (Finset.image v) (h3c r c)
    rw [hsr, hsc]
    obtain ⟨eu, heu⟩ := hP (v u)
    have hdist : ∀ r c : F3,
        (r, c + 1) ≠ (r, c) ∧ (r, c + 2) ≠ (r, c) ∧ (r + 1, c) ≠ (r, c) ∧ (r + 2, c) ≠ (r, c) ∧
        (r, c + 1) ≠ (r, c + 2) ∧ (r, c + 1) ≠ (r + 1, c) ∧ (r, c + 1) ≠ (r + 2, c) ∧
        (r, c + 2) ≠ (r + 1, c) ∧ (r, c + 2) ≠ (r + 2, c) ∧ (r + 1, c) ≠ (r + 2, c) := by decide
    have hd := hdist r c
    let pr1 : {w : Fin 10 // w ≠ v u} := ⟨v r1, fun h => hd.1 (hv_inj h)⟩
    let pr2 : {w : Fin 10 // w ≠ v u} := ⟨v r2, fun h => hd.2.1 (hv_inj h)⟩
    let pc1 : {w : Fin 10 // w ≠ v u} := ⟨v c1, fun h => hd.2.2.1 (hv_inj h)⟩
    let pc2 : {w : Fin 10 // w ≠ v u} := ⟨v c2, fun h => hd.2.2.2.1 (hv_inj h)⟩
    have hm := (hPmatch (eu ⟨v₀, (hv_ne0 u).symm⟩) (eu pr1) (eu pr2) (eu pc1) (eu pc2)
      (heu_ne eu _ _ hd.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.2.1)
      (heu_ne eu _ _ hd.2.2.2.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.2.2.2.2)
      (by simpa [pr1, u, r1] using hnb4 u eu heu r1 hd.1)
      (by simpa [pr2, u, r2] using hnb4 u eu heu r2 hd.2.1)
      (by simpa [pc1, u, c1] using hnb4 u eu heu c1 hd.2.2.1)
      (by simpa [pc2, u, c2] using hnb4 u eu heu c2 hd.2.2.2.1)).1
    have h1 : paley9 (eu pr1) (eu pr2) = T.val {v u, v r1, v r2} := by
      rw [← heu pr1 pr2]; dsimp only [Sym3Tensor.link, pr1, pr2]
      rw [if_neg (hval_ne _ _ hd.2.2.2.2.1)]
    have h2 : paley9 (eu pc1) (eu pc2) = T.val {v u, v c1, v c2} := by
      rw [← heu pc1 pc2]; dsimp only [Sym3Tensor.link, pc1, pc2]
      rw [if_neg (hval_ne _ _ hd.2.2.2.2.2.2.2.2.2)]
    rw [h1, h2] at hm
    rcases T.pm _ (hcard3 u r1 r2 hd.1.symm hd.2.1.symm hd.2.2.2.2.1) with hr | hr <;>
      rcases T.pm _ (hcard3 u c1 c2 hd.2.2.1.symm hd.2.2.2.1.symm hd.2.2.2.2.2.2.2.2.2) with hc | hc
    · rw [hr, hc]
    · rw [hr, hc] at hm; exact absurd (hm.mp rfl) (by decide)
    · rw [hr, hc] at hm; exact absurd (hm.mpr rfl) (by decide)
    · rw [hr, hc]
  -- Helper: any (+1,+1,+1)-triangle of G_{v₀} is a row or column!
  have htri_rc : ∀ x y z : F3 × F3, x ≠ y → x ≠ z → y ≠ z →
      T.val {v₀, v x, v y} = 1 → T.val {v₀, v y, v z} = 1 → T.val {v₀, v z, v x} = 1 →
      (∃ r : F3, ({v x, v y, v z} : Finset (Fin 10)) = {v (r, 0), v (r, 1), v (r, 2)}) ∨
      (∃ c : F3, ({v x, v y, v z} : Finset (Fin 10)) = {v (0, c), v (1, c), v (2, c)}) := by
    intro x y z hxy hxz hyz h1 h2 h3
    rw [hG0 x y hxy] at h1; rw [hG0 y z hyz] at h2; rw [hG0 z x hxz.symm] at h3
    have h1' : x.1 = y.1 ∨ x.2 = y.2 := by split_ifs at h1 with h; exact h; exact absurd h1 (by decide)
    have h2' : y.1 = z.1 ∨ y.2 = z.2 := by split_ifs at h2 with h; exact h; exact absurd h2 (by decide)
    have h3' : z.1 = x.1 ∨ z.2 = x.2 := by split_ifs at h3 with h; exact h; exact absurd h3 (by decide)
    have hdec : ∀ x y z : F3 × F3, x ≠ y → x ≠ z → y ≠ z →
        (x.1 = y.1 ∨ x.2 = y.2) → (y.1 = z.1 ∨ y.2 = z.2) → (z.1 = x.1 ∨ z.2 = x.2) →
        (({x, y, z} : Finset (F3 × F3)) = {(x.1, 0), (x.1, 1), (x.1, 2)}) ∨
        (({x, y, z} : Finset (F3 × F3)) = {(0, x.2), (1, x.2), (2, x.2)}) := by decide
    rcases hdec x y z hxy hxz hyz h1' h2' h3' with hr | hc
    · left; refine ⟨x.1, ?_⟩
      simpa [Finset.image_insert, Finset.image_singleton] using congr_arg (Finset.image v) hr
    · right; refine ⟨x.2, ?_⟩
      simpa [Finset.image_insert, Finset.image_singleton] using congr_arg (Finset.image v) hc
  -- Split on T.val {v(0,0), v(0,1), v(0,2)} = 1 or -1!
  rcases T.pm _ (hcard3 (0, 0) (0, 1) (0, 2) (by decide) (by decide) (by decide)) with hpos | hneg
  · left
    have hall_rc : (∀ r : F3, T.val {v (r, 0), v (r, 1), v (r, 2)} = 1) ∧
        (∀ c : F3, T.val {v (0, c), v (1, c), v (2, c)} = 1) := by
      have hcol : ∀ c : F3, T.val {v (0, c), v (1, c), v (2, c)} = 1 := fun c => by
        rw [← hrow_eq_col 0 c, hpos]
      exact ⟨fun r => by rw [hrow_eq_col r 0, hcol 0], hcol⟩
    have htri1 : ∀ x y z : Fin 10, x ≠ v₀ → y ≠ v₀ → z ≠ v₀ → x ≠ y → x ≠ z → y ≠ z →
        T.val {v₀, x, y} = 1 → T.val {v₀, y, z} = 1 → T.val {v₀, z, x} = 1 → T.val {x, y, z} = 1 := by
      intro x y z hx hy hz hxy hxz hyz h1 h2 h3
      let px := e0 ⟨x, hx⟩; let py := e0 ⟨y, hy⟩; let pz := e0 ⟨z, hz⟩
      have hxv : x = v px := by simp [v, px]
      have hyv : y = v py := by simp [v, py]
      have hzv : z = v pz := by simp [v, pz]
      rw [hxv, hyv] at h1; rw [hyv, hzv] at h2; rw [hzv, hxv] at h3; rw [hxv, hyv, hzv]
      rcases htri_rc px py pz (fun h => hxy (by rw [hxv, hyv, h]))
          (fun h => hxz (by rw [hxv, hzv, h])) (fun h => hyz (by rw [hyv, hzv, h])) h1 h2 h3 with ⟨r, hr⟩ | ⟨c, hc⟩
      · rw [hr, hall_rc.1 r]
      · rw [hc, hall_rc.2 c]
    -- Show T({v x, v y, v z}) = G₀(x, y) * G₀(y, z) * G₀(z, x) for all distinct x, y, z ∈ F3 × F3!
    have hLshape : ∀ (r c r' c' : F3), r' ≠ r → c' ≠ c →
        T.val {v (r, c), v (r, c'), v (r', c)} = -1 := by
      intro r c r' c' hrr' hcc'
      let u : F3 × F3 := (r, c)
      let r1 : F3 × F3 := (r, c + 1); let r2 : F3 × F3 := (r, c + 2)
      let c1 : F3 × F3 := (r + 1, c); let c2 : F3 × F3 := (r + 2, c)
      obtain ⟨eu, heu⟩ := hP (v u)
      have hdist : ∀ r c : F3,
          (r, c + 1) ≠ (r, c) ∧ (r, c + 2) ≠ (r, c) ∧ (r + 1, c) ≠ (r, c) ∧ (r + 2, c) ≠ (r, c) ∧
          (r, c + 1) ≠ (r, c + 2) ∧ (r, c + 1) ≠ (r + 1, c) ∧ (r, c + 1) ≠ (r + 2, c) ∧
          (r, c + 2) ≠ (r + 1, c) ∧ (r, c + 2) ≠ (r + 2, c) ∧ (r + 1, c) ≠ (r + 2, c) := by decide
      have hd := hdist r c
      let pr1 : {w : Fin 10 // w ≠ v u} := ⟨v r1, fun h => hd.1 (hv_inj h)⟩
      let pr2 : {w : Fin 10 // w ≠ v u} := ⟨v r2, fun h => hd.2.1 (hv_inj h)⟩
      let pc1 : {w : Fin 10 // w ≠ v u} := ⟨v c1, fun h => hd.2.2.1 (hv_inj h)⟩
      let pc2 : {w : Fin 10 // w ≠ v u} := ⟨v c2, fun h => hd.2.2.2.1 (hv_inj h)⟩
      have hm := (hPmatch (eu ⟨v₀, (hv_ne0 u).symm⟩) (eu pr1) (eu pr2) (eu pc1) (eu pc2)
        (heu_ne eu _ _ hd.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.2.1)
        (heu_ne eu _ _ hd.2.2.2.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.2.2.2.1) (heu_ne eu _ _ hd.2.2.2.2.2.2.2.2.2)
        (by simpa [pr1, u, r1] using hnb4 u eu heu r1 hd.1)
        (by simpa [pr2, u, r2] using hnb4 u eu heu r2 hd.2.1)
        (by simpa [pc1, u, c1] using hnb4 u eu heu c1 hd.2.2.1)
        (by simpa [pc2, u, c2] using hnb4 u eu heu c2 hd.2.2.2.1)).2.1
      have hr12 : paley9 (eu pr1) (eu pr2) = 1 := by
        rw [← heu pr1 pr2]; dsimp only [Sym3Tensor.link, pr1, pr2]
        rw [if_neg (hval_ne _ _ hd.2.2.2.2.1)]
        have h3r : ∀ r c : F3, ({(r, c), (r, c + 1), (r, c + 2)} : Finset (F3 × F3)) = {(r, 0), (r, 1), (r, 2)} := by decide
        have hsr : ({v u, v r1, v r2} : Finset (Fin 10)) = {v (r, 0), v (r, 1), v (r, 2)} := by
          simpa [Finset.image_insert, Finset.image_singleton, u, r1, r2] using congr_arg (Finset.image v) (h3r r c)
        rw [hsr, hall_rc.1 r]
      have hcross := hm hr12
      have hc' : c' = c + 1 ∨ c' = c + 2 := (by decide : ∀ c c' : F3, c' ≠ c → c' = c + 1 ∨ c' = c + 2) c c' hcc'
      have hr' : r' = r + 1 ∨ r' = r + 2 := (by decide : ∀ r r' : F3, r' ≠ r → r' = r + 1 ∨ r' = r + 2) r r' hrr'
      rcases hc' with rfl | rfl <;> rcases hr' with rfl | rfl
      · have h := hcross.1; rw [← heu pr1 pc1] at h; dsimp only [Sym3Tensor.link, pr1, pc1, u, r1, c1] at h
        rwa [if_neg (hval_ne _ _ hd.2.2.2.2.2.1)] at h
      · have h := hcross.2.1; rw [← heu pr1 pc2] at h; dsimp only [Sym3Tensor.link, pr1, pc2, u, r1, c2] at h
        rwa [if_neg (hval_ne _ _ hd.2.2.2.2.2.2.1)] at h
      · have h := hcross.2.2.1; rw [← heu pr2 pc1] at h; dsimp only [Sym3Tensor.link, pr2, pc1, u, r2, c1] at h
        rwa [if_neg (hval_ne _ _ hd.2.2.2.2.2.2.2.1)] at h
      · have h := hcross.2.2.2; rw [← heu pr2 pc2] at h; dsimp only [Sym3Tensor.link, pr2, pc2, u, r2, c2] at h
        rwa [if_neg (hval_ne _ _ hd.2.2.2.2.2.2.2.2.1)] at h
    have hT_formula : ∀ x y z : F3 × F3, x ≠ y → x ≠ z → y ≠ z →
        T.val {v x, v y, v z} = T.val {v₀, v x, v y} * T.val {v₀, v y, v z} * T.val {v₀, v z, v x} := by
      intro x y z hxy hxz hyz
      -- Work in G_{v x}:
      obtain ⟨ex, hex⟩ := hP (v x)
      let z0 := ex ⟨v₀, (hv_ne0 x).symm⟩
      -- For any w = (r', c') with r' ≠ x.1 and c' ≠ x.2:
      -- in G_{v x}, the (+1)-neighbors of w in N^+(z0) are (x.1, -x.2 - c') and (-x.1 - r', x.2)!
      have hnon_nb : ∀ w : F3 × F3, w.1 ≠ x.1 → w.2 ≠ x.2 →
          ∀ q : F3 × F3, (q.1 = x.1 ∨ q.2 = x.2) → q ≠ x →
            T.val {v x, v q, v w} = if (q.1 = x.1 ∧ q.2 ≠ w.2) ∨ (q.2 = x.2 ∧ q.1 ≠ w.1) then 1 else -1 := by
        intro w hw1 hw2 q hq hqx
        have hwx : w ≠ x := fun h => hw1 (congr_arg Prod.fst h)
        have hqw : q ≠ w := by
          intro h; subst h; rcases hq with h | h; exact hw1 h; exact hw2 h
        rcases hq with hqr | hqc
        · -- q = (x.1, q.2) in x's row; the other point in x's row is q' = (x.1, -x.2 - q.2)
          by_cases hqw2 : q.2 = w.2
          · -- {v x, v q, v w} = {v (x.1, w.2), v (x.1, x.2), v (w.1, w.2)} is an L-shape at q!
            have hL := hLshape x.1 w.2 w.1 x.2 hw1 (by intro h; exact hqx (Prod.ext hqr (hqw2.trans h.symm)))
            have hset : ({v x, v q, v w} : Finset (Fin 10)) = {v (x.1, w.2), v (x.1, x.2), v (w.1, w.2)} := by
              have hq' : q = (x.1, w.2) := Prod.ext hqr hqw2
              rw [hq']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
            rw [hset, hL]; simp [hqr, hqw2, hw2]
          · -- q.2 ≠ w.2: let q_opp = (x.1, w.2). Then {v x, v q_opp, v q} is x's row (T = 1),
            -- {v x, v q_opp, v w} is an L-shape (T = -1), so by hPopp, T({v x, v q, v w}) = 1!
            let qopp : F3 × F3 := (x.1, w.2)
            have hqopp_x : qopp ≠ x := fun h => hw2 (by simpa [qopp] using congr_arg Prod.snd h)
            have hqopp_q : qopp ≠ q := fun h => hqw2 (congr_arg Prod.snd h).symm
            have hqopp_w : qopp ≠ w := fun h => hw1 (by simpa [qopp] using (congr_arg Prod.fst h).symm)
            let pqopp : {u : Fin 10 // u ≠ v x} := ⟨v qopp, fun h => hqopp_x (hv_inj h)⟩
            let pq : {u : Fin 10 // u ≠ v x} := ⟨v q, fun h => hqx (hv_inj h)⟩
            let pw : {u : Fin 10 // u ≠ v x} := ⟨v w, fun h => hwx (hv_inj h)⟩
            have h1 : paley9 z0 (ex pqopp) = 1 := by simpa [z0, pqopp, qopp] using hnb4 x ex hex qopp hqopp_x
            have h2 : paley9 z0 (ex pq) = 1 := by simpa [z0, pq, hqr] using hnb4 x ex hex q hqx
            have h3 : paley9 (ex pqopp) (ex pq) = 1 := by
              rw [← hex pqopp pq]; dsimp only [Sym3Tensor.link, pqopp, pq]
              rw [if_neg (hval_ne _ _ hqopp_q)]
              have hdec : ∀ r c1 c2 c3 : F3, c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
                  ({(r, c1), (r, c2), (r, c3)} : Finset (F3 × F3)) = {(r, 0), (r, 1), (r, 2)} := by decide
              have hsr : ({v x, v qopp, v q} : Finset (Fin 10)) = {v (x.1, 0), v (x.1, 1), v (x.1, 2)} := by
                have hq' : q = (x.1, q.2) := Prod.ext hqr rfl
                rw [hq']
                simpa [Finset.image_insert, Finset.image_singleton, qopp] using
                  congr_arg (Finset.image v) (hdec x.1 x.2 w.2 q.2 hw2.symm (fun h => hqx (Prod.ext hqr h.symm)) (Ne.symm hqw2))
              rw [hsr, hall_rc.1 x.1]
            have h4 : paley9 z0 (ex pw) = -1 := by
              simpa [z0, pw, show ¬(x.1 = w.1 ∨ x.2 = w.2) from by push Not; exact ⟨hw1.symm, hw2.symm⟩] using hnb4 x ex hex w hwx
            have h5 : ex pw ≠ z0 := fun h => hv_ne0 w (congr_arg (fun z : {u : Fin 10 // u ≠ v x} => z.1) (ex.injective h))
            have h6 : paley9 (ex pqopp) (ex pw) = -1 := by
              rw [← hex pqopp pw]; dsimp only [Sym3Tensor.link, pqopp, pw]
              rw [if_neg (hval_ne _ _ hqopp_w)]
              have hL := hLshape x.1 w.2 w.1 x.2 hw1 hw2.symm
              have hset : ({v x, v qopp, v w} : Finset (Fin 10)) = {v (x.1, w.2), v (x.1, x.2), v (w.1, w.2)} := by
                ext t; simp only [Finset.mem_insert, Finset.mem_singleton, qopp]
                exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [hset, hL]
            have h7 := (hPopp z0 (ex pqopp) (ex pq) (ex pw) h1 h2 h3 h5 h4).1 h6
            rw [← hex pq pw] at h7; dsimp only [Sym3Tensor.link, pq, pw] at h7
            rw [if_neg (hval_ne _ _ hqw)] at h7
            rw [h7]; simp [hqr, hqw2]
        · -- Symmetric column case: q.2 = x.2
          by_cases hqw1 : q.1 = w.1
          · have hL := hLshape w.1 x.2 x.1 w.2 hw1.symm hw2
            have hset : ({v x, v q, v w} : Finset (Fin 10)) = {v (w.1, x.2), v (w.1, w.2), v (x.1, x.2)} := by
              have hq' : q = (w.1, x.2) := Prod.ext hqw1 hqc
              rw [hq']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
              exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
            rw [hset, hL]; simp [hqc, hqw1, hw1]
          · let qopp : F3 × F3 := (w.1, x.2)
            have hqopp_x : qopp ≠ x := fun h => hw1 (by simpa [qopp] using congr_arg Prod.fst h)
            have hqopp_q : qopp ≠ q := fun h => hqw1 (congr_arg Prod.fst h).symm
            have hqopp_w : qopp ≠ w := fun h => hw2 (by simpa [qopp] using (congr_arg Prod.snd h).symm)
            let pqopp : {u : Fin 10 // u ≠ v x} := ⟨v qopp, fun h => hqopp_x (hv_inj h)⟩
            let pq : {u : Fin 10 // u ≠ v x} := ⟨v q, fun h => hqx (hv_inj h)⟩
            let pw : {u : Fin 10 // u ≠ v x} := ⟨v w, fun h => hwx (hv_inj h)⟩
            have h1 : paley9 z0 (ex pqopp) = 1 := by simpa [z0, pqopp, qopp] using hnb4 x ex hex qopp hqopp_x
            have h2 : paley9 z0 (ex pq) = 1 := by simpa [z0, pq, hqc] using hnb4 x ex hex q hqx
            have h3 : paley9 (ex pqopp) (ex pq) = 1 := by
              rw [← hex pqopp pq]; dsimp only [Sym3Tensor.link, pqopp, pq]
              rw [if_neg (hval_ne _ _ hqopp_q)]
              have hdec : ∀ c r1 r2 r3 : F3, r1 ≠ r2 → r1 ≠ r3 → r2 ≠ r3 →
                  ({(r1, c), (r2, c), (r3, c)} : Finset (F3 × F3)) = {(0, c), (1, c), (2, c)} := by decide
              have hsc : ({v x, v qopp, v q} : Finset (Fin 10)) = {v (0, x.2), v (1, x.2), v (2, x.2)} := by
                have hq' : q = (q.1, x.2) := Prod.ext rfl hqc
                rw [hq']
                simpa [Finset.image_insert, Finset.image_singleton, qopp] using
                  congr_arg (Finset.image v) (hdec x.2 x.1 w.1 q.1 hw1.symm (fun h => hqx (Prod.ext h.symm hqc)) (Ne.symm hqw1))
              rw [hsc, hall_rc.2 x.2]
            have h4 : paley9 z0 (ex pw) = -1 := by
              simpa [z0, pw, show ¬(x.1 = w.1 ∨ x.2 = w.2) from by push Not; exact ⟨hw1.symm, hw2.symm⟩] using hnb4 x ex hex w hwx
            have h5 : ex pw ≠ z0 := fun h => hv_ne0 w (congr_arg (fun z : {u : Fin 10 // u ≠ v x} => z.1) (ex.injective h))
            have h6 : paley9 (ex pqopp) (ex pw) = -1 := by
              rw [← hex pqopp pw]; dsimp only [Sym3Tensor.link, pqopp, pw]
              rw [if_neg (hval_ne _ _ hqopp_w)]
              have hL := hLshape w.1 x.2 x.1 w.2 hw1.symm hw2
              have hset : ({v x, v qopp, v w} : Finset (Fin 10)) = {v (w.1, x.2), v (w.1, w.2), v (x.1, x.2)} := by
                ext t; simp only [Finset.mem_insert, Finset.mem_singleton, qopp]
                exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [hset, hL]
            have h7 := (hPopp z0 (ex pqopp) (ex pq) (ex pw) h1 h2 h3 h5 h4).1 h6
            rw [← hex pq pw] at h7; dsimp only [Sym3Tensor.link, pq, pw] at h7
            rw [if_neg (hval_ne _ _ hqw)] at h7
            rw [h7]; simp [hqc, hqw1]
      -- Now evaluate T({v x, v y, v z}) across the 4 cases of whether y, z lie in x's row/col!
      rw [hG0 x y hxy, hG0 y z hyz, hG0 z x hxz.symm]
      by_cases hy : x.1 = y.1 ∨ x.2 = y.2 <;> by_cases hz : x.1 = z.1 ∨ x.2 = z.2
      · -- Both y, z in x's row/col: either same line (row or col => T = 1) or L-shape (T = -1)
        by_cases hyz_rc : y.1 = z.1 ∨ y.2 = z.2
        · have h1' : T.val {v₀, v x, v y} = 1 := by rw [hG0 x y hxy, if_pos hy]
          have h2' : T.val {v₀, v y, v z} = 1 := by rw [hG0 y z hyz, if_pos hyz_rc]
          have h3' : T.val {v₀, v z, v x} = 1 := by rw [hG0 z x hxz.symm, if_pos (by rcases hz with h | h; exact Or.inl h.symm; exact Or.inr h.symm)]
          have ht := htri1 (v x) (v y) (v z) (hv_ne0 x) (hv_ne0 y) (hv_ne0 z)
            (fun h => hxy (hv_inj h)) (fun h => hxz (hv_inj h)) (fun h => hyz (hv_inj h)) h1' h2' h3'
          rw [ht]; simp [hy, hyz_rc, show z.1 = x.1 ∨ z.2 = x.2 from by rcases hz with h | h; exact Or.inl h.symm; exact Or.inr h.symm]
        · -- L-shape at x: one of y, z is in x's row and the other in x's col!
          have hL : T.val {v x, v y, v z} = -1 := by
            rcases hy with hy1 | hy2 <;> rcases hz with hz1 | hz2
            · exact absurd (Or.inl (hy1.symm.trans hz1)) hyz_rc
            · have hne1 : y.2 ≠ x.2 := fun h => hxy (Prod.ext hy1 h.symm)
              have hne2 : z.1 ≠ x.1 := fun h => hxz (Prod.ext h.symm hz2)
              have h1 := hLshape x.1 x.2 z.1 y.2 hne2 hne1
              have hy' : y = (x.1, y.2) := Prod.ext hy1.symm rfl
              have hz' : z = (z.1, x.2) := Prod.ext rfl hz2.symm
              rw [hy', hz']; exact h1
            · have hne1 : y.1 ≠ x.1 := fun h => hxy (Prod.ext h.symm hy2)
              have hne2 : z.2 ≠ x.2 := fun h => hxz (Prod.ext hz1 h.symm)
              have h1 := hLshape x.1 x.2 y.1 z.2 hne1 hne2
              have hy' : y = (y.1, x.2) := Prod.ext rfl hy2.symm
              have hz' : z = (x.1, z.2) := Prod.ext hz1.symm rfl
              have hset : ({v x, v y, v z} : Finset (Fin 10)) = {v (x.1, x.2), v (x.1, z.2), v (y.1, x.2)} := by
                rw [hy', hz']; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [hset, h1]
            · exact absurd (Or.inr (hy2.symm.trans hz2)) hyz_rc
          rw [hL]; simp [hy, hyz_rc, show z.1 = x.1 ∨ z.2 = x.2 from by rcases hz with h | h; exact Or.inl h.symm; exact Or.inr h.symm]
      · -- y in x's row/col, z NOT in x's row/col: use hnon_nb z!
        push Not at hz
        have hn := hnon_nb z hz.1.symm hz.2.symm y (by rcases hy with h | h; exact Or.inl h.symm; exact Or.inr h.symm) hxy.symm
        rw [hn]
        have hiff : ((y.1 = x.1 ∧ y.2 ≠ z.2) ∨ (y.2 = x.2 ∧ y.1 ≠ z.1)) ↔ ¬(y.1 = z.1 ∨ y.2 = z.2) := by
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) (h3 | h4)
            · exact hz.1 (h1.symm.trans h3)
            · exact h2 h4
            · exact h2 h3
            · exact hz.2 (h1.symm.trans h4)
          · intro h; push Not at h
            rcases hy with h1 | h2
            · exact Or.inl ⟨h1.symm, h.2⟩
            · exact Or.inr ⟨h2.symm, h.1⟩
        simp only [if_pos hy, show ¬(z.1 = x.1 ∨ z.2 = x.2) from by push Not; exact ⟨hz.1.symm, hz.2.symm⟩, ↓reduceIte]
        by_cases hyz_rc : y.1 = z.1 ∨ y.2 = z.2
        · rw [if_pos hyz_rc, if_neg (by rwa [hiff, not_not])]; decide
        · rw [if_neg hyz_rc, if_pos (hiff.mpr hyz_rc)]; decide
      · -- z in x's row/col, y NOT in x's row/col: symmetric via hnon_nb y!
        push Not at hy
        have hn := hnon_nb y hy.1.symm hy.2.symm z (by rcases hz with h | h; exact Or.inl h.symm; exact Or.inr h.symm) hxz.symm
        have hset : ({v x, v y, v z} : Finset (Fin 10)) = {v x, v z, v y} := by
          ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
        rw [hset, hn]
        have hiff : ((z.1 = x.1 ∧ z.2 ≠ y.2) ∨ (z.2 = x.2 ∧ z.1 ≠ y.1)) ↔ ¬(y.1 = z.1 ∨ y.2 = z.2) := by
          constructor
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) (h3 | h4)
            · exact hy.1 (h1.symm.trans h3.symm)
            · exact h2 h4.symm
            · exact h2 h3.symm
            · exact hy.2 (h1.symm.trans h4.symm)
          · intro h; push Not at h
            rcases hz with h1 | h2
            · exact Or.inl ⟨h1.symm, h.2.symm⟩
            · exact Or.inr ⟨h2.symm, h.1.symm⟩
        simp only [show ¬(x.1 = y.1 ∨ x.2 = y.2) from by push Not; exact hy,
          show z.1 = x.1 ∨ z.2 = x.2 from by rcases hz with h | h; exact Or.inl h.symm; exact Or.inr h.symm, ↓reduceIte]
        by_cases hyz_rc : y.1 = z.1 ∨ y.2 = z.2
        · rw [if_pos hyz_rc, if_neg (by rwa [hiff, not_not])]; decide
        · rw [if_neg hyz_rc, if_pos (hiff.mpr hyz_rc)]; decide
      · -- Neither y nor z in x's row/col: use hPnonadj!
        push Not at hy hz
        let py : {u : Fin 10 // u ≠ v x} := ⟨v y, fun h => hxy.symm (hv_inj h)⟩
        let pz : {u : Fin 10 // u ≠ v x} := ⟨v z, fun h => hxz.symm (hv_inj h)⟩
        have hny : paley9 z0 (ex py) = -1 := by
          simpa [z0, py, show ¬(x.1 = y.1 ∨ x.2 = y.2) from by push Not; exact hy] using hnb4 x ex hex y hxy.symm
        have hnz : paley9 z0 (ex pz) = -1 := by
          simpa [z0, pz, show ¬(x.1 = z.1 ∨ x.2 = z.2) from by push Not; exact hz] using hnb4 x ex hex z hxz.symm
        have hna := hPnonadj z0 (ex py) (ex pz)
          (fun h => hv_ne0 y (congr_arg (fun z : {u : Fin 10 // u ≠ v x} => z.1) (ex.injective h)))
          (fun h => hv_ne0 z (congr_arg (fun z : {u : Fin 10 // u ≠ v x} => z.1) (ex.injective h)))
          (heu_ne ex _ _ hyz) hny hnz
        have hpal_eq : paley9 (ex py) (ex pz) = T.val {v x, v y, v z} := by
          rw [← hex py pz]; dsimp only [Sym3Tensor.link, py, pz]
          rw [if_neg (hval_ne _ _ hyz)]
        rw [hpal_eq] at hna
        -- Show (∃ a, paley9 z0 a = 1 ∧ paley9 (ex py) a = 1 ∧ paley9 (ex pz) a = 1) ↔ (y.1 = z.1 ∨ y.2 = z.2)!
        have hf3_eq : ∀ a b c d : F3, a ≠ b → a ≠ c → d ≠ a → d ≠ b → d ≠ c → b = c :=
          fun a b c d h1 h2 h3 h4 h5 => by
            fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
            first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | exact absurd rfl h4 | exact absurd rfl h5
        have hshare : (∃ a : F3 × F3, paley9 z0 a = 1 ∧ paley9 (ex py) a = 1 ∧ paley9 (ex pz) a = 1) ↔
            (y.1 = z.1 ∨ y.2 = z.2) := by
          constructor
          · rintro ⟨a, hza, hya, hza'⟩
            let qa := ex.symm a
            have hqa_ne0 : qa.1 ≠ v₀ := by
              intro h0
              have hqeq : qa = ⟨v₀, (hv_ne0 x).symm⟩ := Subtype.ext h0
              have : a = z0 := by rw [← ex.apply_symm_apply a]; exact congr_arg ex hqeq
              rw [this] at hza; simp [paley9] at hza
            let q := e0 ⟨qa.1, hqa_ne0⟩
            have hqv : qa.1 = v q := by simp [v, q]
            have hqx : q ≠ x := fun h => qa.2 (hqv.trans (h ▸ rfl))
            have hqa_eq : qa = ⟨v q, fun h => hqx (hv_inj h)⟩ := Subtype.ext hqv
            have hq_rc : q.1 = x.1 ∨ q.2 = x.2 := by
              have hnbq := hnb4 x ex hex q hqx
              rw [← hqa_eq, ex.apply_symm_apply] at hnbq
              rw [hza] at hnbq
              split_ifs at hnbq with h
              · exact Or.elim h (fun h1 => Or.inl h1.symm) (fun h2 => Or.inr h2.symm)
              · exact absurd hnbq (by decide)
            have hqy1 : T.val {v x, v q, v y} = 1 := by
              rw [hPsym] at hya
              have h1 := hex qa py
              rw [ex.apply_symm_apply, hya] at h1
              have hne : qa ≠ py := fun h => by
                have h2 := congr_arg ex h; rw [ex.apply_symm_apply] at h2
                rw [h2, hny] at hza; exact absurd hza (by decide)
              dsimp only [Sym3Tensor.link, py] at h1; rw [if_neg hne, hqv] at h1; exact h1
            have hqz1 : T.val {v x, v q, v z} = 1 := by
              rw [hPsym] at hza'
              have h1 := hex qa pz
              rw [ex.apply_symm_apply, hza'] at h1
              have hne : qa ≠ pz := fun h => by
                have h2 := congr_arg ex h; rw [ex.apply_symm_apply] at h2
                rw [h2, hnz] at hza; exact absurd hza (by decide)
              dsimp only [Sym3Tensor.link, pz] at h1; rw [if_neg hne, hqv] at h1; exact h1
            rw [hnon_nb y hy.1.symm hy.2.symm q hq_rc hqx] at hqy1
            rw [hnon_nb z hz.1.symm hz.2.symm q hq_rc hqx] at hqz1
            have hyq : (q.1 = x.1 ∧ q.2 ≠ y.2) ∨ (q.2 = x.2 ∧ q.1 ≠ y.1) := by
              split_ifs at hqy1 with h; exact h; exact absurd hqy1 (by decide)
            have hzq : (q.1 = x.1 ∧ q.2 ≠ z.2) ∨ (q.2 = x.2 ∧ q.1 ≠ z.1) := by
              split_ifs at hqz1 with h; exact h; exact absurd hqz1 (by decide)
            rcases hyq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hzq with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · right; exact hf3_eq x.2 y.2 z.2 q.2 hy.2 hz.2 (fun h => hqx (Prod.ext h1 h)) h2 h4
            · exact absurd (Prod.ext h1 h3) hqx
            · exact absurd (Prod.ext h3 h1) hqx
            · left; exact hf3_eq x.1 y.1 z.1 q.1 hy.1 hz.1 (fun h => hqx (Prod.ext h h1)) h2 h4
          · intro hyz_rc
            rcases hyz_rc with h1 | h2
            · -- y.1 = z.1 ≠ x.1: take q = (-x.1 - y.1, x.2)!
              let q : F3 × F3 := (-x.1 - y.1, x.2)
              have hqx : q ≠ x := fun h => by
                have := congr_arg Prod.fst h
                exact (by decide : ∀ a b : F3, a ≠ b → -a - b ≠ a) x.1 y.1 hy.1 this
              have hqy1 : q.1 ≠ y.1 := (by decide : ∀ a b : F3, a ≠ b → -a - b ≠ b) x.1 y.1 hy.1
              have hqz1 : q.1 ≠ z.1 := h1 ▸ hqy1
              have hqy_ne : q ≠ y := fun h => hy.2 (by simpa [q] using congr_arg Prod.snd h)
              have hqz_ne : q ≠ z := fun h => hz.2 (by simpa [q] using congr_arg Prod.snd h)
              let pq : {u : Fin 10 // u ≠ v x} := ⟨v q, fun h => hqx (hv_inj h)⟩
              refine ⟨ex pq, ?_, ?_, ?_⟩
              · simpa [z0, pq, q] using hnb4 x ex hex q hqx
              · rw [hPsym, ← hex pq py]; dsimp only [Sym3Tensor.link, pq, py]
                rw [if_neg (hval_ne _ _ hqy_ne), hnon_nb y hy.1.symm hy.2.symm q (Or.inr rfl) hqx]; simp [q, hqy1]
              · rw [hPsym, ← hex pq pz]; dsimp only [Sym3Tensor.link, pq, pz]
                rw [if_neg (hval_ne _ _ hqz_ne), hnon_nb z hz.1.symm hz.2.symm q (Or.inr rfl) hqx]; simp [q, hqz1]
            · -- y.2 = z.2 ≠ x.2: take q = (x.1, -x.2 - y.2)!
              let q : F3 × F3 := (x.1, -x.2 - y.2)
              have hqx : q ≠ x := fun h => by
                have := congr_arg Prod.snd h
                exact (by decide : ∀ a b : F3, a ≠ b → -a - b ≠ a) x.2 y.2 hy.2 this
              have hqy2 : q.2 ≠ y.2 := (by decide : ∀ a b : F3, a ≠ b → -a - b ≠ b) x.2 y.2 hy.2
              have hqz2 : q.2 ≠ z.2 := h2 ▸ hqy2
              have hqy_ne : q ≠ y := fun h => hy.1 (by simpa [q] using congr_arg Prod.fst h)
              have hqz_ne : q ≠ z := fun h => hz.1 (by simpa [q] using congr_arg Prod.fst h)
              let pq : {u : Fin 10 // u ≠ v x} := ⟨v q, fun h => hqx (hv_inj h)⟩
              refine ⟨ex pq, ?_, ?_, ?_⟩
              · simpa [z0, pq, q] using hnb4 x ex hex q hqx
              · rw [hPsym, ← hex pq py]; dsimp only [Sym3Tensor.link, pq, py]
                rw [if_neg (hval_ne _ _ hqy_ne), hnon_nb y hy.1.symm hy.2.symm q (Or.inl rfl) hqx]; simp [q, hqy2]
              · rw [hPsym, ← hex pq pz]; dsimp only [Sym3Tensor.link, pq, pz]
                rw [if_neg (hval_ne _ _ hqz_ne), hnon_nb z hz.1.symm hz.2.symm q (Or.inl rfl) hqx]; simp [q, hqz2]
        simp only [show ¬(x.1 = y.1 ∨ x.2 = y.2) from by push Not; exact hy,
          show ¬(z.1 = x.1 ∨ z.2 = x.2) from by push Not; exact ⟨hz.1.symm, hz.2.symm⟩, ↓reduceIte]
        by_cases hyz_rc : y.1 = z.1 ∨ y.2 = z.2
        · rw [if_pos hyz_rc, hna.mpr (hshare.mpr hyz_rc)]; decide
        · rw [if_neg hyz_rc]
          rcases T.pm _ (hcard3 x y z hxy hxz hyz) with h1 | hm1
          · exact absurd (hshare.mp (hna.mp h1)) hyz_rc
          · rw [hm1]; decide
    -- Deduce T.IsTwoGraph from hT_formula!
    refine ⟨htri1, fun Q hQ4 => ?_⟩
    have hsq1 : ∀ a : F3, a = 1 ∨ a = -1 → a * a = 1 := by decide
    by_cases hv0Q : v₀ ∈ Q
    · obtain ⟨x, y, z, hxy, hxz, hyz, hQer⟩ := Finset.card_eq_three.mp (show (Q.erase v₀).card = 3 by rw [Finset.card_erase_of_mem hv0Q, hQ4])
      have hxin : x ∈ Q.erase v₀ := by rw [hQer]; simp
      have hyin : y ∈ Q.erase v₀ := by rw [hQer]; simp
      have hzin : z ∈ Q.erase v₀ := by rw [hQer]; simp
      have hQeq : Q = {v₀, x, y, z} := by
        rw [← Finset.insert_erase hv0Q, hQer]
      rw [hQeq, prod_four_triples T v₀ x y z (Finset.ne_of_mem_erase hxin).symm (Finset.ne_of_mem_erase hyin).symm
        (Finset.ne_of_mem_erase hzin).symm hxy hxz hyz]
      let px := e0 ⟨x, Finset.ne_of_mem_erase hxin⟩
      let py := e0 ⟨y, Finset.ne_of_mem_erase hyin⟩
      let pz := e0 ⟨z, Finset.ne_of_mem_erase hzin⟩
      have hxv : x = v px := by simp [v, px]
      have hyv : y = v py := by simp [v, py]
      have hzv : z = v pz := by simp [v, pz]
      rw [hxv, hyv, hzv, hT_formula px py pz (fun h => hxy (by rw [hxv, hyv, h]))
        (fun h => hxz (by rw [hxv, hzv, h])) (fun h => hyz (by rw [hyv, hzv, h]))]
      have hswap1 : ({v₀, v pz, v px} : Finset (Fin 10)) = {v₀, v px, v pz} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      rw [hswap1]
      have s1 := hsq1 _ (T.pm {v₀, v px, v py} (by rw [Finset.card_insert_of_notMem (by simp [(hv_ne0 px).symm, (hv_ne0 py).symm]), Finset.card_pair (by rw [← hxv, ← hyv]; exact hxy)]))
      have s2 := hsq1 _ (T.pm {v₀, v py, v pz} (by rw [Finset.card_insert_of_notMem (by simp [(hv_ne0 py).symm, (hv_ne0 pz).symm]), Finset.card_pair (by rw [← hyv, ← hzv]; exact hyz)]))
      have s3 := hsq1 _ (T.pm {v₀, v px, v pz} (by rw [Finset.card_insert_of_notMem (by simp [(hv_ne0 px).symm, (hv_ne0 pz).symm]), Finset.card_pair (by rw [← hxv, ← hzv]; exact hxz)]))
      calc _ = (T.val {v₀, v px, v py} * T.val {v₀, v px, v py}) *
               (T.val {v₀, v px, v pz} * T.val {v₀, v px, v pz}) *
               (T.val {v₀, v py, v pz} * T.val {v₀, v py, v pz}) := by ring
        _ = 1 := by rw [s1, s2, s3]; ring
    · -- v₀ ∉ Q: write Q = {a, b, c, d}
      obtain ⟨a, haQ⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      obtain ⟨b, c, d, hbc, hbd, hcd, hQer⟩ := Finset.card_eq_three.mp (show (Q.erase a).card = 3 by rw [Finset.card_erase_of_mem haQ, hQ4])
      have hbin : b ∈ Q.erase a := by rw [hQer]; simp
      have hcin : c ∈ Q.erase a := by rw [hQer]; simp
      have hdin : d ∈ Q.erase a := by rw [hQer]; simp
      have hQeq : Q = {a, b, c, d} := by rw [← Finset.insert_erase haQ, hQer]
      have ha0 : a ≠ v₀ := fun h => hv0Q (h ▸ haQ)
      have hb0 : b ≠ v₀ := fun h => hv0Q (h ▸ Finset.mem_of_mem_erase hbin)
      have hc0 : c ≠ v₀ := fun h => hv0Q (h ▸ Finset.mem_of_mem_erase hcin)
      have hd0 : d ≠ v₀ := fun h => hv0Q (h ▸ Finset.mem_of_mem_erase hdin)
      rw [hQeq, prod_four_triples T a b c d (Finset.ne_of_mem_erase hbin).symm (Finset.ne_of_mem_erase hcin).symm
        (Finset.ne_of_mem_erase hdin).symm hbc hbd hcd]
      let pa := e0 ⟨a, ha0⟩; let pb := e0 ⟨b, hb0⟩; let pc := e0 ⟨c, hc0⟩; let pd := e0 ⟨d, hd0⟩
      have hav : a = v pa := by simp [v, pa]
      have hbv : b = v pb := by simp [v, pb]
      have hcv : c = v pc := by simp [v, pc]
      have hdv : d = v pd := by simp [v, pd]
      have hab' : pa ≠ pb := fun h => (Finset.ne_of_mem_erase hbin).symm (by rw [hav, hbv, h])
      have hac' : pa ≠ pc := fun h => (Finset.ne_of_mem_erase hcin).symm (by rw [hav, hcv, h])
      have had' : pa ≠ pd := fun h => (Finset.ne_of_mem_erase hdin).symm (by rw [hav, hdv, h])
      have hbc' : pb ≠ pc := fun h => hbc (by rw [hbv, hcv, h])
      have hbd' : pb ≠ pd := fun h => hbd (by rw [hbv, hdv, h])
      have hcd' : pc ≠ pd := fun h => hcd (by rw [hcv, hdv, h])
      rw [hav, hbv, hcv, hdv,
        hT_formula pa pb pc hab' hac' hbc', hT_formula pa pb pd hab' had' hbd',
        hT_formula pa pc pd hac' had' hcd', hT_formula pb pc pd hbc' hbd' hcd']
      have hsw : ∀ x y : F3 × F3, ({v₀, v y, v x} : Finset (Fin 10)) = {v₀, v x, v y} := fun x y => by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      rw [hsw pa pc, hsw pa pd, hsw pb pd]
      have sq := fun x y (hxy' : x ≠ y) => hsq1 _ (T.pm {v₀, v x, v y}
        (by rw [Finset.card_insert_of_notMem (by simp [(hv_ne0 x).symm, (hv_ne0 y).symm]),
                Finset.card_pair (by simp [hv_inj.eq_iff, hxy'])]))
      calc _ = (T.val {v₀, v pa, v pb} * T.val {v₀, v pa, v pb}) *
               (T.val {v₀, v pa, v pc} * T.val {v₀, v pa, v pc}) *
               (T.val {v₀, v pa, v pd} * T.val {v₀, v pa, v pd}) *
               (T.val {v₀, v pb, v pc} * T.val {v₀, v pb, v pc}) *
               (T.val {v₀, v pb, v pd} * T.val {v₀, v pb, v pd}) *
               (T.val {v₀, v pc, v pd} * T.val {v₀, v pc, v pd}) := by ring
        _ = 1 := by rw [sq pa pb hab', sq pa pc hac', sq pa pd had', sq pb pc hbc', sq pb pd hbd', sq pc pd hcd']; ring
  · right
    have hall_rc : (∀ r : F3, T.val {v (r, 0), v (r, 1), v (r, 2)} = -1) ∧
        (∀ c : F3, T.val {v (0, c), v (1, c), v (2, c)} = -1) := by
      have hcol : ∀ c : F3, T.val {v (0, c), v (1, c), v (2, c)} = -1 := fun c => by
        rw [← hrow_eq_col 0 c, hneg]
      exact ⟨fun r => by rw [hrow_eq_col r 0, hcol 0], hcol⟩
    intro x y z hx hy hz hxy hxz hyz h1 h2 h3
    let px := e0 ⟨x, hx⟩; let py := e0 ⟨y, hy⟩; let pz := e0 ⟨z, hz⟩
    have hxv : x = v px := by simp [v, px]
    have hyv : y = v py := by simp [v, py]
    have hzv : z = v pz := by simp [v, pz]
    rw [hxv, hyv] at h1; rw [hyv, hzv] at h2; rw [hzv, hxv] at h3; rw [hxv, hyv, hzv]
    rcases htri_rc px py pz (fun h => hxy (by rw [hxv, hyv, h]))
        (fun h => hxz (by rw [hxv, hzv, h])) (fun h => hyz (by rw [hyv, hzv, h])) h1 h2 h3 with ⟨r, hr⟩ | ⟨c, hc⟩
    · rw [hr, hall_rc.1 r]
    · rw [hc, hall_rc.2 c]

/-- **Lemma 4(a) (`lem:p9_tensor`, Two-Dichotomy 10-Vertex Lemma)**:
For every symmetric `{+1, -1}`-valued 3-tensor `T` on `Fin 10` whose every 1-link is isomorphic
to `P(9)`, either:
- Case 1: `(N₄, N₃, N₂, N₁, N₀) = (15, 0, 180, 0, 15)` and `T` is a 2-graph, OR
- Case 2: `(N₄, N₃, N₂, N₁, N₀) = (0, 60, 90, 60, 0)`. -/
theorem ten_vertex_paley_dichotomy (T : Sym3Tensor (Fin 10)) (hP : T.AllLinksPaley9) :
    ((T.Ncount 4 = 15 ∧ T.Ncount 3 = 0 ∧ T.Ncount 2 = 180 ∧ T.Ncount 1 = 0 ∧ T.Ncount 0 = 15) ∧
      T.IsTwoGraph) ∨
    (T.Ncount 4 = 0 ∧ T.Ncount 3 = 60 ∧ T.Ncount 2 = 90 ∧ T.Ncount 1 = 60 ∧ T.Ncount 0 = 0) := by
  obtain ⟨h43, h32, h21, h10⟩ := ten_vertex_double_count T hP
  rcases ten_vertex_base_constant T hP 0 with ⟨_, h2g⟩ | hneg0
  · -- Case 1: T is a 2-graph => every 4-subset has an EVEN number of (+1)-triples => N₃ = N₁ = 0!
    left
    have hodd_zero : ∀ k : ℕ, k = 3 ∨ k = 1 → T.Ncount k = 0 := by
      intro k hk
      rw [Sym3Tensor.Ncount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Q hQ hcnt
      have hQ4 : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
      have hprod := h2g Q hQ4
      -- Count (-1)-triples = 4 - k (odd), so product = (-1)^(4 - k) = -1 ≠ 1!
      have hsplit : ∏ E ∈ Q.powersetCard 3, T.val E =
          (∏ E ∈ (Q.powersetCard 3).filter (fun E => T.val E = 1), T.val E) *
          (∏ E ∈ (Q.powersetCard 3).filter (fun E => ¬(T.val E = 1)), T.val E) :=
        (Finset.prod_filter_mul_prod_filter_not (Q.powersetCard 3) (fun E => T.val E = 1) T.val).symm
      have hp1 : ∏ E ∈ (Q.powersetCard 3).filter (fun E => T.val E = 1), T.val E = 1 :=
        Finset.prod_eq_one fun E hE => (Finset.mem_filter.mp hE).2
      have hpm1 : ∏ E ∈ (Q.powersetCard 3).filter (fun E => ¬(T.val E = 1)), T.val E =
          (-1 : F3) ^ ((Q.powersetCard 3).filter (fun E => ¬(T.val E = 1))).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun E hE => ?_
        have hE' := Finset.mem_filter.mp hE
        rcases T.pm E (Finset.mem_powersetCard.mp hE'.1).2 with h1 | hm1
        · exact absurd h1 hE'.2
        · exact hm1
      have hcard_not : ((Q.powersetCard 3).filter (fun E => ¬(T.val E = 1))).card = 4 - k := by
        have hadd := Finset.card_filter_add_card_filter_not (s := Q.powersetCard 3) (p := fun E => T.val E = 1)
        rw [hcnt, Finset.card_powersetCard, hQ4] at hadd
        have : Nat.choose 4 3 = 4 := by decide
        omega
      rw [hsplit, hp1, one_mul, hpm1, hcard_not] at hprod
      rcases hk with rfl | rfl <;> exact absurd hprod (by decide)
    have hN3 := hodd_zero 3 (Or.inl rfl)
    have hN1 := hodd_zero 1 (Or.inr rfl)
    exact ⟨⟨by omega, hN3, by omega, hN1, by omega⟩, h2g⟩
  · -- Case 2: if any vertex v₀ had Case 1, T would be a 2-graph, contradicting hneg0!
    -- Wait: EVEN SIMPLER! If T.IsTwoGraph were true, then on any (+1,+1,+1)-triangle {x, y, z} of G_0,
    -- Q = {0, x, y, z} has 3 (+1)-triples and 1 (-1)-triple => product = -1 ≠ 1, contradiction!
    -- Therefore EVERY vertex v₀ : Fin 10 falls in the second branch of ten_vertex_base_constant!
    right
    have hall_neg : ∀ v₀ x y z : Fin 10, x ≠ v₀ → y ≠ v₀ → z ≠ v₀ → x ≠ y → x ≠ z → y ≠ z →
        T.val {v₀, x, y} = 1 → T.val {v₀, y, z} = 1 → T.val {v₀, z, x} = 1 → T.val {x, y, z} = -1 := by
      intro v₀
      rcases ten_vertex_base_constant T hP v₀ with ⟨_, h2g⟩ | hneg_v
      · exfalso
        -- In G_0, there exists a (+1,+1,+1)-triangle (since paley9_triangle_counts 3 = 6 > 0),
        -- wait: pick any row of G_0 via hP 0!
        obtain ⟨e0_raw, he0_raw⟩ := hP 0
        obtain ⟨eself, heself⟩ := paley9_self_complementary
        let e0 : {u : Fin 10 // u ≠ 0} ≃ F3 × F3 := e0_raw.trans eself
        let a := (e0.symm (0, 0)).1; let b := (e0.symm (0, 1)).1; let c := (e0.symm (0, 2)).1
        have ha0 : a ≠ 0 := (e0.symm (0, 0)).2
        have hb0 : b ≠ 0 := (e0.symm (0, 1)).2
        have hc0 : c ≠ 0 := (e0.symm (0, 2)).2
        have hab : a ≠ b := fun h => (by decide : ((0, 0) : F3 × F3) ≠ (0, 1)) (e0.symm.injective (Subtype.ext h))
        have hac : a ≠ c := fun h => (by decide : ((0, 0) : F3 × F3) ≠ (0, 2)) (e0.symm.injective (Subtype.ext h))
        have hbc : b ≠ c := fun h => (by decide : ((0, 1) : F3 × F3) ≠ (0, 2)) (e0.symm.injective (Subtype.ext h))
        have h1 : T.val {0, a, b} = 1 := by
          have := he0_raw (e0.symm (0, 0)) (e0.symm (0, 1))
          have hne : e0.symm (0, 0) ≠ e0.symm (0, 1) := fun h => hab (congr_arg Subtype.val h)
          simp only [Sym3Tensor.link, if_neg hne] at this
          have h2 : paley9 (e0_raw (e0.symm (0, 0))) (e0_raw (e0.symm (0, 1))) = -paley9 (0, 0) (0, 1) := by
            have hself := heself (e0_raw (e0.symm (0, 0))) (e0_raw (e0.symm (0, 1)))
            have hself' : paley9 (0, 0) (0, 1) = -paley9 (e0_raw (e0.symm (0, 0))) (e0_raw (e0.symm (0, 1))) := by
              simpa [e0] using hself
            rw [hself', neg_neg]
          rw [this, h2]; decide
        have h2 : T.val {0, b, c} = 1 := by
          have := he0_raw (e0.symm (0, 1)) (e0.symm (0, 2))
          have hne : e0.symm (0, 1) ≠ e0.symm (0, 2) := fun h => hbc (congr_arg Subtype.val h)
          simp only [Sym3Tensor.link, if_neg hne] at this
          have h2' : paley9 (e0_raw (e0.symm (0, 1))) (e0_raw (e0.symm (0, 2))) = -paley9 (0, 1) (0, 2) := by
            have hself := heself (e0_raw (e0.symm (0, 1))) (e0_raw (e0.symm (0, 2)))
            have hself' : paley9 (0, 1) (0, 2) = -paley9 (e0_raw (e0.symm (0, 1))) (e0_raw (e0.symm (0, 2))) := by
              simpa [e0] using hself
            rw [hself', neg_neg]
          rw [this, h2']; decide
        have h3 : T.val {0, c, a} = 1 := by
          have := he0_raw (e0.symm (0, 2)) (e0.symm (0, 0))
          have hne : e0.symm (0, 2) ≠ e0.symm (0, 0) := fun h => hac.symm (congr_arg Subtype.val h)
          simp only [Sym3Tensor.link, if_neg hne] at this
          have h2' : paley9 (e0_raw (e0.symm (0, 2))) (e0_raw (e0.symm (0, 0))) = -paley9 (0, 2) (0, 0) := by
            have hself := heself (e0_raw (e0.symm (0, 2))) (e0_raw (e0.symm (0, 0)))
            have hself' : paley9 (0, 2) (0, 0) = -paley9 (e0_raw (e0.symm (0, 2))) (e0_raw (e0.symm (0, 0))) := by
              simpa [e0] using hself
            rw [hself', neg_neg]
          rw [this, h2']; decide
        have hneg_abc := hneg0 a b c ha0 hb0 hc0 hab hac hbc h1 h2 h3
        have hQ4 : ({0, a, b, c} : Finset (Fin 10)).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [ha0.symm, hb0.symm, hc0.symm]),
              Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
        have hprod := h2g {0, a, b, c} hQ4
        rw [prod_four_triples T 0 a b c ha0.symm hb0.symm hc0.symm hab hac hbc] at hprod
        have hswap_ca : ({0, a, c} : Finset (Fin 10)) = {0, c, a} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
        rw [hswap_ca, h1, h2, h3, hneg_abc] at hprod
        exact absurd hprod (by decide)
      · exact hneg_v
    -- Therefore N₄ = 0!
    have hN4 : T.Ncount 4 = 0 := by
      rw [Sym3Tensor.Ncount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro Q hQ hcnt
      have hQ4 : Q.card = 4 := (Finset.mem_powersetCard.mp hQ).2
      have hall1 : ∀ E ∈ Q.powersetCard 3, T.val E = 1 := by
        have heq : (Q.powersetCard 3).filter (fun E => T.val E = 1) = Q.powersetCard 3 := by
          apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          rw [hcnt, Finset.card_powersetCard, hQ4]; decide
        intro E hE
        have hE' : E ∈ (Q.powersetCard 3).filter (fun E => T.val E = 1) := by rw [heq]; exact hE
        exact (Finset.mem_filter.mp hE').2
      obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
      obtain ⟨x, y, z, hxy, hxz, hyz, hQer⟩ := Finset.card_eq_three.mp (show (Q.erase v₀).card = 3 by rw [Finset.card_erase_of_mem hv₀, hQ4])
      have hxin : x ∈ Q.erase v₀ := by rw [hQer]; simp
      have hyin : y ∈ Q.erase v₀ := by rw [hQer]; simp
      have hzin : z ∈ Q.erase v₀ := by rw [hQer]; simp
      have hmem3 : ∀ a b c : Fin 10, a ∈ Q → b ∈ Q → c ∈ Q → a ≠ b → a ≠ c → b ≠ c → T.val {a, b, c} = 1 :=
        fun a b c ha hb hc hab hac hbc => hall1 {a, b, c} (Finset.mem_powersetCard.mpr
          ⟨by intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht; rcases ht with rfl | rfl | rfl <;> assumption,
           by rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]⟩)
      have hneg_xyz := hall_neg v₀ x y z (Finset.ne_of_mem_erase hxin) (Finset.ne_of_mem_erase hyin)
        (Finset.ne_of_mem_erase hzin) hxy hxz hyz
        (hmem3 v₀ x y hv₀ (Finset.mem_of_mem_erase hxin) (Finset.mem_of_mem_erase hyin) (Finset.ne_of_mem_erase hxin).symm (Finset.ne_of_mem_erase hyin).symm hxy)
        (hmem3 v₀ y z hv₀ (Finset.mem_of_mem_erase hyin) (Finset.mem_of_mem_erase hzin) (Finset.ne_of_mem_erase hyin).symm (Finset.ne_of_mem_erase hzin).symm hyz)
        (hmem3 v₀ z x hv₀ (Finset.mem_of_mem_erase hzin) (Finset.mem_of_mem_erase hxin) (Finset.ne_of_mem_erase hzin).symm (Finset.ne_of_mem_erase hxin).symm hxz.symm)
      have hpos_xyz := hmem3 x y z (Finset.mem_of_mem_erase hxin) (Finset.mem_of_mem_erase hyin) (Finset.mem_of_mem_erase hzin) hxy hxz hyz
      rw [hpos_xyz] at hneg_xyz
      exact absurd hneg_xyz (by decide)
    exact ⟨hN4, by omega, by omega, by omega, by omega⟩

/-- A symmetric `{+1, -1}`-valued 4-tensor on `Finset α` of cardinality 4. -/
structure Sym4Tensor (α : Type*) [DecidableEq α] where
  val : Finset α → F3
  pm : ∀ Q : Finset α, Q.card = 4 → val Q = 1 ∨ val Q = -1

/-- The 1-link of a 4-tensor `c` at vertex `a`: a 3-tensor on `{u // u ≠ a}`. -/
def Sym4Tensor.link1 {α : Type*} [DecidableEq α] (c : Sym4Tensor α) (a : α) :
    Sym3Tensor {u : α // u ≠ a} where
  val E := c.val (insert a (E.image Subtype.val))
  pm E hE := by
    apply c.pm
    have ha_not : a ∉ E.image Subtype.val := by
      intro h; rcases Finset.mem_image.mp h with ⟨x, _, hx⟩; exact x.2 hx
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_image_of_injective _ Subtype.val_injective, hE]

/-- Transport a 3-tensor along an equivalence `α ≃ β`. -/
def Sym3Tensor.reindex {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (T : Sym3Tensor α) : Sym3Tensor β where
  val E := T.val (E.image e.symm)
  pm E hE := T.pm _ (by rw [Finset.card_image_of_injective _ e.symm.injective, hE])

/-- **Lemma 4(b) (`lem:p9_tensor`, 11-Vertex `P(9)` Obstruction)**:
No symmetric `{+1, -1}`-valued 4-tensor `c` on `Fin 11` has every 2-link isomorphic to `P(9)`. -/
theorem eleven_vertex_paley_obstruction (c : Sym4Tensor (Fin 11))
    (hP : ∀ a b : Fin 11, a ≠ b →
      ∃ e : {u : Fin 11 // u ≠ a ∧ u ≠ b} ≃ F3 × F3,
        ∀ x y : {u : Fin 11 // u ≠ a ∧ u ≠ b},
          (if x = y then (0 : F3) else c.val {a, b, x.1, y.1}) = paley9 (e x) (e y)) :
    False := by
  let ea (a : Fin 11) : {u : Fin 11 // u ≠ a} ≃ Fin 10 :=
    Fintype.equivFinOfCardEq (by simp)
  let Ta (a : Fin 11) : Sym3Tensor (Fin 10) := (c.link1 a).reindex (ea a)
  -- Every 1-link Ta a has all its 1-links isomorphic to P(9)
  have hTa_paley : ∀ a : Fin 11, (Ta a).AllLinksPaley9 := by
    intro a i
    let b := ((ea a).symm i).1
    have hba : b ≠ a := ((ea a).symm i).2
    obtain ⟨eab, heab⟩ := hP a b hba.symm
    let φ : {j : Fin 10 // j ≠ i} ≃ {u : Fin 11 // u ≠ a ∧ u ≠ b} :=
      { toFun := fun j => ⟨((ea a).symm j.1).1, ((ea a).symm j.1).2,
          fun h => j.2 ((ea a).symm.injective (Subtype.ext h))⟩
        invFun := fun u => ⟨ea a ⟨u.1, u.2.1⟩, fun h => u.2.2 (by
          have : (⟨u.1, u.2.1⟩ : {x : Fin 11 // x ≠ a}) = (ea a).symm i := by
            rw [← h, Equiv.symm_apply_apply]
          exact congr_arg Subtype.val this)⟩
        left_inv := fun j => Subtype.ext (by simp)
        right_inv := fun u => Subtype.ext (by simp) }
    refine ⟨φ.trans eab, fun x y => ?_⟩
    simp only [Equiv.trans_apply, ← heab (φ x) (φ y)]
    by_cases hxy : x = y
    · subst hxy; simp [Sym3Tensor.link]
    · have hφxy : φ x ≠ φ y := fun h => hxy (φ.injective h)
      simp only [Sym3Tensor.link, if_neg hxy, if_neg hφxy, Ta, Sym3Tensor.reindex, Sym4Tensor.link1]
      congr 1
      ext z
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_singleton, φ, Equiv.coe_fn_mk, b]
      constructor
      · rintro (rfl | ⟨u, ⟨w, (rfl | rfl | rfl), rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · right; exact ⟨(ea a).symm i, ⟨i, Or.inl rfl, rfl⟩, rfl⟩
        · right; exact ⟨(ea a).symm x.1, ⟨x.1, Or.inr (Or.inl rfl), rfl⟩, rfl⟩
        · right; exact ⟨(ea a).symm y.1, ⟨y.1, Or.inr (Or.inr rfl), rfl⟩, rfl⟩
  -- For each a : Fin 11, Ta a is Type 1 or Type 2 by ten_vertex_paley_dichotomy
  have hdich : ∀ a : Fin 11,
      ((Ta a).Ncount 4 = 15 ∧ (Ta a).Ncount 3 = 0 ∧ (Ta a).Ncount 2 = 180 ∧
       (Ta a).Ncount 1 = 0 ∧ (Ta a).Ncount 0 = 15) ∨
      ((Ta a).Ncount 4 = 0 ∧ (Ta a).Ncount 3 = 60 ∧ (Ta a).Ncount 2 = 90 ∧
       (Ta a).Ncount 1 = 60 ∧ (Ta a).Ncount 0 = 0) := fun a => by
    rcases ten_vertex_paley_dichotomy (Ta a) (hTa_paley a) with ⟨h1, _⟩ | h2
    · exact Or.inl h1
    · exact Or.inr h2
  -- Define M k = number of 5-subsets F ⊆ Fin 11 with exactly k (+1)-valued 4-subsets
  let M (k : ℕ) : ℕ :=
    ((Finset.univ.powersetCard 5).filter (fun F : Finset (Fin 11) =>
      ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card = k)).card
  -- For each a : Fin 11 and m : ℕ, (Ta a).Ncount m equals the number of 5-subsets F containing a
  -- such that the 4-subsets of F containing a have m (+1)-values
  have hTa_Ncount : ∀ (a : Fin 11) (m : ℕ),
      (Ta a).Ncount m = ((Finset.univ.powersetCard 5).filter (fun F : Finset (Fin 11) =>
        a ∈ F ∧ ((F.powersetCard 4).filter (fun Q => a ∈ Q ∧ c.val Q = 1)).card = m)).card := by
    intro a m
    refine Finset.card_bij
      (fun Q _ => insert a (Q.image (fun i => ((ea a).symm i).1)))
      ?_ ?_ ?_
    · intro Q hQ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
      obtain ⟨⟨_, hQ4⟩, hQm⟩ := hQ
      have ha_not : a ∉ Q.image (fun i => ((ea a).symm i).1) := by
        intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact ((ea a).symm i).2 hi
      have hinj : Function.Injective (fun i : Fin 10 => ((ea a).symm i).1) :=
        fun i j h => (ea a).symm.injective (Subtype.ext h)
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem ha_not, Finset.card_image_of_injective _ hinj, hQ4]⟩,
        Finset.mem_insert_self a _, ?_⟩
      rw [← hQm]
      symm
      refine Finset.card_bij
        (fun E _ => insert a (E.image (fun i => ((ea a).symm i).1)))
        ?_ ?_ ?_
      · intro E hE
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
        obtain ⟨⟨hEQ, hE3⟩, hE1⟩ := hE
        have ha_notE : a ∉ E.image (fun i => ((ea a).symm i).1) := by
          intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact ((ea a).symm i).2 hi
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem ha_notE, Finset.card_image_of_injective _ hinj, hE3]⟩,
          Finset.mem_insert_self a _, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with hz' | hz'
          · rw [hz']; exact Finset.mem_insert_self a _
          · rcases Finset.mem_image.mp hz' with ⟨i, hi, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hEQ hi))
        · have hset : insert a (E.image (fun i => ((ea a).symm i).1)) =
              insert a ((E.image (ea a).symm).image Subtype.val) := by
            rw [Finset.image_image]; rfl
          rw [hset]; exact hE1
      · intro E₁ hE₁ E₂ hE₂ heq
        ext i
        have hmem : ∀ E : Finset (Fin 10), ((ea a).symm i).1 ∈ insert a (E.image (fun j => ((ea a).symm j).1)) ↔ i ∈ E := by
          intro E
          simp only [Finset.mem_insert, Finset.mem_image, ((ea a).symm i).2, false_or]
          constructor
          · rintro ⟨j, hj, hij⟩; exact (hinj hij) ▸ hj
          · intro hi; exact ⟨i, hi, rfl⟩
        rw [← hmem E₁, ← hmem E₂, heq]
      · intro R hR
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
        obtain ⟨⟨hRF, hR4⟩, haR, hR1⟩ := hR
        let E : Finset (Fin 10) := (R.erase a).attach.image (fun x => ea a ⟨x.1, Finset.ne_of_mem_erase x.2⟩)
        have hR_eq : insert a (E.image (fun i => ((ea a).symm i).1)) = R := by
          ext z
          simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro (hz | ⟨i, ⟨w, hw, rfl⟩, hz⟩)
            · rw [hz]; exact haR
            · simp only [Equiv.symm_apply_apply] at hz; rw [← hz]; exact Finset.mem_of_mem_erase hw
          · intro hz
            by_cases hza : z = a
            · exact Or.inl hza
            · right; exact ⟨ea a ⟨z, hza⟩, ⟨z, Finset.mem_erase.mpr ⟨hza, hz⟩, rfl⟩, by simp⟩
        refine ⟨E, ?_, hR_eq⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
          have hxF := hRF (Finset.mem_of_mem_erase x.2)
          rcases Finset.mem_insert.mp hxF with hx_eq | hx_img
          · exact absurd hx_eq (Finset.ne_of_mem_erase x.2)
          · rcases Finset.mem_image.mp hx_img with ⟨j, hj, hji⟩
            have : (⟨x.1, Finset.ne_of_mem_erase x.2⟩ : {u : Fin 11 // u ≠ a}) = (ea a).symm j :=
              Subtype.ext hji.symm
            rw [this, Equiv.apply_symm_apply]; exact hj
        · have hinj' : Function.Injective (fun x : {y // y ∈ R.erase a} => ea a ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := fun x y h => Subtype.ext (congr_arg (fun z : {u : Fin 11 // u ≠ a} => z.1) ((ea a).injective h))
          rw [Finset.card_image_of_injective _ hinj',
            Finset.card_attach, Finset.card_erase_of_mem haR, hR4]
        · show c.val (insert a ((E.image (ea a).symm).image Subtype.val)) = 1
          have hset : insert a ((E.image (ea a).symm).image Subtype.val) = R := by rw [Finset.image_image]; exact hR_eq
          rw [hset]; exact hR1
    · intro Q₁ _ Q₂ _ heq
      have hinj : Function.Injective (fun i : Fin 10 => ((ea a).symm i).1) :=
        fun i j h => (ea a).symm.injective (Subtype.ext h)
      ext i
      have hmem : ∀ Q : Finset (Fin 10), ((ea a).symm i).1 ∈ insert a (Q.image (fun j => ((ea a).symm j).1)) ↔ i ∈ Q := by
        intro Q
        simp only [Finset.mem_insert, Finset.mem_image, ((ea a).symm i).2, false_or]
        constructor
        · rintro ⟨j, hj, hij⟩; exact (hinj hij) ▸ hj
        · intro hi; exact ⟨i, hi, rfl⟩
      rw [← hmem Q₁, ← hmem Q₂, heq]
    · intro F hF
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hF
      obtain ⟨⟨_, hF5⟩, haF, hFm⟩ := hF
      let Q : Finset (Fin 10) := (F.erase a).attach.image (fun x => ea a ⟨x.1, Finset.ne_of_mem_erase x.2⟩)
      have hF_eq : insert a (Q.image (fun i => ((ea a).symm i).1)) = F := by
        ext z
        simp only [Q, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro (hz | ⟨i, ⟨w, hw, rfl⟩, hz⟩)
          · rw [hz]; exact haF
          · simp only [Equiv.symm_apply_apply] at hz; rw [← hz]; exact Finset.mem_of_mem_erase hw
        · intro hz
          by_cases hza : z = a
          · exact Or.inl hza
          · right; exact ⟨ea a ⟨z, hza⟩, ⟨z, Finset.mem_erase.mpr ⟨hza, hz⟩, rfl⟩, by simp⟩
      have hQ4 : Q.card = 4 := by
        have hinj' : Function.Injective (fun x : {y // y ∈ F.erase a} => ea a ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := fun x y h => Subtype.ext (congr_arg (fun z : {u : Fin 11 // u ≠ a} => z.1) ((ea a).injective h))
        rw [Finset.card_image_of_injective _ hinj',
          Finset.card_attach, Finset.card_erase_of_mem haF, hF5]
      refine ⟨Q, ?_, hF_eq⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hQ4⟩, ?_⟩
      rw [← hFm, ← hF_eq]
      have hinj : Function.Injective (fun i : Fin 10 => ((ea a).symm i).1) :=
        fun i j h => (ea a).symm.injective (Subtype.ext h)
      refine Finset.card_bij
        (fun E _ => insert a (E.image (fun i => ((ea a).symm i).1)))
        ?_ ?_ ?_
      · intro E hE
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hE
        obtain ⟨⟨hEQ, hE3⟩, hE1⟩ := hE
        have ha_notE : a ∉ E.image (fun i => ((ea a).symm i).1) := by
          intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact ((ea a).symm i).2 hi
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, by rw [Finset.card_insert_of_notMem ha_notE, Finset.card_image_of_injective _ hinj, hE3]⟩,
          Finset.mem_insert_self a _, ?_⟩
        · intro z hz
          rcases Finset.mem_insert.mp hz with hz' | hz'
          · rw [hz']; exact Finset.mem_insert_self a _
          · rcases Finset.mem_image.mp hz' with ⟨i, hi, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hEQ hi))
        · have hset : insert a (E.image (fun i => ((ea a).symm i).1)) =
              insert a ((E.image (ea a).symm).image Subtype.val) := by
            rw [Finset.image_image]; rfl
          rw [hset]; exact hE1
      · intro E₁ _ E₂ _ heq
        ext i
        have hmem : ∀ E : Finset (Fin 10), ((ea a).symm i).1 ∈ insert a (E.image (fun j => ((ea a).symm j).1)) ↔ i ∈ E := by
          intro E
          simp only [Finset.mem_insert, Finset.mem_image, ((ea a).symm i).2, false_or]
          constructor
          · rintro ⟨j, hj, hij⟩; exact (hinj hij) ▸ hj
          · intro hi; exact ⟨i, hi, rfl⟩
        rw [← hmem E₁, ← hmem E₂, heq]
      · intro R hR
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
        obtain ⟨⟨hRF, hR4⟩, haR, hR1⟩ := hR
        let E : Finset (Fin 10) := (R.erase a).attach.image (fun x => ea a ⟨x.1, Finset.ne_of_mem_erase x.2⟩)
        have hR_eq : insert a (E.image (fun i => ((ea a).symm i).1)) = R := by
          ext z
          simp only [E, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro (hz | ⟨i, ⟨w, hw, rfl⟩, hz⟩)
            · rw [hz]; exact haR
            · simp only [Equiv.symm_apply_apply] at hz; rw [← hz]; exact Finset.mem_of_mem_erase hw
          · intro hz
            by_cases hza : z = a
            · exact Or.inl hza
            · right; exact ⟨ea a ⟨z, hza⟩, ⟨z, Finset.mem_erase.mpr ⟨hza, hz⟩, rfl⟩, by simp⟩
        refine ⟨E, ?_, hR_eq⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i hi
          rcases Finset.mem_image.mp hi with ⟨x, _, rfl⟩
          have hxF := hRF (Finset.mem_of_mem_erase x.2)
          rcases Finset.mem_insert.mp hxF with hx_eq | hx_img
          · exact absurd hx_eq (Finset.ne_of_mem_erase x.2)
          · rcases Finset.mem_image.mp hx_img with ⟨j, hj, hji⟩
            have : (⟨x.1, Finset.ne_of_mem_erase x.2⟩ : {u : Fin 11 // u ≠ a}) = (ea a).symm j :=
              Subtype.ext hji.symm
            rw [this, Equiv.apply_symm_apply]; exact hj
        · have hinj' : Function.Injective (fun x : {y // y ∈ R.erase a} => ea a ⟨x.1, Finset.ne_of_mem_erase x.2⟩) := fun x y h => Subtype.ext (congr_arg (fun z : {u : Fin 11 // u ≠ a} => z.1) ((ea a).injective h))
          rw [Finset.card_image_of_injective _ hinj',
            Finset.card_attach, Finset.card_erase_of_mem haR, hR4]
        · show c.val (insert a ((E.image (ea a).symm).image Subtype.val)) = 1
          have hset : insert a ((E.image (ea a).symm).image Subtype.val) = R := by rw [Finset.image_image]; exact hR_eq
          rw [hset]; exact hR1
  -- Double count pairs (a, F) with a ∈ F, |F| = 5, and #{Q ⊂ F : a ∈ Q, c(Q)=1} = m
  have hdouble : ∀ m : ℕ, m ≤ 4 →
      (5 - m) * M m + (m + 1) * M (m + 1) = ∑ a : Fin 11, (Ta a).Ncount m := by
    intro m hm
    have hrhs : ∑ a : Fin 11, (Ta a).Ncount m =
        ∑ F ∈ Finset.univ.powersetCard 5,
          (F.filter (fun a => ((F.powersetCard 4).filter (fun Q => a ∈ Q ∧ c.val Q = 1)).card = m)).card := by
      simp_rw [hTa_Ncount, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun F _ => ?_
      have hf : (Finset.univ : Finset (Fin 11)).filter (fun a => a ∈ F) = F := by ext x; simp
      rw [← hf, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => by by_cases haF : a ∈ F <;> simp [haF]
    rw [hrhs]
    have hF_contrib : ∀ F : Finset (Fin 11), F.card = 5 →
        (F.filter (fun a => ((F.powersetCard 4).filter (fun Q => a ∈ Q ∧ c.val Q = 1)).card = m)).card =
        (if ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card = m then
          5 - ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card else 0) +
        (if ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card = m + 1 then
          ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card else 0) := by
      intro F hF5
      set S1 := (F.powersetCard 4).filter (fun Q => c.val Q = 1)
      set k := S1.card
      have ha_cnt : ∀ a ∈ F,
          ((F.powersetCard 4).filter (fun Q => a ∈ Q ∧ c.val Q = 1)).card =
          if F.erase a ∈ S1 then k - 1 else k := by
        intro a ha
        have hfilt : (F.powersetCard 4).filter (fun Q => a ∈ Q ∧ c.val Q = 1) = S1.erase (F.erase a) := by
          ext Q; simp only [S1, Finset.mem_filter, Finset.mem_erase, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hQF, hQ4⟩, haQ, hQ1⟩
            refine ⟨fun heq => Finset.notMem_erase a F (heq ▸ haQ), ⟨hQF, hQ4⟩, hQ1⟩
          · rintro ⟨hne, ⟨hQF, hQ4⟩, hQ1⟩
            refine ⟨⟨hQF, hQ4⟩, ?_, hQ1⟩
            by_contra ha_not
            apply hne
            apply Finset.eq_of_subset_of_card_le
            · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => ha_not (h ▸ hx), hQF hx⟩
            · rw [Finset.card_erase_of_mem ha, hF5, hQ4]
        rw [hfilt]
        by_cases hmem : F.erase a ∈ S1
        · rw [if_pos hmem, Finset.card_erase_of_mem hmem]
        · rw [if_neg hmem, Finset.erase_eq_of_notMem hmem]
      have hbij_S1 : (F.filter (fun a => F.erase a ∈ S1)).card = k := by
        refine Finset.card_bij (fun a _ => F.erase a) ?_ ?_ ?_
        · intro a ha; exact (Finset.mem_filter.mp ha).2
        · intro a₁ ha₁ a₂ ha₂ heq
          by_contra hne
          have : a₁ ∈ F.erase a₂ := Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp ha₁).1⟩
          rw [← heq] at this; exact Finset.notMem_erase a₁ F this
        · intro Q hQ
          have hQF := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).1
          have hQ4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hQ).1).2
          have hdiff : (F \ Q).card = 1 := by rw [Finset.card_sdiff_of_subset hQF, hF5, hQ4]
          obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hdiff
          have haF : a ∈ F := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
          have haQ : a ∉ Q := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
          have hQeq : F.erase a = Q := by
            apply (Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_erase_of_mem haF, hF5, hQ4])).symm
            intro x hx; exact Finset.mem_erase.mpr ⟨fun h => haQ (h ▸ hx), hQF hx⟩
          exact ⟨a, Finset.mem_filter.mpr ⟨haF, hQeq ▸ hQ⟩, hQeq⟩
      have hbij_not : (F.filter (fun a => F.erase a ∉ S1)).card = 5 - k := by
        have := Finset.card_filter_add_card_filter_not (s := F) (p := fun a => F.erase a ∈ S1)
        rw [hbij_S1, hF5] at this; omega
      by_cases hkm : k = m
      · have hkm1 : k ≠ m + 1 := by omega
        rw [if_pos hkm, if_neg hkm1, add_zero, ← hbij_not]
        congr 1; ext a; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨ha, hcnt⟩
          rw [ha_cnt a ha] at hcnt
          refine ⟨ha, fun hmem => ?_⟩
          rw [if_pos hmem] at hcnt
          have : k = 0 := by omega
          have := Finset.card_pos.mpr ⟨F.erase a, hmem⟩
          omega
        · rintro ⟨ha, hnot⟩; exact ⟨ha, by rw [ha_cnt a ha, if_neg hnot, hkm]⟩
      · by_cases hkm1 : k = m + 1
        · rw [if_neg hkm, if_pos hkm1, zero_add, ← hbij_S1]
          congr 1; ext a; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨ha, hcnt⟩
            rw [ha_cnt a ha] at hcnt
            refine ⟨ha, ?_⟩; by_contra hnot; rw [if_neg hnot] at hcnt; omega
          · rintro ⟨ha, hmem⟩; exact ⟨ha, by rw [ha_cnt a ha, if_pos hmem]; omega⟩
        · rw [if_neg hkm, if_neg hkm1, add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha hcnt; rw [ha_cnt a ha] at hcnt; split_ifs at hcnt <;> omega
    rw [Finset.sum_congr rfl (fun F hF => hF_contrib F (Finset.mem_powersetCard.mp hF).2),
      Finset.sum_add_distrib]
    have h1 : ∑ F ∈ Finset.univ.powersetCard 5,
        (if ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card = m then
          5 - ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card else 0) =
        (5 - m) * M m := by
      rw [← Finset.sum_filter]
      calc _ = ∑ _F ∈ (Finset.univ.powersetCard 5).filter (fun F =>
              ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card = m), (5 - m) :=
            Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2])
        _ = (5 - m) * M m := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ F ∈ Finset.univ.powersetCard 5,
        (if ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card = m + 1 then
          ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card else 0) =
        (m + 1) * M (m + 1) := by
      rw [← Finset.sum_filter]
      calc _ = ∑ _F ∈ (Finset.univ.powersetCard 5).filter (fun F =>
              ((F.powersetCard 4).filter (fun Q => c.val Q = 1)).card = m + 1), (m + 1) :=
            Finset.sum_congr rfl (fun F hF => by rw [(Finset.mem_filter.mp hF).2])
        _ = (m + 1) * M (m + 1) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h1, h2]
  -- Let T1 = {a : Fin 11 | (Ta a).Ncount 4 = 15}, s₁ = T1.card, s₂ = 11 - s₁
  let T1 : Finset (Fin 11) := Finset.univ.filter (fun a => (Ta a).Ncount 4 = 15)
  set s₁ := T1.card
  have hs₁_le : s₁ ≤ 11 := by
    calc s₁ ≤ (Finset.univ : Finset (Fin 11)).card := Finset.card_filter_le _ _
      _ = 11 := by simp
  set s₂ := 11 - s₁
  have hsum_N : ∀ m : ℕ, m ≤ 4 →
      ∑ a : Fin 11, (Ta a).Ncount m =
        (match m with | 4 => 15 | 3 => 0 | 2 => 180 | 1 => 0 | 0 => 15 | _ => 0) * s₁ +
        (match m with | 4 => 0 | 3 => 60 | 2 => 90 | 1 => 60 | 0 => 0 | _ => 0) * s₂ := by
    intro m hm
    have hsplit : ∑ a : Fin 11, (Ta a).Ncount m =
        (∑ a ∈ T1, (Ta a).Ncount m) + (∑ a ∈ Finset.univ.filter (fun a => ¬((Ta a).Ncount 4 = 15)), (Ta a).Ncount m) := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => (Ta a).Ncount 4 = 15) _).symm
    have hcard_not : (Finset.univ.filter (fun a : Fin 11 => ¬((Ta a).Ncount 4 = 15))).card = s₂ := by
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 11)))
        (p := fun a => (Ta a).Ncount 4 = 15)
      simp only [Finset.card_univ, Fintype.card_fin] at hadd
      change s₁ + (Finset.univ.filter (fun a : Fin 11 => ¬((Ta a).Ncount 4 = 15))).card = 11 at hadd
      omega
    rw [hsplit]
    have hA : ∑ a ∈ T1, (Ta a).Ncount m =
        (match m with | 4 => 15 | 3 => 0 | 2 => 180 | 1 => 0 | 0 => 15 | _ => 0) * s₁ := by
      calc ∑ a ∈ T1, (Ta a).Ncount m
          = ∑ _a ∈ T1, (match m with | 4 => 15 | 3 => 0 | 2 => 180 | 1 => 0 | 0 => 15 | _ => 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha1 : (Ta a).Ncount 4 = 15 := (Finset.mem_filter.mp ha).2
            rcases hdich a with ⟨h4, h3, h2, h1, h0⟩ | ⟨h4, _, _, _, _⟩
            · interval_cases m <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
            · omega
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hB : ∑ a ∈ Finset.univ.filter (fun a : Fin 11 => ¬((Ta a).Ncount 4 = 15)), (Ta a).Ncount m =
        (match m with | 4 => 0 | 3 => 60 | 2 => 90 | 1 => 60 | 0 => 0 | _ => 0) * s₂ := by
      calc ∑ a ∈ Finset.univ.filter (fun a : Fin 11 => ¬((Ta a).Ncount 4 = 15)), (Ta a).Ncount m
          = ∑ _a ∈ Finset.univ.filter (fun a : Fin 11 => ¬((Ta a).Ncount 4 = 15)),
              (match m with | 4 => 0 | 3 => 60 | 2 => 90 | 1 => 60 | 0 => 0 | _ => 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            have ha2 : (Ta a).Ncount 4 ≠ 15 := (Finset.mem_filter.mp ha).2
            rcases hdich a with ⟨h4, _, _, _, _⟩ | ⟨h4, h3, h2, h1, h0⟩
            · exact absurd h4 ha2
            · interval_cases m <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
        _ = _ := by rw [Finset.sum_const, hcard_not, smul_eq_mul, mul_comm]
    rw [hA, hB]; interval_cases m <;> rfl
  have e4 := hdouble 4 (by omega); rw [hsum_N 4 (by omega)] at e4
  have e3 := hdouble 3 (by omega); rw [hsum_N 3 (by omega)] at e3
  have e2 := hdouble 2 (by omega); rw [hsum_N 2 (by omega)] at e2
  have e1 := hdouble 1 (by omega); rw [hsum_N 1 (by omega)] at e1
  have e0 := hdouble 0 (by omega); rw [hsum_N 0 (by omega)] at e0
  simp only [Nat.reduceAdd, Nat.reduceSub] at e4 e3 e2 e1 e0
  -- Arithmetic forces s₁ = 3, s₂ = 8, and M 5 + M 0 = 12 > 0!
  have hs₁_eq : s₁ = 3 := by omega
  have hM50_pos : 0 < M 5 + M 0 := by omega
  -- Any F counted by M 5 or M 0 has all 5 of its vertices in T1, forcing 5 ≤ s₁ = 3!
  have hM5_or_M0 : 0 < M 5 ∨ 0 < M 0 := by omega
  rcases hM5_or_M0 with hM5 | hM0
  · obtain ⟨F, hF⟩ := Finset.card_pos.mp hM5
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hF
    obtain ⟨⟨_, hF5⟩, hFcnt⟩ := hF
    have hF_sub : F ⊆ T1 := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ?_⟩
      -- Every 4-subset of F has c.val Q = 1, so F itself contributes to (Ta a).Ncount 4 > 0!
      have hpos : 0 < (Ta a).Ncount 4 := by
        rw [hTa_Ncount a 4]
        refine Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF5⟩, ha, ?_⟩⟩
        have hall1 : ∀ Q ∈ F.powersetCard 4, c.val Q = 1 := by
          have heq : (F.powersetCard 4).filter (fun Q => c.val Q = 1) = F.powersetCard 4 := by
            apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            rw [hFcnt, Finset.card_powersetCard, hF5]; decide
          intro Q hQ
          have hQ' : Q ∈ (F.powersetCard 4).filter (fun Q => c.val Q = 1) := by rw [heq]; exact hQ
          exact (Finset.mem_filter.mp hQ').2
        have hfilt : (F.powersetCard 4).filter (fun Q => a ∈ Q ∧ c.val Q = 1) = (F.powersetCard 4).erase (F.erase a) := by
          ext Q; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_powersetCard]
          constructor
          · rintro ⟨⟨hQF, hQ4⟩, haQ, _⟩
            exact ⟨fun heq => Finset.notMem_erase a F (heq ▸ haQ), hQF, hQ4⟩
          · rintro ⟨hne, hQF, hQ4⟩
            refine ⟨⟨hQF, hQ4⟩, ?_, hall1 Q (Finset.mem_powersetCard.mpr ⟨hQF, hQ4⟩)⟩
            by_contra ha_not
            apply hne
            apply Finset.eq_of_subset_of_card_le
            · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => ha_not (h ▸ hx), hQF hx⟩
            · rw [Finset.card_erase_of_mem ha, hF5, hQ4]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_powersetCard.mpr ⟨Finset.erase_subset a F, by rw [Finset.card_erase_of_mem ha, hF5]⟩),
          Finset.card_powersetCard, hF5]; decide
      rcases hdich a with ⟨h4, _, _, _, _⟩ | ⟨h4, _, _, _, _⟩
      · exact h4
      · omega
    have hcard_le := Finset.card_le_card hF_sub
    omega
  · obtain ⟨F, hF⟩ := Finset.card_pos.mp hM0
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hF
    obtain ⟨⟨_, hF5⟩, hFcnt⟩ := hF
    have hF_sub : F ⊆ T1 := by
      intro a ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ a, ?_⟩
      -- Every 4-subset of F has c.val Q ≠ 1, so F itself contributes to (Ta a).Ncount 0 > 0!
      have hpos : 0 < (Ta a).Ncount 0 := by
        rw [hTa_Ncount a 0]
        refine Finset.card_pos.mpr ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF5⟩, ha, ?_⟩⟩
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro Q hQ ⟨_, hQ1⟩
        have hmem : Q ∈ (F.powersetCard 4).filter (fun Q => c.val Q = 1) := Finset.mem_filter.mpr ⟨hQ, hQ1⟩
        rw [Finset.card_eq_zero.mp hFcnt] at hmem
        exact Finset.notMem_empty Q hmem
      rcases hdich a with ⟨h4, _, _, _, _⟩ | ⟨_, _, _, _, h0⟩
      · exact h4
      · omega
    have hcard_le := Finset.card_le_card hF_sub
    omega

/-- **Lemma 4(b) (`lem:p9_tensor`, General `N ≥ 5` Remark)**:
For every `N ≥ 5`, any symmetric `{+1, -1}`-valued 4-tensor `c` on `Fin N` whose every 1-link
is a 2-graph is constant on all 4-subsets of `Fin N`. -/
theorem four_tensor_two_graph_constant {N : ℕ} (hN : 5 ≤ N) (c : Sym4Tensor (Fin N))
    (h2g : ∀ a : Fin N, (c.link1 a).IsTwoGraph) :
    ∀ Q₁ Q₂ : Finset (Fin N), Q₁.card = 4 → Q₂.card = 4 → c.val Q₁ = c.val Q₂ := by
  -- First show that for any 5-subset F and any a, b ∈ F, c(F \ {a}) = c(F \ {b})!
  have hadj : ∀ (F : Finset (Fin N)), F.card = 5 → ∀ a ∈ F, ∀ b ∈ F,
      c.val (F.erase a) = c.val (F.erase b) := by
    intro F hF5 a ha b hb
    -- Key identity: for any a ∈ F, c(F \ {a}) = ∏_{Q ∈ F.powersetCard 4} c(Q)
    have hprod_eq : ∀ x ∈ F, c.val (F.erase x) = ∏ Q ∈ F.powersetCard 4, c.val Q := by
      intro x hx
      have hsplit : F.powersetCard 4 = insert (F.erase x) ((F.powersetCard 4).filter (fun Q => x ∈ Q)) := by
        ext Q; simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ⟨hQF, hQ4⟩
          by_cases hxQ : x ∈ Q
          · exact Or.inr ⟨⟨hQF, hQ4⟩, hxQ⟩
          · left
            apply Finset.eq_of_subset_of_card_le
            · intro z hz; exact Finset.mem_erase.mpr ⟨fun h => hxQ (h ▸ hz), hQF hz⟩
            · rw [Finset.card_erase_of_mem hx, hF5, hQ4]
        · rintro (rfl | ⟨h, _⟩)
          · exact ⟨Finset.erase_subset x F, by rw [Finset.card_erase_of_mem hx, hF5]⟩
          · exact h
      have hnot : F.erase x ∉ (F.powersetCard 4).filter (fun Q => x ∈ Q) := by
        simp [Finset.notMem_erase]
      rw [hsplit, Finset.prod_insert hnot]
      -- The product over {Q ∈ F.powersetCard 4 | x ∈ Q} equals ∏_{E ∈ (F\x).powersetCard 3} (c.link1 x) E = 1!
      let Fx : Finset {u : Fin N // u ≠ x} := (F.erase x).attach.image (fun u => ⟨u.1, Finset.ne_of_mem_erase u.2⟩)
      have hFx4 : Fx.card = 4 := by
        dsimp only [Fx]
        have hinj : Function.Injective (fun u : {y // y ∈ F.erase x} => (⟨u.1, Finset.ne_of_mem_erase u.2⟩ : {u : Fin N // u ≠ x})) :=
          fun u v h => Subtype.ext (congr_arg (fun z : {u : Fin N // u ≠ x} => z.1) h)
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_erase_of_mem hx, hF5]
      have h1 : ∏ Q ∈ (F.powersetCard 4).filter (fun Q => x ∈ Q), c.val Q =
          ∏ E ∈ Fx.powersetCard 3, (c.link1 x).val E := by
        refine Finset.prod_bij
          (fun Q hQ => (Q.erase x).attach.image (fun u => ⟨u.1, Finset.ne_of_mem_erase u.2⟩))
          ?_ ?_ ?_ ?_
        · intro Q hQ
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hQ
          rw [Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro u hu
            rcases Finset.mem_image.mp hu with ⟨w, _, rfl⟩
            exact Finset.mem_image.mpr ⟨⟨w.1, Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase w.2, hQ.1.1 (Finset.mem_of_mem_erase w.2)⟩⟩,
              Finset.mem_attach _ _, rfl⟩
          · have hinjQ : Function.Injective (fun u : {y // y ∈ Q.erase x} => (⟨u.1, Finset.ne_of_mem_erase u.2⟩ : {u : Fin N // u ≠ x})) :=
              fun u v h => Subtype.ext (congr_arg (fun z : {u : Fin N // u ≠ x} => z.1) h)
            rw [Finset.card_image_of_injective _ hinjQ, Finset.card_attach, Finset.card_erase_of_mem hQ.2, hQ.1.2]
        · intro Q₁ hQ₁ Q₂ hQ₂ heq
          rw [Finset.mem_filter] at hQ₁ hQ₂
          ext z
          by_cases hzx : z = x
          · subst hzx; simp [hQ₁.2, hQ₂.2]
          · constructor
            · intro hz1
              have : (⟨z, hzx⟩ : {u : Fin N // u ≠ x}) ∈ (Q₂.erase x).attach.image (fun u => ⟨u.1, Finset.ne_of_mem_erase u.2⟩) := by
                rw [← heq]; exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzx, hz1⟩⟩, Finset.mem_attach _ _, rfl⟩
              rcases Finset.mem_image.mp this with ⟨w, _, hw⟩
              have hzw : w.1 = z := congr_arg Subtype.val hw
              exact hzw ▸ Finset.mem_of_mem_erase w.2
            · intro hz2
              have : (⟨z, hzx⟩ : {u : Fin N // u ≠ x}) ∈ (Q₁.erase x).attach.image (fun u => ⟨u.1, Finset.ne_of_mem_erase u.2⟩) := by
                rw [heq]; exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_erase.mpr ⟨hzx, hz2⟩⟩, Finset.mem_attach _ _, rfl⟩
              rcases Finset.mem_image.mp this with ⟨w, _, hw⟩
              have hzw : w.1 = z := congr_arg Subtype.val hw
              exact hzw ▸ Finset.mem_of_mem_erase w.2
        · intro E hE
          rw [Finset.mem_powersetCard] at hE
          let Q : Finset (Fin N) := insert x (E.image Subtype.val)
          have hx_not : x ∉ E.image Subtype.val := by
            intro h; rcases Finset.mem_image.mp h with ⟨u, _, hu⟩; exact u.2 hu
          refine ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self x _⟩, ?_⟩
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz'
            · exact hx
            · rcases Finset.mem_image.mp hz' with ⟨u, hu, rfl⟩
              have := hE.1 hu
              rcases Finset.mem_image.mp this with ⟨w, _, hw⟩
              have hzw : w.1 = u.1 := congr_arg Subtype.val hw
              exact hzw ▸ Finset.mem_of_mem_erase w.2
          · rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective _ Subtype.val_injective, hE.2]
          · ext u
            simp only [Finset.mem_image, Finset.mem_attach, true_and]
            constructor
            · rintro ⟨w, hwu⟩
              have hw' : w.1 ∈ E.image Subtype.val := by
                have h1 := w.2; simp only [Q, Finset.erase_insert hx_not] at h1; exact h1
              rcases Finset.mem_image.mp hw' with ⟨y, hy, hyw⟩
              have : y = u := Subtype.ext (hyw.trans (congr_arg Subtype.val hwu))
              rwa [← this]
            · intro hu
              have hu' : u.1 ∈ Q.erase x := by
                rw [show Q.erase x = E.image Subtype.val from Finset.erase_insert hx_not]
                exact Finset.mem_image.mpr ⟨u, hu, rfl⟩
              exact ⟨⟨u.1, hu'⟩, Subtype.ext rfl⟩
        · intro Q hQ
          rw [Finset.mem_filter] at hQ
          simp only [Sym4Tensor.link1]
          congr 1
          ext z
          simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · intro hz
            by_cases hzx : z = x
            · exact Or.inl hzx
            · right; exact ⟨⟨z, hzx⟩, ⟨⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩, rfl⟩, rfl⟩
          · rintro (hz | ⟨u, ⟨w, hwu⟩, hzu⟩)
            · rw [hz]; exact hQ.2
            · rw [← hzu, ← congr_arg Subtype.val hwu]; exact Finset.mem_of_mem_erase w.2
      rw [h1, h2g x Fx hFx4, mul_one]
    rw [hprod_eq a ha, hprod_eq b hb]
  -- Connectivity of the Johnson graph J(N, 4) by strong induction on (Q₁ \ Q₂).card
  suffices ∀ d : ℕ, ∀ Q₁ Q₂ : Finset (Fin N), Q₁.card = 4 → Q₂.card = 4 →
      (Q₁ \ Q₂).card = d → c.val Q₁ = c.val Q₂ by
    intro Q₁ Q₂ h1 h2; exact this (Q₁ \ Q₂).card Q₁ Q₂ h1 h2 rfl
  intro d
  induction d with
  | zero =>
    intro Q₁ Q₂ h1 h2 h0
    have hsub : Q₁ ⊆ Q₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
    rw [Finset.eq_of_subset_of_card_le hsub (by omega)]
  | succ m ih =>
    intro Q₁ Q₂ h1 h2 hm
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (Q₁ \ Q₂).card)
    have ha1 : a ∈ Q₁ := (Finset.mem_sdiff.mp ha).1
    have ha2 : a ∉ Q₂ := (Finset.mem_sdiff.mp ha).2
    have h21_pos : 0 < (Q₂ \ Q₁).card := by
      have h1' : (Q₁ ∩ Q₂).card + (Q₁ \ Q₂).card = Q₁.card := Finset.card_inter_add_card_sdiff Q₁ Q₂
      have h2' : (Q₂ ∩ Q₁).card + (Q₂ \ Q₁).card = Q₂.card := Finset.card_inter_add_card_sdiff Q₂ Q₁
      rw [Finset.inter_comm] at h2'; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp h21_pos
    have hb2 : b ∈ Q₂ := (Finset.mem_sdiff.mp hb).1
    have hb1 : b ∉ Q₁ := (Finset.mem_sdiff.mp hb).2
    let F : Finset (Fin N) := insert b Q₁
    have hF5 : F.card = 5 := by rw [Finset.card_insert_of_notMem hb1, h1]
    let Q' : Finset (Fin N) := F.erase a
    have hQ'4 : Q'.card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem ha1), hF5]
    have hstep : c.val Q₁ = c.val Q' := by
      have hQ1_eq : Q₁ = F.erase b := (Finset.erase_insert hb1).symm
      rw [hQ1_eq]
      exact hadj F hF5 b (Finset.mem_insert_self b Q₁) a (Finset.mem_insert_of_mem ha1)
    have hsdiff : (Q' \ Q₂).card = m := by
      have hEq : Q' \ Q₂ = (Q₁ \ Q₂).erase a := by
        ext x; simp only [Q', F, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hxa, rfl | hx1⟩, hx2⟩
          · exact absurd hb2 hx2
          · exact ⟨hxa, hx1, hx2⟩
        · rintro ⟨hxa, hx1, hx2⟩
          exact ⟨⟨hxa, Or.inr hx1⟩, hx2⟩
      rw [hEq, Finset.card_erase_of_mem ha, hm]; omega
    rw [hstep, ih Q' Q₂ hQ'4 h2 hsdiff]

end InfoTheory.PaperProofs.QuantumMdsLengthGeometryBounds
