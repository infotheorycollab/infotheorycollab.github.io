import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Steps

/-! Diagonal classes and the simultaneous-top step (T) (Section V).

Suppose no step (H1) or (H2) applies: every big coordinate `y` has `b² < m` and an
alternating top (`IsoCase.good`). Let `m` be the largest degree of a big coordinate and let
`y₁` be a big coordinate of degree `m` whose block kernel is minimal among those of degree `m`
(`exists_isoCase`). Its *class* `cls S G y₁` collects the big coordinates of degree `m` with the
same block kernel. It is `G`-invariant, and every coordinate outside it is fixed, or has
degree and width below `m`, or is big of degree `m` with a different kernel
(`exterior_cases`). The step (T) passes to the common kernel when the class has at least
`m (log₂ m)²` coordinates (`step_T`). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- The situation of Theorem 4: no halving step applies and `y₁` heads a maximal-degree class
with minimal kernel. -/
structure IsoCase (S : ℕ) (G : Subgroup (Perm α)) (y₁ : α) : Prop where
  big1 : Big S G y₁
  good : ∀ y, Big S G y → wid G y ^ 2 < deg G y ∧ IsAltTop (bsys G y)
  maxdeg : ∀ y, Big S G y → deg G y ≤ deg G y₁
  minker : ∀ y, Big S G y → deg G y = deg G y₁ → kerP G y ≤ kerP G y₁ → kerP G y = kerP G y₁

open Classical in
/-- The diagonal class of `y₁`. -/
noncomputable def cls (S : ℕ) (G : Subgroup (Perm α)) (y₁ : α) : Finset α :=
  Finset.univ.filter fun y => Big S G y ∧ deg G y = deg G y₁ ∧ kerP G y = kerP G y₁

theorem mem_cls {S : ℕ} {G : Subgroup (Perm α)} {y₁ y : α} :
    y ∈ cls S G y₁ ↔ Big S G y ∧ deg G y = deg G y₁ ∧ kerP G y = kerP G y₁ := by
  classical
  simp [cls]

theorem exists_isoCase {S : ℕ} {G : Subgroup (Perm α)} (hbig : ∃ y, Big S G y)
    (hgood : ∀ y, Big S G y → wid G y ^ 2 < deg G y ∧ IsAltTop (bsys G y)) :
    ∃ y₁, IsoCase S G y₁ := by
  classical
  set T := Finset.univ.filter fun y => Big S G y
  have memT : ∀ y, y ∈ T ↔ Big S G y := fun y => by
    rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hT : T.Nonempty := by
    obtain ⟨y, hy⟩ := hbig; exact ⟨y, (memT y).mpr hy⟩
  obtain ⟨y₀, hy₀T, hy₀⟩ := Finset.exists_max_image T (deg G) hT
  set T₂ := T.filter fun y => deg G y = deg G y₀
  have memT₂ : ∀ y, y ∈ T₂ ↔ Big S G y ∧ deg G y = deg G y₀ := fun y => by
    rw [Finset.mem_filter, memT]
  have hT₂ : T₂.Nonempty := ⟨y₀, (memT₂ y₀).mpr ⟨(memT y₀).mp hy₀T, rfl⟩⟩
  obtain ⟨y₁, hy₁T, hy₁⟩ := Finset.exists_min_image T₂ (fun y => Nat.card (kerP G y)) hT₂
  have hy₁' := (memT₂ y₁).mp hy₁T
  refine ⟨y₁, hy₁'.1, hgood, fun y hy => (hy₀ y ((memT y).mpr hy)).trans hy₁'.2.ge,
    fun y hy hdeg hle => ?_⟩
  have hc := hy₁ y ((memT₂ y).mpr ⟨hy, hdeg.trans hy₁'.2⟩)
  exact Subgroup.eq_of_le_of_card_ge hle hc

section Case

variable {S : ℕ} {G : Subgroup (Perm α)} {y₁ : α}

theorem IsoCase.deg_gt (h : IsoCase S G y₁) {y : α} (hy : Big S G y) : S < deg G y := by
  have hw := (h.good y hy).1
  have hwd : wid G y < deg G y := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) hw
  have := hy.2; rwa [max_eq_left hwd.le] at this

theorem IsoCase.mem_cls_self (h : IsoCase S G y₁) : y₁ ∈ cls S G y₁ :=
  mem_cls.mpr ⟨h.big1, rfl, rfl⟩

theorem cls_invariant {y z : α} (hz : z ∈ orbitF G y) (hy : y ∈ cls S G y₁) :
    z ∈ cls S G y₁ := by
  rw [mem_cls] at hy ⊢
  rw [big_eq_of_mem hz, deg_eq_of_mem hz, kerP_eq_of_mem hz]
  exact hy

theorem apply_mem_cls (g : G) {z : α} (hz : z ∈ cls S G y₁) :
    (g : Perm α) z ∈ cls S G y₁ :=
  cls_invariant (mem_orbitF.mpr ⟨g, rfl⟩) hz

theorem IsoCase.cls_data (h : IsoCase S G y₁) {z : α} (hz : z ∈ cls S G y₁) :
    deg G z = deg G y₁ ∧ kerP G z = kerP G y₁ ∧ wid G z ^ 2 < deg G y₁ ∧
      deg G y₁ ≤ (orbitF G z).card := by
  obtain ⟨hb, hd, hk⟩ := mem_cls.mp hz
  refine ⟨hd, hk, hd ▸ (h.good z hb).1, ?_⟩
  rw [card_orbitF_eq, hd]
  exact Nat.le_mul_of_pos_right _ (wid_pos z)

/-- **Exterior coordinates** (Theorem 4, Step 1, the three categories). -/
theorem IsoCase.exterior_cases (h : IsoCase S G y₁) {z : α} (hz : z ∉ cls S G y₁) :
    (orbitF G z).card ≤ 1 ∨ (deg G z < deg G y₁ ∧ wid G z < deg G y₁) ∨
      (Big S G z ∧ deg G z = deg G y₁ ∧ kerP G z ≠ kerP G y₁ ∧ wid G z < deg G y₁) := by
  by_cases h2 : 2 ≤ (orbitF G z).card
  · right
    have hS1 := h.deg_gt h.big1
    by_cases hb : Big S G z
    · have hw := (h.good z hb).1
      have hwd : wid G z < deg G z := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) _) hw
      have hle := h.maxdeg z hb
      rcases lt_or_eq_of_le hle with hlt | heq
      · left; exact ⟨hlt, hwd.trans hlt⟩
      · right
        refine ⟨hb, heq, fun hk => hz (mem_cls.mpr ⟨hb, heq, hk⟩), heq ▸ hwd⟩
    · left
      unfold Big at hb
      push_neg at hb
      have := hb h2
      exact ⟨lt_of_le_of_lt (le_of_max_le_left this) hS1,
        lt_of_le_of_lt (le_of_max_le_right this) hS1⟩
  · left; omega

/-- **Step (T).** If the class of `y₁` has at least `m (log₂ m)²` coordinates, passing to the
common block kernel is paid by `Φ_T`. -/
theorem IsoCase.step_T (h : IsoCase S G y₁) (hS : 1024 ≤ S) (v : α → Bool)
    (hB : (deg G y₁ : ℝ) * (logb 2 (deg G y₁ : ℝ)) ^ 2 ≤ (cls S G y₁).card) :
    PaidStep S v G (kerP G y₁) := by
  set m := deg G y₁
  have hSm : S < m := h.deg_gt h.big1
  refine paidStep_of_index v (kerP_le y₁) (mu_kerP_lt h.big1) ?_
  have hT := potT_step (S := S) (by omega) (kerP_le (G := G) y₁) (cls S G y₁) (m := m)
    hSm.le (fun z hz => by
      obtain ⟨_, hk, hw, hc⟩ := h.cls_data hz
      refine ⟨hc, ?_⟩
      rw [← hk]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (card_orbitF_kerP_le (self_mem_orbitF G z)) 2) hw)
  have hH := potH_mono (S := S) (by omega) (kerP_le (G := G) y₁)
  have hL : 0 < logb 2 (m : ℝ) := logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < m))
  have hcost : logb 2 ((kerP G y₁).relIndex G : ℝ) ≤ (cls S G y₁).card / logb 2 m := by
    rw [relIndex_kerP]
    have hpos : (0 : ℝ) < (bsys G y₁).normalCore.index := by
      exact_mod_cast Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have h1 : logb 2 ((bsys G y₁).normalCore.index : ℝ) ≤ logb 2 (m.factorial : ℝ) :=
      logb_le_logb_of_le (by norm_num) hpos
        (by exact_mod_cast index_normalCore_le_factorial (bsys G y₁))
    have h2 := logb_factorial_le m
    rw [le_div_iff₀ hL]
    calc logb 2 ((bsys G y₁).normalCore.index : ℝ) * logb 2 m ≤ (m * logb 2 m) * logb 2 m :=
          mul_le_mul_of_nonneg_right (h1.trans h2) hL.le
      _ = m * (logb 2 m) ^ 2 := by ring
      _ ≤ _ := hB
  linarith

end Case

section Index

/-- An injective-on-cosets map into a finite set bounds the relative index. -/
theorem relIndex_le_of_maps {Γ X : Type*} [Group Γ] [Finite Γ] {U H : Subgroup Γ}
    (T : Finset X) (F : Γ → X) (hF : ∀ h ∈ H, F h ∈ T)
    (hinj : ∀ h ∈ H, ∀ h' ∈ H, F h = F h' → h⁻¹ * h' ∈ U) : U.relIndex H ≤ T.card := by
  classical
  have hle : Nat.card (H ⧸ U.subgroupOf H) ≤ Nat.card T := by
    refine Nat.card_le_card_of_injective
      (fun q => ⟨F (q.out : H), hF _ (q.out : H).2⟩) (fun q q' hqq => ?_)
    have hval : F (q.out : H) = F (q'.out : H) := congrArg Subtype.val hqq
    have hm := hinj _ (q.out : H).2 _ (q'.out : H).2 hval
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    simpa using hm
  unfold Subgroup.relIndex Subgroup.index
  calc Nat.card (H ⧸ U.subgroupOf H) ≤ Nat.card T := hle
    _ = T.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]

end Index

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
