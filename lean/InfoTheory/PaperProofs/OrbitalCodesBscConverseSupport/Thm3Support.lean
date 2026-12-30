import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3

/-! Theorem 3 on the support of a group.

If `G ≤ Sym(α)` fixes every coordinate outside `A`, the orbit code `vG` is a copy of the orbit
code of the restricted group on `A`, with the same size and the same success probability. Hence
`thm3_small` gives `log₂ |vG| ≤ |A| (1 - 1/320) + C₁` (`thm3_support`). The reduction
loop uses this form, since removed coordinate classes are fixed pointwise by the later groups. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real

universe u

section Restrict

variable {α : Type u} [Fintype α] [DecidableEq α]

theorem mem_iff_of_mem_outsideFix {A : Finset α} {σ : Perm α} (hσ : σ ∈ outsideFix A) (x : α) :
    σ x ∈ A ↔ x ∈ A := by
  constructor
  · intro h
    by_contra hx
    rw [hσ x hx] at h
    exact hx h
  · exact fun h => apply_mem_of_mem_outsideFix hσ h

/-- Restriction of permutations fixing the complement of `A` to the coordinates in `A`. -/
def resPerm (A : Finset α) : outsideFix A →* Perm {i // i ∈ A} where
  toFun σ := (σ : Perm α).subtypePerm (mem_iff_of_mem_outsideFix σ.2)
  map_one' := by ext; simp
  map_mul' σ τ := by ext x; rfl

theorem resPerm_apply (A : Finset α) (σ : outsideFix A) (x : {i // i ∈ A}) :
    ((resPerm A σ x : {i // i ∈ A}) : α) = (σ : Perm α) x := rfl

/-- The restricted group on `A`. -/
def resGroup (A : Finset α) (G : Subgroup (Perm α)) : Subgroup (Perm {i // i ∈ A}) :=
  (G.subgroupOf (outsideFix A)).map (resPerm A)

theorem image_orb_eq {A : Finset α} {G : Subgroup (Perm α)} (hGA : G ≤ outsideFix A)
    (v : α → Bool) : (orb v G).image (rIn A) = orb (rIn A v) (resGroup A G) := by
  ext w
  rw [Finset.mem_image, mem_orb]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hu
    refine ⟨resPerm A ⟨σ, hGA hσ⟩, Subgroup.mem_map_of_mem _ (by
      rw [Subgroup.mem_subgroupOf]; exact hσ), ?_⟩
    funext x
    rfl
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hτ
    rw [Subgroup.mem_subgroupOf] at hσ
    refine ⟨v ∘ (σ : Perm α), mem_orb.mpr ⟨σ, hσ, rfl⟩, ?_⟩
    funext x
    rfl

theorem card_orb_res {A : Finset α} {G : Subgroup (Perm α)} (hGA : G ≤ outsideFix A)
    (v : α → Bool) : (orb v G).card = (orb (rIn A v) (resGroup A G)).card := by
  rw [orb_eq_glue_of_le v hGA, card_glue, Finset.card_singleton, mul_one, image_orb_eq hGA]

theorem succ_orb_res (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {A : Finset α}
    {G : Subgroup (Perm α)} (hGA : G ≤ outsideFix A) (v : α → Bool) :
    succ p hp0 hp1 α (orb v G) = succ p hp0 hp1 {i // i ∈ A} (orb (rIn A v) (resGroup A G)) := by
  rw [orb_eq_glue_of_le v hGA, succ_glue p hp0 hp1 A _ _ ((orb_nonempty v G).image _)
    (Finset.singleton_nonempty _), succ_singleton, mul_one, image_orb_eq hGA]

theorem card_orbit_res_le {A : Finset α} {G : Subgroup (Perm α)} (_hGA : G ≤ outsideFix A)
    (x : {i // i ∈ A}) :
    Nat.card (MulAction.orbit (resGroup A G) x) ≤ Nat.card (MulAction.orbit G (x : α)) := by
  have hmem : ∀ y ∈ MulAction.orbit (resGroup A G) x, (y : α) ∈ MulAction.orbit G (x : α) := by
    rintro y ⟨τ, rfl⟩
    obtain ⟨σ, hσ, he⟩ := Subgroup.mem_map.mp τ.2
    rw [Subgroup.mem_subgroupOf] at hσ
    refine ⟨⟨σ, hσ⟩, ?_⟩
    change (σ : Perm α) (x : α) = ((τ : Perm {i // i ∈ A}) x : α)
    rw [← he]
    rfl
  let f : MulAction.orbit (resGroup A G) x → MulAction.orbit G (x : α) :=
    fun y => ⟨(y.1 : α), hmem y.1 y.2⟩
  have hf : Function.Injective f := by
    intro y₁ y₂ h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : MulAction.orbit G (x : α) => (z : α)) h
  exact Nat.card_le_card_of_injective f hf

end Restrict

/-- **Theorem 3 on a support.** Same constant as `thm3_small`; `G` fixes every coordinate
outside `A`, and the bound counts only the coordinates in `A`. -/
theorem thm3_support (hD : DixonSolvableBound.{u}) (hP : PalfyPrimitiveBound.{u})
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hp : p ≤ 1/2) (s : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C₁ : ℝ, ∀ (α : Type u) [Fintype α] [DecidableEq α] (A : Finset α)
      (G : Subgroup (Perm α)), G ≤ outsideFix A → ∀ v : α → Bool,
      (∀ i : α, Nat.card (MulAction.orbit G i) ≤ s) →
      c ≤ succ p hp0.le hp1 α (orb v G) →
      logb 2 ((orb v G).card : ℝ) ≤ A.card * (1 - 1 / 160 / 2) + C₁ := by
  obtain ⟨C₁, hC⟩ := thm3_small hD hP p hp0 hp1 hp s c hc
  refine ⟨C₁, fun α _ _ A G hGA v hs hsucc => ?_⟩
  have h := hC {i // i ∈ A} (resGroup A G) (rIn A v)
    (fun x => (card_orbit_res_le hGA x).trans (hs x))
    (by rw [← succ_orb_res p hp0.le hp1 hGA v]; exact hsucc)
  rw [← card_orb_res hGA v, Fintype.card_coe] at h
  exact h

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
