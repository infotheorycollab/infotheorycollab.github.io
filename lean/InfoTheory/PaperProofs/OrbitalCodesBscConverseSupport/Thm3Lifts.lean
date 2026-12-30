import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Supports

/-! Product bound for lifts acting on disjoint orbit sets (Theorem 3, Step 3).

The lifts `h_t ∈ G` need not have disjoint supports: they may permute coordinates inside
orbits where they fix every codeword of `vG`. `orb_closure_eq` shows that replacing each `h_t`
by any permutation `h'_t` with the same action on `vG` does not change the orbit code of the
generated group. Taking `h'_t` to be the restriction of `h_t` to its marked set `Ω_t` gives
disjointly supported generators, and `succ_orb_le_of_lifts` then follows from
`succ_orb_le_prod`. `card_le_of_succ` turns `c ≤ (1 - x)^k` into `k x ≤ 1/c`. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

section Closure

variable {G : Subgroup (Perm α)} {v : α → Bool}

theorem comp_mem_orb {u : α → Bool} (hu : u ∈ orb v G) {y : Perm α} (hy : y ∈ G) :
    u ∘ y ∈ orb v G := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hu
  exact mem_orb.mpr ⟨σ * y, G.mul_mem hσ hy, rfl⟩

omit [Fintype α] [DecidableEq α] in
theorem comp_inv_comp (u : α → Bool) (y : Perm α) : (u ∘ ⇑(y⁻¹)) ∘ ⇑y = u := by
  funext i; simp

omit [Fintype α] [DecidableEq α] in
theorem comp_comp_inv (u : α → Bool) (y : Perm α) : (u ∘ ⇑y) ∘ ⇑(y⁻¹) = u := by
  funext i; simp

/-- Generators with the same action on `vG` generate groups with the same orbit code. -/
theorem orb_closure_eq {τ : Type*} (h h' : τ → Perm α) (hG : ∀ t, h t ∈ G)
    (hact : ∀ t, ∀ u ∈ orb v G, u ∘ h t = u ∘ h' t) :
    orb v (Subgroup.closure (Set.range h)) = orb v (Subgroup.closure (Set.range h')) := by
  have hle : Subgroup.closure (Set.range h) ≤ G :=
    (Subgroup.closure_le G).mpr (by rintro _ ⟨t, rfl⟩; exact hG t)
  have S1 : ∀ y ∈ Subgroup.closure (Set.range h), ∃ x ∈ Subgroup.closure (Set.range h'),
      ∀ u ∈ orb v G, u ∘ y = u ∘ x := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨t, rfl⟩ := hy
      exact ⟨h' t, Subgroup.subset_closure ⟨t, rfl⟩, hact t⟩
    | one => exact ⟨1, Subgroup.one_mem _, fun u _ => rfl⟩
    | mul y₁ y₂ hy₁ _ ih₁ ih₂ =>
      obtain ⟨x₁, hx₁, e₁⟩ := ih₁
      obtain ⟨x₂, hx₂, e₂⟩ := ih₂
      refine ⟨x₁ * x₂, Subgroup.mul_mem _ hx₁ hx₂, fun u hu => ?_⟩
      have h1 : u ∘ y₁ ∈ orb v G := comp_mem_orb hu (hle hy₁)
      change (u ∘ y₁) ∘ y₂ = (u ∘ x₁) ∘ x₂
      rw [e₂ _ h1, e₁ u hu]
    | inv y hy ih =>
      obtain ⟨x, hx, e⟩ := ih
      refine ⟨x⁻¹, Subgroup.inv_mem _ hx, fun u hu => ?_⟩
      have h1 : u ∘ ⇑(y⁻¹) ∈ orb v G := comp_mem_orb hu (G.inv_mem (hle hy))
      have h2 := e _ h1
      rw [comp_inv_comp] at h2
      conv_rhs => rw [h2]
      exact (comp_comp_inv _ _).symm
  have S2 : ∀ x ∈ Subgroup.closure (Set.range h'), ∃ y ∈ Subgroup.closure (Set.range h),
      ∀ u ∈ orb v G, u ∘ x = u ∘ y := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ⟨h t, Subgroup.subset_closure ⟨t, rfl⟩, fun u hu => (hact t u hu).symm⟩
    | one => exact ⟨1, Subgroup.one_mem _, fun u _ => rfl⟩
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨y₁, hy₁, e₁⟩ := ih₁
      obtain ⟨y₂, hy₂, e₂⟩ := ih₂
      refine ⟨y₁ * y₂, Subgroup.mul_mem _ hy₁ hy₂, fun u hu => ?_⟩
      have h1 : u ∘ y₁ ∈ orb v G := comp_mem_orb hu (hle hy₁)
      change (u ∘ x₁) ∘ x₂ = (u ∘ y₁) ∘ y₂
      rw [e₁ u hu, e₂ _ h1]
    | inv x _ ih =>
      obtain ⟨y, hy, e⟩ := ih
      refine ⟨y⁻¹, Subgroup.inv_mem _ hy, fun u hu => ?_⟩
      have h1 : u ∘ ⇑(y⁻¹) ∈ orb v G := comp_mem_orb hu (G.inv_mem (hle hy))
      have h2 := e _ h1
      rw [comp_inv_comp] at h2
      conv_lhs => rw [← h2]
      exact comp_comp_inv _ _
  ext w
  rw [mem_orb, mem_orb]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, e⟩ := S1 y hy
    exact ⟨x, hx, e v (self_mem_orb v G)⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e⟩ := S2 x hx
    exact ⟨y, hy, e v (self_mem_orb v G)⟩

end Closure

section Restrict

omit [Fintype α] in
/-- The permutation acting as `σ` on the `σ`-invariant set `Ω` and as the identity off `Ω`. -/
def restrictPerm (σ : Perm α) (Ω : Finset α) (h : ∀ x, σ x ∈ Ω ↔ x ∈ Ω) : Perm α :=
  Perm.ofSubtype (σ.subtypePerm h)

omit [Fintype α] in
theorem restrictPerm_apply_mem {σ : Perm α} {Ω : Finset α} (h : ∀ x, σ x ∈ Ω ↔ x ∈ Ω)
    {x : α} (hx : x ∈ Ω) : restrictPerm σ Ω h x = σ x := by
  unfold restrictPerm
  rw [Perm.ofSubtype_apply_of_mem _ hx, Perm.subtypePerm_apply]

omit [Fintype α] in
theorem restrictPerm_apply_not_mem {σ : Perm α} {Ω : Finset α} (h : ∀ x, σ x ∈ Ω ↔ x ∈ Ω)
    {x : α} (hx : x ∉ Ω) : restrictPerm σ Ω h x = x := by
  unfold restrictPerm
  exact Perm.ofSubtype_apply_of_not_mem _ hx

theorem restrictPerm_mem_outsideFix {σ : Perm α} {Ω : Finset α} (h : ∀ x, σ x ∈ Ω ↔ x ∈ Ω) :
    restrictPerm σ Ω h ∈ outsideFix Ω :=
  fun _ hx => restrictPerm_apply_not_mem h hx

end Restrict

section Product

variable (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

/-- **Product bound for lifts.** Let `h_t ∈ G` (`t ∈ T`) preserve pairwise disjoint sets `Ω_t`
of size at most `D`, act trivially outside `Ω_t` on every codeword of `vG`, and move `v`.
Then `P_c(vG) ≤ (1 - p^D)^{|T|}`. -/
theorem succ_orb_le_of_lifts (hp : p ≤ 1/2) {G : Subgroup (Perm α)} (v : α → Bool)
    {τ : Type*} [DecidableEq τ] (T : Finset τ) (h : τ → Perm α) (Ω : τ → Finset α) (D : ℕ)
    (hG : ∀ t ∈ T, h t ∈ G) (hinv : ∀ t, ∀ x, h t x ∈ Ω t ↔ x ∈ Ω t)
    (hfix : ∀ t ∈ T, ∀ x ∉ Ω t, ∀ g ∈ G, v (g (h t x)) = v (g x))
    (hmove : ∀ t ∈ T, v ∘ h t ≠ v) (hdisj : (T : Set τ).PairwiseDisjoint Ω)
    (hsmall : ∀ t ∈ T, (Ω t).card ≤ D) :
    succ p hp0 hp1 α (orb v G) ≤ (1 - p ^ D) ^ T.card := by
  let hT : T → Perm α := fun t => h t
  let h' : T → Perm α := fun t => restrictPerm (h t) (Ω t) (hinv t)
  have hact : ∀ t : T, ∀ u ∈ orb v G, u ∘ hT t = u ∘ h' t := by
    intro t u hu
    funext x
    by_cases hx : x ∈ Ω t
    · simp only [Function.comp_apply, h', hT, restrictPerm_apply_mem (hinv t) hx]
    · simp only [Function.comp_apply, h', hT, restrictPerm_apply_not_mem (hinv t) hx]
      obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hu
      exact hfix t t.2 x hx σ hσ
  have hle : Subgroup.closure (Set.range hT) ≤ G :=
    (Subgroup.closure_le G).mpr (by rintro _ ⟨t, rfl⟩; exact hG t t.2)
  have heq := orb_closure_eq (G := G) (v := v) hT h' (fun t => hG t t.2) hact
  have hmove' : ∀ t ∈ (Finset.univ : Finset T), v ∘ h' t ≠ v := by
    intro t _
    rw [← hact t v (self_mem_orb v G)]
    exact hmove t t.2
  have hprod := succ_orb_le_prod v p hp0 hp1 hp (Finset.univ : Finset T) h' (fun t => Ω t)
    (G := Subgroup.closure (Set.range h'))
    (fun a _ b _ hab => hdisj a.2 b.2 (fun e => hab (Subtype.ext e)))
    (fun t _ => restrictPerm_mem_outsideFix (hinv t))
    (fun t _ => Subgroup.subset_closure ⟨t, rfl⟩) hmove'
  have hdist : ∀ t : T, hammingDist v (v ∘ h' t) ≤ D := by
    intro t
    refine le_trans ?_ (hsmall t t.2)
    unfold hammingDist
    refine Finset.card_le_card (fun x hx => ?_)
    rw [Finset.mem_filter] at hx
    by_contra hxΩ
    apply hx.2
    simp only [Function.comp_apply, h', restrictPerm_apply_not_mem (hinv t) hxΩ]
  have hfac : ∀ t ∈ (Finset.univ : Finset T),
      1 - p ^ hammingDist v (v ∘ h' t) ≤ 1 - p ^ D := by
    intro t _
    have := pow_le_pow_of_le_one hp0 hp1 (hdist t)
    linarith
  have hnn : ∀ t ∈ (Finset.univ : Finset T), 0 ≤ 1 - p ^ hammingDist v (v ∘ h' t) := by
    intro t _
    have := pow_le_one₀ hp0 hp1 (n := hammingDist v (v ∘ h' t))
    linarith
  calc succ p hp0 hp1 α (orb v G) ≤ succ p hp0 hp1 α (orb v (Subgroup.closure (Set.range hT))) :=
        succ_orb_mono p hp0 hp1 v hle
    _ = succ p hp0 hp1 α (orb v (Subgroup.closure (Set.range h'))) := by rw [heq]
    _ ≤ ∏ t ∈ (Finset.univ : Finset T), (1 - p ^ hammingDist v (v ∘ h' t)) := hprod
    _ ≤ ∏ _t ∈ (Finset.univ : Finset T), (1 - p ^ D) := Finset.prod_le_prod₀ hnn hfac
    _ = (1 - p ^ D) ^ T.card := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end Product

/-- If `0 < c ≤ (1 - x)^k` with `0 ≤ x ≤ 1`, then `k x ≤ 1/c`. -/
theorem mul_le_inv_of_le_pow {c x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ}
    (h : c ≤ (1 - x) ^ k) : k * x ≤ 1 / c := by
  have h1 : 1 + k * x ≤ (1 + x) ^ k := one_add_mul_le_pow (by linarith) k
  have h2 : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h3 : 0 ≤ (1 - x) ^ k := pow_nonneg (by linarith) k
  have h4 : c * (1 + k * x) ≤ 1 := by
    calc c * (1 + k * x) ≤ (1 - x) ^ k * (1 + x) ^ k :=
          mul_le_mul h h1 (by positivity) h3
      _ ≤ 1 := h2
  rw [le_div_iff₀ hc]
  nlinarith

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
