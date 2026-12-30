import InfoTheory.PaperProofs.ListDecodingBinaryLinearSieveSupport.Basic

/-!
# Section VI (Part 1): Abstract Stopped Direct-Sum Inclusion–Exclusion Lemma

Formalizes **Lemma 10 (`lem:stopped-sieve`)**:
For any finite collection `ℳ` of `r`-dimensional subspaces of `𝔽^k` and two `{0, 1}`-valued
random processes `ℐ, ℐ̃` indexed by `ℳ` satisfying direct-sum matching (`u₀^l`) and the
conditional intersection bound (`ρ * β_sieve^l`),
`|Pr[∑ ℐ_S = 0] - Pr[∑ ℐ̃_S = 0]| ≤ 2 ρ exp(β_sieve * |ℳ| * u₀)`.
-/

open scoped BigOperators Classical
open Finset

namespace InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve

noncomputable section

section StoppedSieve

variable {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽]

/-- A finite collection `ℱ` of `r`-dimensional subspaces of `𝔽^k` is *direct* if
`dim(span(ℱ)) = r * |ℱ|`. -/
def IsDirectSubfamily {k : ℕ} (r : ℕ) (ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))) : Prop :=
  Module.finrank 𝔽 ↥(ℱ.sup id) = r * ℱ.card

lemma isDirectSubfamily_empty {k r : ℕ} :
    IsDirectSubfamily (𝔽 := 𝔽) (k := k) r ∅ := by
  simp [IsDirectSubfamily]

lemma isDirectSubfamily_singleton {k r : ℕ} {S : Submodule 𝔽 (Fin k → 𝔽)}
    (hS : Module.finrank 𝔽 S = r) :
    IsDirectSubfamily (𝔽 := 𝔽) (k := k) r {S} := by
  unfold IsDirectSubfamily
  rw [Finset.sup_singleton, id_eq, Finset.card_singleton, mul_one]
  exact hS

/-- Grassmann criterion: if `ℱ` is direct and `S ∉ ℱ` has dimension `r`, then
`insert S ℱ` is direct iff `S ⊓ ℱ.sup id = ⊥`. -/
lemma isDirectSubfamily_insert_iff {k r : ℕ} {ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))}
    {S : Submodule 𝔽 (Fin k → 𝔽)} (hℱ : IsDirectSubfamily r ℱ)
    (hS : Module.finrank 𝔽 S = r) (hnot : S ∉ ℱ) :
    IsDirectSubfamily r (insert S ℱ) ↔ S ⊓ ℱ.sup id = ⊥ := by
  unfold IsDirectSubfamily at hℱ ⊢
  rw [Finset.sup_insert, id_eq, Finset.card_insert_of_notMem hnot, Nat.mul_add, mul_one]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S (ℱ.sup id)
  rw [hS, hℱ] at hgrass
  constructor
  · intro hdir
    have hinf0 : Module.finrank 𝔽 ↥(S ⊓ ℱ.sup id) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hinf0
  · intro hbot
    rw [hbot, finrank_bot, add_zero] at hgrass
    omega

/-- Removing an element from a direct subfamily of `r`-subspaces preserves directness. -/
lemma isDirectSubfamily_erase {k r : ℕ} {ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽))}
    (hdim : ∀ S ∈ ℱ, Module.finrank 𝔽 S = r)
    (hℱ : IsDirectSubfamily r ℱ) {S : Submodule 𝔽 (Fin k → 𝔽)} (hS : S ∈ ℱ) :
    IsDirectSubfamily r (ℱ.erase S) := by
  -- `dim(sup ℱ) ≤ dim(S) + dim(sup (ℱ.erase S)) ≤ r + r * (|ℱ| - 1) = r * |ℱ| = dim(sup ℱ)`
  have hle_sup : ∀ 𝒢 : Finset (Submodule 𝔽 (Fin k → 𝔽)),
      (∀ T ∈ 𝒢, Module.finrank 𝔽 T = r) → Module.finrank 𝔽 ↥(𝒢.sup id) ≤ r * 𝒢.card := by
    intro 𝒢 h𝒢
    induction 𝒢 using Finset.induction_on with
    | empty => simp
    | insert T 𝒢 hnot ih =>
      rw [Finset.sup_insert, id_eq, Finset.card_insert_of_notMem hnot, Nat.mul_add, mul_one]
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq T (𝒢.sup id)
      have hT := h𝒢 T (mem_insert_self T 𝒢)
      have hih := ih (fun U hU => h𝒢 U (mem_insert_of_mem hU))
      omega
  have h1 := hle_sup (ℱ.erase S) (fun T hT => hdim T (mem_of_mem_erase hT))
  have hsplit : ℱ = insert S (ℱ.erase S) := (Finset.insert_erase hS).symm
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq S ((ℱ.erase S).sup id)
  have hsup : S ⊔ (ℱ.erase S).sup id = ℱ.sup id := by
    conv_rhs => rw [hsplit]
    rw [Finset.sup_insert, id_eq]
  unfold IsDirectSubfamily at hℱ ⊢
  rw [hsup, hℱ, hdim S hS] at hgrass
  have hcard : (ℱ.erase S).card + 1 = ℱ.card := by
    have := Finset.card_erase_add_one hS; omega
  have hmul : r * ℱ.card = r * (ℱ.erase S).card + r := by
    rw [← hcard, Nat.mul_add, mul_one]
  omega

/-- Deterministic stopped inclusion–exclusion identity (eq. (37) in `main.tex`):
Given any `D₀` of `r`-dimensional subspaces and a chosen pivot `Slast ∈ D₀` (when `D₀ ≠ ∅`),
`1[D₀ = ∅] = ∑_{ℱ ⊆ D₀ direct} (-1)^|ℱ| + ∑_{ℱ ⊆ D₀\{Slast} direct, ℱ ≠ ∅, Slast ⊓ span(ℱ) ≠ ⊥} (-1)^{|ℱ|+1}`. -/
lemma stopped_ie_identity {k r : ℕ} (D₀ : Finset (Submodule 𝔽 (Fin k → 𝔽)))
    (hdim : ∀ S ∈ D₀, Module.finrank 𝔽 S = r)
    (pivot : ∀ (hne : D₀.Nonempty), { S // S ∈ D₀ }) :
    (if D₀ = ∅ then (1 : ℝ) else 0) =
      (∑ ℱ ∈ D₀.powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card) +
      (if hne : D₀.Nonempty then
        let Slast := (pivot hne).1
        ∑ ℱ ∈ (D₀.erase Slast).powerset.filter
            (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥),
          (-1 : ℝ) ^ (ℱ.card + 1)
       else 0) := by
  by_cases hne : D₀.Nonempty
  · have hne_empty : D₀ ≠ ∅ := hne.ne_empty
    simp only [hne_empty, ↓reduceIte, hne, ↓reduceDIte]
    set Slast := (pivot hne).1
    have hSlast : Slast ∈ D₀ := (pivot hne).2
    have hSlast_dim : Module.finrank 𝔽 Slast = r := hdim Slast hSlast
    -- Split `D₀.powerset.filter (IsDirectSubfamily r)` into `Slast ∈ ℱ` and `Slast ∉ ℱ`
    let P_all := D₀.powerset.filter (IsDirectSubfamily r)
    let P_in := P_all.filter (fun ℱ => Slast ∈ ℱ)
    let P_out := P_all.filter (fun ℱ => Slast ∉ ℱ)
    have hsplit1 : ∑ ℱ ∈ P_all, (-1 : ℝ) ^ ℱ.card =
        (∑ ℱ ∈ P_in, (-1 : ℝ) ^ ℱ.card) + ∑ ℱ ∈ P_out, (-1 : ℝ) ^ ℱ.card := by
      rw [← Finset.sum_filter_add_sum_filter_not P_all (fun ℱ => Slast ∈ ℱ)]
    -- Split `P_out` into `Slast ⊓ span ℱ = ⊥` (`P_out_dir`) and `Slast ⊓ span ℱ ≠ ⊥` (`P_out_hit`)
    let P_out_dir := P_out.filter (fun ℱ => Slast ⊓ ℱ.sup id = ⊥)
    let P_out_hit := P_out.filter (fun ℱ => Slast ⊓ ℱ.sup id ≠ ⊥)
    have hsplit2 : ∑ ℱ ∈ P_out, (-1 : ℝ) ^ ℱ.card =
        (∑ ℱ ∈ P_out_dir, (-1 : ℝ) ^ ℱ.card) + ∑ ℱ ∈ P_out_hit, (-1 : ℝ) ^ ℱ.card := by
      rw [← Finset.sum_filter_add_sum_filter_not P_out (fun ℱ => Slast ⊓ ℱ.sup id = ⊥)]
    -- Bijection `insert Slast : P_out_dir ≃ P_in` reverses signs
    have hcancel_in : ∑ ℱ ∈ P_in, (-1 : ℝ) ^ ℱ.card = - ∑ ℱ ∈ P_out_dir, (-1 : ℝ) ^ ℱ.card := by
      rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_nbij (fun ℱ => insert Slast ℱ) ?_ ?_ ?_ ?_
      · intro ℱ hℱ
        simp only [Finset.mem_coe, P_out_dir, P_out, P_all, P_in, mem_filter, mem_powerset] at hℱ ⊢
        rcases hℱ with ⟨⟨⟨hsub, hdir⟩, hnot⟩, hbot⟩
        refine ⟨⟨Finset.insert_subset hSlast hsub, ?_⟩, mem_insert_self Slast ℱ⟩
        exact (isDirectSubfamily_insert_iff hdir hSlast_dim hnot).mpr hbot
      · intro ℱ₁ hℱ₁ ℱ₂ hℱ₂ h
        simp only [Finset.mem_coe, P_out_dir, P_out, mem_filter] at hℱ₁ hℱ₂
        have h1 : (insert Slast ℱ₁).erase Slast = ℱ₁ := Finset.erase_insert hℱ₁.1.2
        have h2 : (insert Slast ℱ₂).erase Slast = ℱ₂ := Finset.erase_insert hℱ₂.1.2
        dsimp only at h
        rw [← h1, ← h2, h]
      · intro 𝒢 h𝒢
        simp only [Finset.mem_coe, P_in, P_all, mem_filter, mem_powerset] at h𝒢
        rcases h𝒢 with ⟨⟨hsub, hdir⟩, hin⟩
        have hdir_er : IsDirectSubfamily r (𝒢.erase Slast) :=
          isDirectSubfamily_erase (fun T hT => hdim T (hsub hT)) hdir hin
        have hnot : Slast ∉ 𝒢.erase Slast := notMem_erase Slast 𝒢
        have hins : insert Slast (𝒢.erase Slast) = 𝒢 := Finset.insert_erase hin
        refine ⟨𝒢.erase Slast, ?_, hins⟩
        simp only [Finset.mem_coe, P_out_dir, P_out, P_all, mem_filter, mem_powerset]
        exact ⟨⟨⟨(Finset.erase_subset _ _).trans hsub, hdir_er⟩, hnot⟩,
          (isDirectSubfamily_insert_iff hdir_er hSlast_dim hnot).mp (hins.symm ▸ hdir)⟩
      · intro ℱ hℱ
        simp only [Finset.mem_coe, P_out_dir, P_out, mem_filter] at hℱ
        rw [Finset.card_insert_of_notMem hℱ.1.2, pow_succ]
        ring
    -- Identify `P_out_hit` with the error index set (since `Slast ⊓ ⊥ = ⊥`, `ℱ = ∅` never hits)
    have hhit_eq : P_out_hit = (D₀.erase Slast).powerset.filter
        (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥) := by
      ext ℱ
      simp only [P_out_hit, P_out, P_all, mem_filter, mem_powerset, Finset.subset_erase]
      constructor
      · rintro ⟨⟨⟨hsub, hdir⟩, hnot⟩, hhit⟩
        refine ⟨⟨hsub, hnot⟩, hdir, ?_, hhit⟩
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        subst hempty
        simp at hhit
      · rintro ⟨⟨hsub, hnot⟩, hdir, _, hhit⟩
        exact ⟨⟨⟨hsub, hdir⟩, hnot⟩, hhit⟩
    rw [hsplit1, hsplit2, hcancel_in, ← hhit_eq]
    have hcancel_hit : (∑ ℱ ∈ P_out_hit, (-1 : ℝ) ^ ℱ.card) +
        (∑ ℱ ∈ P_out_hit, (-1 : ℝ) ^ (ℱ.card + 1)) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro ℱ _
      rw [pow_succ]; ring
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    have hdir0 : IsDirectSubfamily (𝔽 := 𝔽) r (∅ : Finset (Submodule 𝔽 (Fin k → 𝔽))) :=
      isDirectSubfamily_empty
    simp [Finset.filter_singleton, hdir0]

/-- Single-process stopped direct-sum IE bound (helper for `lem_stopped_sieve`). -/
private lemma stopped_sieve_single {k r : ℕ}
    (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽)))
    (hℳ_dim : ∀ S ∈ ℳ, Module.finrank 𝔽 S = r)
    {Ω : Type*} [Fintype Ω]
    (P : Ω → ℝ) (hP : IsProbDist P)
    (I : Submodule 𝔽 (Fin k → 𝔽) → Ω → Prop)
    {u₀ ρ β_sieve : ℝ} (hu₀_nn : 0 ≤ u₀) (hρ_pos : 0 < ρ) (hβ_ge : 1 ≤ β_sieve)
    (hmatch : ∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ →
      (∑ ω : Ω, if ∀ T ∈ ℱ, I T ω then P ω else 0) = u₀ ^ ℱ.card)
    (hinter : ∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ → ℱ.Nonempty →
      (∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
        ∑ ω : Ω, if I S ω ∧ ∀ T ∈ ℱ, I T ω then P ω else 0)
        ≤ ρ * β_sieve ^ ℱ.card * u₀ ^ ℱ.card) :
    |(∑ ω : Ω, if ∀ S ∈ ℳ, ¬ I S ω then P ω else 0) -
     (∑ ℱ ∈ ℳ.powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card * u₀ ^ ℱ.card)|
      ≤ ρ * Real.exp (β_sieve * ((ℳ.card : ℝ) * u₀)) := by
  let lam' : ℝ := (ℳ.card : ℝ) * u₀
  let D : Ω → Finset (Submodule 𝔽 (Fin k → 𝔽)) := fun ω => ℳ.filter (fun S => I S ω)
  have hD_sub : ∀ ω, D ω ⊆ ℳ := fun ω => Finset.filter_subset _ _
  let piv : ∀ (s : Finset (Submodule 𝔽 (Fin k → 𝔽))) (hne : s.Nonempty), { S // S ∈ s } :=
    fun s hne => ⟨hne.choose, hne.choose_spec⟩
  have hid_ω : ∀ ω : Ω,
      (if ∀ S ∈ ℳ, ¬ I S ω then (1 : ℝ) else 0) -
      (∑ ℱ ∈ (D ω).powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card) =
      if hne : (D ω).Nonempty then
        let Slast := (piv (D ω) hne).1
        ∑ ℱ ∈ ((D ω).erase Slast).powerset.filter
            (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥),
          (-1 : ℝ) ^ (ℱ.card + 1)
      else 0 := by
    intro ω
    have hiff : (∀ S ∈ ℳ, ¬ I S ω) ↔ D ω = ∅ := by
      simp [D, Finset.filter_eq_empty_iff]
    have h1 := stopped_ie_identity (D ω) (fun S hS => hℳ_dim S (hD_sub ω hS)) (piv (D ω))
    simp only [hiff]
    linarith
  have hmain_exp : (∑ ω : Ω, P ω * ∑ ℱ ∈ (D ω).powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card) =
      ∑ ℱ ∈ ℳ.powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card * u₀ ^ ℱ.card := by
    have hrew : ∀ ω : Ω,
        P ω * (∑ ℱ ∈ (D ω).powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card) =
        ∑ ℱ ∈ ℳ.powerset.filter (IsDirectSubfamily r),
          if ∀ T ∈ ℱ, I T ω then (-1 : ℝ) ^ ℱ.card * P ω else 0 := by
      intro ω
      rw [Finset.mul_sum, ← Finset.sum_filter]
      apply Finset.sum_congr
      · ext ℱ
        simp only [D, mem_filter, mem_powerset]
        constructor
        · rintro ⟨hsub, hdir⟩
          refine ⟨⟨fun T hT => (mem_filter.mp (hsub hT)).1, hdir⟩, fun T hT => (mem_filter.mp (hsub hT)).2⟩
        · rintro ⟨⟨hsub, hdir⟩, hall⟩
          exact ⟨fun T hT => mem_filter.mpr ⟨hsub hT, hall T hT⟩, hdir⟩
      · intro ℱ _; ring
    simp_rw [hrew]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro ℱ hℱ
    have hℱ' := mem_filter.mp hℱ
    rw [← hmatch ℱ hℱ'.1 hℱ'.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> ring
  have herr_abs : ∀ ω : Ω,
      |(if hne : (D ω).Nonempty then
        let Slast := (piv (D ω) hne).1
        ∑ ℱ ∈ ((D ω).erase Slast).powerset.filter
            (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥),
          (-1 : ℝ) ^ (ℱ.card + 1)
       else 0)| ≤
      ∑ ℱ ∈ ℳ.powerset.filter (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty),
        ∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
          if I S ω ∧ ∀ T ∈ ℱ, I T ω then (1 : ℝ) else 0 := by
    intro ω
    by_cases hne : (D ω).Nonempty
    · simp only [hne, ↓reduceDIte]
      set Slast := (piv (D ω) hne).1
      have hSlast_mem : Slast ∈ D ω := (piv (D ω) hne).2
      have hSlast_ℳ : Slast ∈ ℳ := (mem_filter.mp hSlast_mem).1
      have hSlast_I : I Slast ω := (mem_filter.mp hSlast_mem).2
      calc |∑ ℱ ∈ ((D ω).erase Slast).powerset.filter
              (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥),
            (-1 : ℝ) ^ (ℱ.card + 1)|
          ≤ ∑ ℱ ∈ ((D ω).erase Slast).powerset.filter
              (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥),
            |(-1 : ℝ) ^ (ℱ.card + 1)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ ℱ ∈ ((D ω).erase Slast).powerset.filter
              (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥), (1 : ℝ) := by
            apply Finset.sum_congr rfl; intro ℱ _; simp
        _ ≤ ∑ ℱ ∈ ℳ.powerset.filter (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty),
              ∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
                if I S ω ∧ ∀ T ∈ ℱ, I T ω then (1 : ℝ) else 0 := by
            have hsub_outer : ((D ω).erase Slast).powerset.filter
                  (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥) ⊆
                ℳ.powerset.filter (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty) := by
              intro ℱ hℱ
              simp only [mem_filter, mem_powerset] at hℱ ⊢
              exact ⟨hℱ.1.trans ((Finset.erase_subset _ _).trans (hD_sub ω)), hℱ.2.1, hℱ.2.2.1⟩
            refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub_outer (fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
            apply Finset.sum_le_sum
            intro ℱ hℱ
            simp only [mem_filter, mem_powerset] at hℱ
            have hSlast_not : Slast ∉ ℱ := fun h => (notMem_erase Slast (D ω)) (hℱ.1 h)
            have hSlast_in : Slast ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥) :=
              mem_filter.mpr ⟨mem_sdiff.mpr ⟨hSlast_ℳ, hSlast_not⟩, hℱ.2.2.2⟩
            have hall_I : ∀ T ∈ ℱ, I T ω := fun T hT =>
              (mem_filter.mp (mem_of_mem_erase (hℱ.1 hT))).2
            calc (1 : ℝ) = if I Slast ω ∧ ∀ T ∈ ℱ, I T ω then (1 : ℝ) else 0 := by
                  rw [if_pos ⟨hSlast_I, hall_I⟩]
              _ ≤ ∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
                    if I S ω ∧ ∀ T ∈ ℱ, I T ω then (1 : ℝ) else 0 :=
                  Finset.single_le_sum (f := fun S => if I S ω ∧ ∀ T ∈ ℱ, I T ω then (1 : ℝ) else 0)
                    (fun _ _ => by split_ifs <;> norm_num) hSlast_in
    · simp only [hne, ↓reduceDIte, abs_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hdiff_eq : (∑ ω : Ω, if ∀ S ∈ ℳ, ¬ I S ω then P ω else 0) -
      (∑ ℱ ∈ ℳ.powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card * u₀ ^ ℱ.card) =
      ∑ ω : Ω, P ω * (if hne : (D ω).Nonempty then
        let Slast := (piv (D ω) hne).1
        ∑ ℱ ∈ ((D ω).erase Slast).powerset.filter
            (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty ∧ Slast ⊓ ℱ.sup id ≠ ⊥),
          (-1 : ℝ) ^ (ℱ.card + 1)
      else 0) := by
    rw [← hmain_exp]
    have h1 : (∑ ω : Ω, if ∀ S ∈ ℳ, ¬ I S ω then P ω else 0) =
        ∑ ω : Ω, P ω * (if ∀ S ∈ ℳ, ¬ I S ω then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
    rw [h1, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    rw [← mul_sub, hid_ω ω]
  rw [hdiff_eq]
  calc |∑ ω : Ω, P ω * (if hne : (D ω).Nonempty then _ else 0)|
      ≤ ∑ ω : Ω, |P ω * (if hne : (D ω).Nonempty then _ else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ ω : Ω, P ω * |if hne : (D ω).Nonempty then _ else 0| := by
        apply Finset.sum_congr rfl; intro ω _; rw [abs_mul, abs_of_nonneg (hP.1 ω)]
    _ ≤ ∑ ω : Ω, P ω *
          (∑ ℱ ∈ ℳ.powerset.filter (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty),
            ∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
              if I S ω ∧ ∀ T ∈ ℱ, I T ω then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (herr_abs ω) (hP.1 ω)
    _ = ∑ ℱ ∈ ℳ.powerset.filter (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty),
          ∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
            ∑ ω : Ω, if I S ω ∧ ∀ T ∈ ℱ, I T ω then P ω else 0 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro ℱ _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro S _
        apply Finset.sum_congr rfl; intro ω _
        split_ifs <;> ring
    _ ≤ ∑ ℱ ∈ ℳ.powerset.filter (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty),
          ρ * β_sieve ^ ℱ.card * u₀ ^ ℱ.card := by
        apply Finset.sum_le_sum
        intro ℱ hℱ
        have hℱ' := mem_filter.mp hℱ
        exact hinter ℱ hℱ'.1 hℱ'.2.1 hℱ'.2.2
    _ ≤ ∑ ℱ ∈ ℳ.powerset, ρ * (β_sieve * u₀) ^ ℱ.card := by
        have hsub : ℳ.powerset.filter (fun ℱ => IsDirectSubfamily r ℱ ∧ ℱ.Nonempty) ⊆ ℳ.powerset :=
          Finset.filter_subset _ _
        have hrew : ∀ ℱ : Finset (Submodule 𝔽 (Fin k → 𝔽)),
            ρ * β_sieve ^ ℱ.card * u₀ ^ ℱ.card = ρ * (β_sieve * u₀) ^ ℱ.card := fun ℱ => by
          rw [mul_pow]; ring
        simp_rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ρ * (1 + β_sieve * u₀) ^ ℳ.card := by
        rw [← Finset.mul_sum]
        congr 1
        have hbin : (1 + β_sieve * u₀) ^ ℳ.card = ∑ ℱ ∈ ℳ.powerset, (β_sieve * u₀) ^ ℱ.card := by
          rw [add_comm, add_pow]
          have hfib := Finset.sum_fiberwise_of_maps_to (s := ℳ.powerset) (t := Finset.range (ℳ.card + 1))
            (g := Finset.card) (f := fun ℱ => (β_sieve * u₀) ^ ℱ.card) (fun ℱ hℱ => by
              rw [mem_range, Nat.lt_succ_iff]
              exact Finset.card_le_card (mem_powerset.mp hℱ))
          rw [← hfib]
          apply Finset.sum_congr rfl
          intro l _
          rw [Finset.sum_congr rfl (fun ℱ hℱ => by rw [(mem_filter.mp hℱ).2]),
              Finset.sum_const, nsmul_eq_mul, one_pow, mul_one, mul_comm]
          congr 1
          have hcard_eq : (ℳ.powerset.filter fun ℱ => ℱ.card = l).card = ℳ.card.choose l := by
            rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
          exact_mod_cast hcard_eq.symm
        exact hbin.symm
    _ ≤ ρ * Real.exp (β_sieve * lam') := by
        apply mul_le_mul_of_nonneg_left _ hρ_pos.le
        have h1 : 1 + β_sieve * u₀ ≤ Real.exp (β_sieve * u₀) := by
          linarith [Real.add_one_le_exp (β_sieve * u₀)]
        calc (1 + β_sieve * u₀) ^ ℳ.card
            ≤ (Real.exp (β_sieve * u₀)) ^ ℳ.card :=
              pow_le_pow_left₀ (by positivity) h1 _
          _ = Real.exp ((ℳ.card : ℝ) * (β_sieve * u₀)) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (β_sieve * lam') := by
              congr 1; dsimp only [lam']; ring

/-- **Lemma 10 (`lem:stopped-sieve`)**: Stopped Direct-Sum Inclusion–Exclusion.
Compares the void probability `Pr[∑_{S ∈ ℳ} I_S = 0]` of two `{0, 1}`-valued random processes
on finite probability spaces `(Ω₁, P₁)` and `(Ω₂, P₂)` satisfying direct-sum matching and
conditional intersection bounds. -/
theorem lem_stopped_sieve {k r : ℕ}
    (ℳ : Finset (Submodule 𝔽 (Fin k → 𝔽)))
    (hℳ_dim : ∀ S ∈ ℳ, Module.finrank 𝔽 S = r)
    {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [Fintype Ω₂]
    (P₁ : Ω₁ → ℝ) (hP₁ : IsProbDist P₁)
    (P₂ : Ω₂ → ℝ) (hP₂ : IsProbDist P₂)
    (I₁ : Submodule 𝔽 (Fin k → 𝔽) → Ω₁ → Prop)
    (I₂ : Submodule 𝔽 (Fin k → 𝔽) → Ω₂ → Prop)
    {u₀ ρ β_sieve : ℝ} (hu₀_nn : 0 ≤ u₀) (hρ_pos : 0 < ρ) (hβ_ge : 1 ≤ β_sieve)
    -- Hypothesis 1: Direct-sum matching
    (hmatch₁ : ∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ →
      (∑ ω : Ω₁, if ∀ T ∈ ℱ, I₁ T ω then P₁ ω else 0) = u₀ ^ ℱ.card)
    (hmatch₂ : ∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ →
      (∑ ω : Ω₂, if ∀ T ∈ ℱ, I₂ T ω then P₂ ω else 0) = u₀ ^ ℱ.card)
    -- Hypothesis 2: Conditional intersection bound (in both processes)
    (hinter₁ : ∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ → ℱ.Nonempty →
      (∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
        ∑ ω : Ω₁, if I₁ S ω ∧ ∀ T ∈ ℱ, I₁ T ω then P₁ ω else 0)
        ≤ ρ * β_sieve ^ ℱ.card * u₀ ^ ℱ.card)
    (hinter₂ : ∀ ℱ ∈ ℳ.powerset, IsDirectSubfamily r ℱ → ℱ.Nonempty →
      (∑ S ∈ (ℳ \ ℱ).filter (fun S => S ⊓ ℱ.sup id ≠ ⊥),
        ∑ ω : Ω₂, if I₂ S ω ∧ ∀ T ∈ ℱ, I₂ T ω then P₂ ω else 0)
        ≤ ρ * β_sieve ^ ℱ.card * u₀ ^ ℱ.card) :
    let lam' : ℝ := (ℳ.card : ℝ) * u₀
    |(∑ ω : Ω₁, if ∀ S ∈ ℳ, ¬ I₁ S ω then P₁ ω else 0) -
     (∑ ω : Ω₂, if ∀ S ∈ ℳ, ¬ I₂ S ω then P₂ ω else 0)|
      ≤ 2 * ρ * Real.exp (β_sieve * lam') := by
  intro lam'
  have h1 := stopped_sieve_single ℳ hℳ_dim P₁ hP₁ I₁ hu₀_nn hρ_pos hβ_ge hmatch₁ hinter₁
  have h2 := stopped_sieve_single ℳ hℳ_dim P₂ hP₂ I₂ hu₀_nn hρ_pos hβ_ge hmatch₂ hinter₂
  have htri := abs_sub_le
    (∑ ω : Ω₁, if ∀ S ∈ ℳ, ¬ I₁ S ω then P₁ ω else 0)
    (∑ ℱ ∈ ℳ.powerset.filter (IsDirectSubfamily r), (-1 : ℝ) ^ ℱ.card * u₀ ^ ℱ.card)
    (∑ ω : Ω₂, if ∀ S ∈ ℳ, ¬ I₂ S ω then P₂ ω else 0)
  rw [abs_sub_comm (∑ ℱ ∈ ℳ.powerset.filter (IsDirectSubfamily r), _)] at htri
  linarith

end StoppedSieve

end

end InfoTheory.PaperProofs.ListDecodingBinaryLinearSieve
