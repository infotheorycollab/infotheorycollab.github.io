import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.LocalLifts

/-! Lemma 4, Step 1 (localized order-three lifts), and its use in Theorem 2.

`SimTop.exists_local_three`: with a prime `ℓ`, `max(B, 2) < ℓ ≤ 2 max(B, 2)` (Bertrand), choose
two `ℓ`-cycles `α` (through `U ↦ V`) and `β` (through `U ↦ W`) whose supports meet only in
`U`; they need `2ℓ - 1 ≤ m` blocks. Their localized lifts have a commutator `c ∈ J` with
`ρ(c) = (U V W)`, supported on the blocks `U, V, W`, and `c³ = 1` (`SimTop.comm_props`).

`SimTop.alt_le_map_stab`: if every element of `G` that moves `v` moves it by more than `2B`
bits, then all these `c` fix `v`, so the stabilizer of `v` has block image containing
`Alt(Δ)` (the step of the proof of Theorem 2). -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α] {Δ : Type*} [Fintype Δ] [DecidableEq Δ]
  {G : Subgroup (Perm α)}

theorem cyc3_apply_U {U V W : Δ} (hUV : U ≠ V) (hUW : U ≠ W) : cyc3 U V W U = V := by
  simp only [cyc3, Perm.coe_mul, Function.comp_apply]
  rw [swap_apply_of_ne_of_ne hUV hUW, swap_apply_left]

theorem cyc3_apply_V {U V W : Δ} (hUW : U ≠ W) (hVW : V ≠ W) : cyc3 U V W V = W := by
  simp only [cyc3, Perm.coe_mul, Function.comp_apply]
  rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hUW) (Ne.symm hVW)]

theorem cyc3_apply_W {U V W : Δ} : cyc3 U V W W = U := by
  simp only [cyc3, Perm.coe_mul, Function.comp_apply]
  rw [swap_apply_right, swap_apply_right]

/-- An `ℓ`-cycle through `U ↦ V` on a list `U :: V :: P`. -/
theorem formPerm_props {U V : Δ} {P : Finset Δ} (hUV : U ≠ V) (hU : U ∉ P) (hV : V ∉ P)
    {ℓ : ℕ} (hℓ : P.card + 2 = ℓ) (hodd : Odd ℓ) :
    let L := U :: V :: P.toList
    L.formPerm ∈ alternatingGroup Δ ∧ L.formPerm ^ ℓ = 1 ∧ L.formPerm U = V ∧
      ∀ x, L.formPerm x ≠ x → x = U ∨ x = V ∨ x ∈ P := by
  intro L
  have hnd : L.Nodup := by
    simp only [L, List.nodup_cons, List.mem_cons, Finset.mem_toList, not_or]
    exact ⟨⟨hUV, hU⟩, hV, Finset.nodup_toList P⟩
  have hlen : L.length = ℓ := by simp [L, Finset.length_toList]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Perm.mem_alternatingGroup,
      (List.isCycle_formPerm hnd (by rw [hlen]; have := hodd.pos; omega)).sign,
      List.support_formPerm_of_nodup L hnd (fun x h => by simp [L] at h),
      List.toFinset_card_of_nodup hnd, hlen, hodd.neg_one_pow, neg_neg]
  · rw [← hlen]; exact List.formPerm_pow_length_eq_one_of_nodup (l := L) hnd
  · exact List.formPerm_apply_head U V P.toList hnd
  · intro x hx
    have := List.mem_of_formPerm_apply_ne hx
    simp only [L, List.mem_cons, Finset.mem_toList] at this
    exact this

variable {ρ : G →* Perm Δ} {Ω : Finset α} {f : α → Δ}

/-- **Lemma 4, Step 1.** -/
theorem SimTop.exists_local_three (hT : SimTop ρ Ω f) {B : ℕ}
    (hfib : ∀ c, (Ω.filter fun z => f z = c).card ≤ B) {J : Subgroup G}
    (hJ : ∀ g ∈ J, ∀ z ∉ Ω, (g : Perm α) z = z) (hA : alternatingGroup Δ ≤ J.map ρ)
    (hm : 4 * max B 2 ≤ Fintype.card Δ) {U V W : Δ} (hUV : U ≠ V) (hUW : U ≠ W)
    (hVW : V ≠ W) :
    ∃ c ∈ J, ρ c = cyc3 U V W ∧
      (∀ z, (z ∉ Ω ∨ (f z ≠ U ∧ f z ≠ V ∧ f z ≠ W)) → (c : Perm α) z = z) ∧
      (c : Perm α) ^ 3 = 1 := by
  set n := max B 2
  obtain ⟨ℓ, hp, hnℓ, hℓn⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hBn : B ≤ n := le_max_left _ _
  have h2n : 2 ≤ n := le_max_right _ _
  have hcop : Nat.Coprime B.factorial ℓ := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr ?_)
    rw [hp.dvd_factorial]; omega
  have hodd : Odd ℓ := hp.odd_of_ne_two (by omega)
  set R := (Finset.univ : Finset Δ) \ {U, V, W}
  have hRc : 2 * (ℓ - 2) ≤ R.card := by
    have h3 : ({U, V, W} : Finset Δ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hUV, hUW]),
        Finset.card_insert_of_notMem (by simp [hVW]), Finset.card_singleton]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3]
    omega
  obtain ⟨P₁, hP₁R, hP₁c⟩ := Finset.exists_subset_card_eq (s := R) (n := ℓ - 2) (by omega)
  obtain ⟨P₂, hP₂R, hP₂c⟩ := Finset.exists_subset_card_eq (s := R \ P₁) (n := ℓ - 2) (by
    rw [Finset.card_sdiff_of_subset hP₁R]; omega)
  have hnot : ∀ {P : Finset Δ}, P ⊆ R → ∀ x ∈ P, x ≠ U ∧ x ≠ V ∧ x ≠ W := by
    intro P hP x hx
    have := Finset.mem_sdiff.mp (hP hx)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at this
    exact this.2
  have hP₂R' : P₂ ⊆ R := hP₂R.trans Finset.sdiff_subset
  have hdisj : ∀ x ∈ P₂, x ∉ P₁ := fun x hx => (Finset.mem_sdiff.mp (hP₂R hx)).2
  have hℓ3 : 3 ≤ ℓ := by omega
  obtain ⟨hαA, hαℓ, hαU, hαs⟩ := formPerm_props hUV (fun h => (hnot hP₁R U h).1 rfl)
    (fun h => (hnot hP₁R V h).2.1 rfl) (show P₁.card + 2 = ℓ by omega) hodd
  obtain ⟨hβA, hβℓ, hβU, hβs⟩ := formPerm_props hUW (fun h => (hnot hP₂R' U h).1 rfl)
    (fun h => (hnot hP₂R' W h).2.2 rfl) (show P₂.card + 2 = ℓ by omega) hodd
  set α' := (U :: V :: P₁.toList).formPerm
  set β' := (U :: W :: P₂.toList).formPerm
  obtain ⟨a, haJ, ha, hafix⟩ := hT.exists_lift_cycle hfib hJ hA hαA hαℓ hcop (by omega)
  obtain ⟨d, hdJ, hd, hdfix⟩ := hT.exists_lift_cycle hfib hJ hA hβA hβℓ hcop (by omega)
  have hsupp : ∀ x, α' x ≠ x → β' x ≠ x → x = U := by
    intro x hx1 hx2
    rcases hαs x hx1 with h | h | h
    · exact h
    · rcases hβs x hx2 with h' | h' | h'
      · exact h'
      · exact absurd (h.symm.trans h') hVW
      · exact absurd h ((hnot hP₂R' x h').2.1)
    · rcases hβs x hx2 with h' | h' | h'
      · exact h'
      · exact absurd h' ((hnot hP₁R x h).2.2)
      · exact absurd h (hdisj x h')
  obtain ⟨hρc, hfix, h3⟩ := hT.comm_props ha hd hafix hdfix hαU hβU hUV hUW hVW hsupp
  exact ⟨a * d * a⁻¹ * d⁻¹, J.mul_mem (J.mul_mem (J.mul_mem haJ hdJ) (J.inv_mem haJ))
    (J.inv_mem hdJ), hρc, hfix, h3⟩

/-- The stabilizer of a word in `G`. -/
def vStab (G : Subgroup (Perm α)) (v : α → Bool) : Subgroup G where
  carrier := {g | v ∘ (g : Perm α) = v}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, Subgroup.coe_mul, Perm.coe_mul] at *
    rw [← Function.comp_assoc, ha, hb]
  one_mem' := rfl
  inv_mem' {a} ha := by
    simp only [Set.mem_setOf_eq, Subgroup.coe_inv] at *
    conv_lhs => rw [← ha]
    funext x
    simp

theorem mem_vStab {v : α → Bool} {g : G} : g ∈ vStab G v ↔ v ∘ (g : Perm α) = v := Iff.rfl

/-- **The step of Theorem 2.** If every element of `G` moving `v` moves it by more than `2B`
bits, the stabilizer of `v` has block image containing `Alt(Δ)`. -/
theorem SimTop.alt_le_map_stab (hT : SimTop ρ Ω f) {B : ℕ}
    (hfib : ∀ c, (Ω.filter fun z => f z = c).card ≤ B) {J : Subgroup G}
    (hJ : ∀ g ∈ J, ∀ z ∉ Ω, (g : Perm α) z = z) (hA : alternatingGroup Δ ≤ J.map ρ)
    (hm : 4 * max B 2 ≤ Fintype.card Δ) (v : α → Bool)
    (hdist : ∀ g : G, v ∘ (g : Perm α) ≠ v → 2 * B < hammingDist v (v ∘ (g : Perm α))) :
    alternatingGroup Δ ≤ (vStab G v).map ρ := by
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro σ hσ
  have hsupp : σ.support.Nonempty := by
    rw [← Finset.card_pos, hσ.card_support]; norm_num
  obtain ⟨U, hU⟩ := hsupp
  have hnd := hσ.nodup_iff_mem_support.mpr hU
  have heq := hσ.eq_swap_mul_swap_iff_mem_support.mpr hU
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  obtain ⟨⟨hUV, hUW⟩, hVW⟩ := hnd
  obtain ⟨c, -, hρc, hcfix, hc3⟩ := hT.exists_local_three hfib hJ hA hm hUV hUW hVW
  refine ⟨c, ?_, ?_⟩
  · by_contra hmove
    have hd := hdist c hmove
    set S₁ := Ω.filter fun z => f z = U
    set S₂ := Ω.filter fun z => f z = σ U
    set S₃ := Ω.filter fun z => f z = σ (σ U)
    have hmap : ∀ z ∈ Ω, f ((c : Perm α) z) = cyc3 U (σ U) (σ (σ U)) (f z) := by
      intro z hz; rw [hT.equiv c z hz, hρc]
    have hle := hammingDist_le_of_three v (c : Perm α) hc3 S₁ S₂ S₃
      (fun z hz => by
        obtain ⟨hzΩ, hfz⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hT.inv c z hzΩ, by rw [hmap z hzΩ, hfz, cyc3_apply_U hUV hUW]⟩)
      (fun z hz => by
        obtain ⟨hzΩ, hfz⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hT.inv c z hzΩ, by rw [hmap z hzΩ, hfz, cyc3_apply_V hUW hVW]⟩)
      (fun z hz => by
        obtain ⟨hzΩ, hfz⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hT.inv c z hzΩ, by rw [hmap z hzΩ, hfz, cyc3_apply_W]⟩)
      (fun z h1 h2 h3 => by
        apply hcfix
        by_cases hzΩ : z ∈ Ω
        · right
          refine ⟨fun h => h1 (Finset.mem_filter.mpr ⟨hzΩ, h⟩),
            fun h => h2 (Finset.mem_filter.mpr ⟨hzΩ, h⟩),
            fun h => h3 (Finset.mem_filter.mpr ⟨hzΩ, h⟩)⟩
        · left; exact hzΩ)
    have hB : S₁.card ≤ B := hfib U
    omega
  · rw [hρc, cyc3]; exact heq.symm

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
