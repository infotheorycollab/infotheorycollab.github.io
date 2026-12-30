import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Thm3Commutator
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.GeneralWords
import InfoTheory.Solutions.OrbitalCodesCapacitySupport.SolvableLift

/-! The solvable conjugation kernel modulo the code kernel, and the Frattini lift
(Theorem 3, Step 4).

Let `W` be a normal subgroup of `F` (the kernel of `G` on `vG`) and `H₀` a subgroup centralizing
every nonabelian chief factor `M/L` with `M ≰ L ⊔ W`. Then the derived series of `H₀`
eventually lies in `W` (`derivedSeries_le_of_CK`): the series `H₀ ⊓ (F_j ⊔ W)` has abelian
quotients. The Frattini lift then produces a solvable `L₀ ≤ H₀` with `H₀ ≤ L₀ W`, so
`vH₀ ⊆ vL₀` (`exists_solvable_orb_superset`). Factors with `M ≤ L ⊔ W` are invisible on `vG`
and need no centralizing; this replaces the passage to the faithful quotient `F = Π(G)`. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv

section Generic

variable {F : Type*} [Group F]

theorem commutator_self_le (X : Subgroup F) : ⁅X, X⁆ ≤ X := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact X.mul_mem (X.mul_mem (X.mul_mem ha hb) (X.inv_mem ha)) (X.inv_mem hb)

/-- In a factor with `M ≰ L ⊔ W`, the normal subgroup `W` centralizes `M/L`. -/
theorem le_CK_of_marked {L M W : Subgroup F} (hs : ChiefStep L M) [hW : W.Normal]
    (hm : ¬ M ≤ L ⊔ W) : W ≤ CK L M hs.normL := by
  have hMW := inf_le_of_marked hs hW hm
  have hM := hs.normM
  intro w hw m hm'
  apply hMW
  refine ⟨?_, ?_⟩
  · exact M.mul_mem (hM.conj_mem m hm' w) (M.inv_mem hm')
  · have e : w * m * w⁻¹ * m⁻¹ = w * (m * w⁻¹ * m⁻¹) := by group
    rw [e]
    exact W.mul_mem hw (hW.conj_mem _ (W.inv_mem hw) m)

/-- The derived series of a subgroup centralizing every nonabelian chief factor not absorbed
by `W` eventually lies in `W`. -/
theorem derivedSeries_le_of_CK (cs : ChiefSeries F) (W : Subgroup F) [hW : W.Normal]
    (H₀ : Subgroup F)
    (hH₀ : ∀ (j : ℕ) (hj : j < cs.len), ¬ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j →
      ¬ cs.f (j + 1) ≤ cs.f j ⊔ W → H₀ ≤ CK (cs.f j) (cs.f (j + 1)) (cs.step j hj).normL) :
    (Subgroup.derivedSeries H₀ cs.len).map H₀.subtype ≤ W := by
  have hstep : ∀ j < cs.len, ⁅H₀ ⊓ (cs.f (j + 1) ⊔ W), H₀ ⊓ (cs.f (j + 1) ⊔ W)⁆ ≤
      H₀ ⊓ (cs.f j ⊔ W) := by
    intro j hj
    have hs := cs.step j hj
    have := hs.normL
    by_cases hab : ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j
    · refine le_inf ((Subgroup.commutator_mono inf_le_left inf_le_left).trans
        (commutator_self_le H₀)) ?_
      calc ⁅H₀ ⊓ (cs.f (j + 1) ⊔ W), H₀ ⊓ (cs.f (j + 1) ⊔ W)⁆
          ≤ ⁅cs.f (j + 1) ⊔ W, cs.f (j + 1) ⊔ W⁆ :=
            Subgroup.commutator_mono inf_le_right inf_le_right
        _ ≤ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ⊔ W := commutator_sup_le _ _ W
        _ ≤ cs.f j ⊔ W := sup_le_sup_right hab W
    · have hX : H₀ ⊓ (cs.f (j + 1) ⊔ W) ≤ H₀ ⊓ (cs.f j ⊔ W) := by
        by_cases hm : cs.f (j + 1) ≤ cs.f j ⊔ W
        · exact inf_le_inf_left _ (sup_le hm le_sup_right)
        · refine le_inf inf_le_left ?_
          rintro x ⟨hxH, hxMW⟩
          obtain ⟨m, hm', w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hxMW
          have hCK := hH₀ j hj hab hm
          have hWCK := le_CK_of_marked hs hm
          have hmCK : m ∈ CK (cs.f j) (cs.f (j + 1)) hs.normL := by
            have : m * w * w⁻¹ ∈ CK (cs.f j) (cs.f (j + 1)) hs.normL :=
              Subgroup.mul_mem _ (hCK hxH) (Subgroup.inv_mem _ (hWCK hw))
            simpa using this
          have hmL : m ∈ cs.f j := inf_CK_le hs hab ⟨hmCK, hm'⟩
          exact Subgroup.mul_mem_sup hmL hw
      exact (commutator_self_le _).trans hX
  have hD : ∀ k, (Subgroup.derivedSeries H₀ k).map H₀.subtype ≤
      H₀ ⊓ (cs.f (cs.len - k) ⊔ W) := by
    intro k
    induction k with
    | zero =>
      rw [Subgroup.derivedSeries_zero, Nat.sub_zero, cs.top, top_sup_eq, inf_top_eq]
      exact Subgroup.map_subtype_le _
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ, Subgroup.map_commutator]
      by_cases hk : k < cs.len
      · have h := hstep (cs.len - k - 1) (by omega)
        rw [show cs.len - k - 1 + 1 = cs.len - k by omega] at h
        rw [show cs.len - (k + 1) = cs.len - k - 1 by omega]
        exact (Subgroup.commutator_mono ih ih).trans h
      · have hz : cs.len - (k + 1) = cs.len - k := by omega
        rw [hz]
        exact (Subgroup.commutator_mono ih ih).trans (commutator_self_le _)
  have h := hD cs.len
  rw [Nat.sub_self, cs.zero, bot_sup_eq] at h
  exact h.trans inf_le_right

/-- `H₀ / (W ∩ H₀)` is solvable under the hypotheses of `derivedSeries_le_of_CK`. -/
theorem isSolvable_quotient_of_CK (cs : ChiefSeries F) (W : Subgroup F) [hW : W.Normal]
    (H₀ : Subgroup F)
    (hH₀ : ∀ (j : ℕ) (hj : j < cs.len), ¬ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j →
      ¬ cs.f (j + 1) ≤ cs.f j ⊔ W → H₀ ≤ CK (cs.f j) (cs.f (j + 1)) (cs.step j hj).normL) :
    Group.IsSolvable (H₀ ⧸ W.subgroupOf H₀) := by
  have h := derivedSeries_le_of_CK cs W H₀ hH₀
  refine ⟨⟨cs.len, ?_⟩⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (W.subgroupOf H₀)),
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  intro x hx
  rw [Subgroup.mem_subgroupOf]
  exact h (Subgroup.mem_map_of_mem _ hx)

end Generic

section Orbit

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {v : α → Bool}

theorem comp_mul_codeKerAll (a : G) {k : G} (hk : k ∈ codeKerAll G v) :
    v ∘ ((a * k : G) : Perm α) = v ∘ (a : Perm α) := by
  funext i
  have hki : k ∈ codeKer G v i := Subgroup.mem_iInf.mp hk i
  simpa [Perm.mul_apply] using codeKer_apply hki a

/-- **Step 4 of Theorem 3 (Frattini lift).** A subgroup `H₀` of `G` that centralizes every
nonabelian chief factor not absorbed by the code kernel has the same orbit code as some solvable
subgroup of `G`. -/
theorem exists_solvable_orb_superset (cs : ChiefSeries G) (H₀ : Subgroup G)
    (hH₀ : ∀ (j : ℕ) (hj : j < cs.len), ¬ ⁅cs.f (j + 1), cs.f (j + 1)⁆ ≤ cs.f j →
      ¬ cs.f (j + 1) ≤ cs.f j ⊔ codeKerAll G v →
        H₀ ≤ CK (cs.f j) (cs.f (j + 1)) (cs.step j hj).normL) :
    ∃ L₀ : Subgroup (Perm α), Group.IsSolvable L₀ ∧
      orb v (H₀.map G.subtype) ⊆ orb v L₀ := by
  have hW := (codeKerAll_normal (G := G) (v := v))
  have hsol := isSolvable_quotient_of_CK cs (codeKerAll G v) H₀ hH₀
  obtain ⟨L, hLmap, hLsol⟩ :=
    InfoTheory.Solutions.OrbitalCodesCapacitySupport.exists_solvable_subgroup_map_eq_top
      (QuotientGroup.mk' ((codeKerAll G v).subgroupOf H₀))
      (QuotientGroup.mk'_surjective _)
  let φ : H₀ →* Perm α := G.subtype.comp H₀.subtype
  refine ⟨L.map φ, ?_, ?_⟩
  · exact Group.isSolvable_of_surjective (φ.subgroupMap_surjective L)
  · intro w hw
    obtain ⟨σ, hσ, rfl⟩ := mem_orb.mp hw
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hσ
    have hxt : (QuotientGroup.mk' ((codeKerAll G v).subgroupOf H₀)) ⟨x, hx⟩ ∈
        L.map (QuotientGroup.mk' ((codeKerAll G v).subgroupOf H₀)) := by
      rw [hLmap]; exact Subgroup.mem_top _
    obtain ⟨l, hl, hle⟩ := Subgroup.mem_map.mp hxt
    have hk : l⁻¹ * ⟨x, hx⟩ ∈ (codeKerAll G v).subgroupOf H₀ := by
      rw [← QuotientGroup.eq]
      exact hle
    rw [Subgroup.mem_subgroupOf] at hk
    refine mem_orb.mpr ⟨φ l, Subgroup.mem_map_of_mem φ hl, ?_⟩
    have hx' : x = (l : G) * ((l⁻¹ * ⟨x, hx⟩ : H₀) : G) := by simp
    change v ∘ ((x : G) : Perm α) = v ∘ (((l : G) : G) : Perm α)
    conv_lhs => rw [hx']
    exact comp_mul_codeKerAll (l : G) hk

end Orbit

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
