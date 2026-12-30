import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.DisjointUnions

/-! Per-codeword maximum-likelihood success with uniform tie breaking, and the
cover bound for arbitrary (possibly overlapping) unions of orbit codes.

The per-codeword comparison follows K. Romashov, "Overlapping orbits at channel
capacity" (unrefereed note, Dec. 17, 2026): a codeword that wins in a code also
wins in any subcode containing it, with at most as many ties, and on a single
orbit the per-codeword success is constant. -/

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open InfoTheory
open InfoTheory.Problems.OrbitalCodesCapacity
open InfoTheory.Known.Certificates.OrbitalCodesCapacity
open Filter Set
open scoped BigOperators Topology

section General

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The maximum-likelihood winners in the code `C` for the output `y`. -/
noncomputable def mlWinners (W : DMC X Y) (C : Finset X) (y : Y) : Finset X :=
  C.filter fun x => W.trans x y = maxLikelihood W C y

/-- Success probability of the codeword `x` under maximum-likelihood decoding
in the code `C` with uniformly random tie breaking. -/
noncomputable def wordSuccess (W : DMC X Y) (C : Finset X) (x : X) : ℝ :=
  ∑ y, if W.trans x y = maxLikelihood W C y then
    W.trans x y / ((mlWinners W C y).card : ℝ) else 0

theorem mem_mlWinners {W : DMC X Y} {C : Finset X} {y : Y} {x : X} :
    x ∈ mlWinners W C y ↔ x ∈ C ∧ W.trans x y = maxLikelihood W C y := by
  classical
  simp [mlWinners]

theorem mlWinners_card_pos (W : DMC X Y) {C : Finset X} (hc : C.Nonempty) (y : Y) :
    0 < (mlWinners W C y).card := by
  obtain ⟨x, hx, he⟩ := exists_maxLikelihood W hc y
  exact Finset.card_pos.mpr ⟨x, mem_mlWinners.mpr ⟨hx, he.symm⟩⟩

private theorem term_le (W : DMC X Y) (C : Finset X) (x : X) (y : Y) :
    (if W.trans x y = maxLikelihood W C y then
      W.trans x y / ((mlWinners W C y).card : ℝ) else 0) ≤ W.trans x y := by
  have hW := W.nonneg x y
  split_ifs
  · rcases Nat.eq_zero_or_pos (mlWinners W C y).card with h0 | h0
    · simp [h0, hW]
    · exact div_le_self hW (by exact_mod_cast h0)
  · exact hW

private theorem term_nonneg (W : DMC X Y) (C : Finset X) (x : X) (y : Y) :
    0 ≤ (if W.trans x y = maxLikelihood W C y then
      W.trans x y / ((mlWinners W C y).card : ℝ) else 0) := by
  split_ifs
  · exact div_nonneg (W.nonneg x y) (Nat.cast_nonneg _)
  · exact le_rfl

theorem wordSuccess_nonneg (W : DMC X Y) (C : Finset X) (x : X) : 0 ≤ wordSuccess W C x :=
  Finset.sum_nonneg fun y _ => term_nonneg W C x y

theorem wordSuccess_le_one (W : DMC X Y) (C : Finset X) (x : X) : wordSuccess W C x ≤ 1 := by
  unfold wordSuccess
  calc _ ≤ ∑ y, W.trans x y := Finset.sum_le_sum fun y _ => term_le W C x y
    _ = 1 := W.sum_one x

/-- The per-codeword successes add up to the code's maximum-likelihood mass. -/
theorem sum_wordSuccess (W : DMC X Y) {C : Finset X} (hc : C.Nonempty) :
    ∑ x ∈ C, wordSuccess W C x = ∑ y, maxLikelihood W C y := by
  unfold wordSuccess
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hA : (0 : ℝ) < (mlWinners W C y).card := by exact_mod_cast mlWinners_card_pos W hc y
  rw [← Finset.sum_filter]
  change ∑ x ∈ mlWinners W C y, W.trans x y / ((mlWinners W C y).card : ℝ) = _
  rw [Finset.sum_congr rfl (fun x hx => by rw [(mem_mlWinners.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The optimal success is the average of the per-codeword successes. -/
theorem card_mul_channelSuccess_eq_sum_wordSuccess (W : DMC X Y) {C : Finset X}
    (hc : C.Nonempty) :
    (C.card : ℝ) * channelSuccess W C = ∑ x ∈ C, wordSuccess W C x := by
  rw [card_mul_channelSuccess, sum_wordSuccess W hc]

/-- A codeword's success can only increase when the code is shrunk to a
subcode that still contains it. -/
theorem wordSuccess_mono (W : DMC X Y) {O U : Finset X} (hOU : O ⊆ U) {x : X} (hx : x ∈ O) :
    wordSuccess W U x ≤ wordSuccess W O x := by
  unfold wordSuccess
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hU : W.trans x y = maxLikelihood W U y
  · have hO : W.trans x y = maxLikelihood W O y :=
      le_antisymm (likelihood_le_maxLikelihood W hx y)
        ((maxLikelihood_mono W hOU y).trans hU.ge)
    rw [if_pos hU, if_pos hO]
    have hsub : mlWinners W O y ⊆ mlWinners W U y := by
      intro z hz
      obtain ⟨hzO, hzv⟩ := mem_mlWinners.mp hz
      exact mem_mlWinners.mpr ⟨hOU hzO, by rw [hzv, ← hO, hU]⟩
    have hpos : (0 : ℝ) < (mlWinners W O y).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨x, mem_mlWinners.mpr ⟨hx, hO⟩⟩
    exact div_le_div_of_nonneg_left (W.nonneg x y) hpos
      (by exact_mod_cast Finset.card_le_card hsub)
  · rw [if_neg hU]
    exact term_nonneg W O x y

end General

section Orbit

variable {n : ℕ} (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)

private theorem orbit_comp_iff {v x : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) :
    x ∘ τ ∈ orbitCode v G ↔ x ∈ orbitCode v G := by
  constructor
  · intro h
    have h' := comp_mem_orbitCode h (G.inv_mem hτ)
    have he : (x ∘ τ) ∘ ⇑τ⁻¹ = x := by funext i; simp
    rwa [he] at h'
  · intro h
    exact comp_mem_orbitCode h hτ

private theorem maxLikelihood_orbit_comp (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n)))
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) (y : Fin n → Bool) :
    maxLikelihood ((bsc p hp0 hp1).power n) (orbitCode v G) (y ∘ τ) =
      maxLikelihood ((bsc p hp0 hp1).power n) (orbitCode v G) y := by
  set W := (bsc p hp0 hp1).power n
  set C := orbitCode v G
  have hc : C.Nonempty := orbitCode_nonempty v G
  have key : ∀ (σ : Equiv.Perm (Fin n)), σ ∈ G → ∀ z : Fin n → Bool,
      maxLikelihood W C (z ∘ σ) ≤ maxLikelihood W C z := by
    intro σ hσ z
    obtain ⟨x, hx, he⟩ := exists_maxLikelihood W hc (z ∘ σ)
    rw [he]
    have hx' : x ∘ ⇑σ⁻¹ ∈ C := comp_mem_orbitCode hx (G.inv_mem hσ)
    have ht : W.trans x (z ∘ σ) = W.trans (x ∘ ⇑σ⁻¹) z := by
      rw [← power_trans_comp_perm p hp0 hp1 (x ∘ ⇑σ⁻¹) z σ]
      congr 1
      funext i; simp
    rw [ht]
    exact likelihood_le_maxLikelihood W hx' z
  refine le_antisymm (key τ hτ y) ?_
  have h2 := key τ⁻¹ (G.inv_mem hτ) (y ∘ τ)
  have he : (y ∘ τ) ∘ ⇑τ⁻¹ = y := by funext i; simp
  rwa [he] at h2

private theorem mlWinners_card_orbit_comp (v : Fin n → Bool)
    (G : Subgroup (Equiv.Perm (Fin n))) {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G)
    (y : Fin n → Bool) :
    (mlWinners ((bsc p hp0 hp1).power n) (orbitCode v G) (y ∘ τ)).card =
      (mlWinners ((bsc p hp0 hp1).power n) (orbitCode v G) y).card := by
  set W := (bsc p hp0 hp1).power n
  refine (Finset.card_nbij' (fun x => x ∘ ⇑τ⁻¹) (fun x => x ∘ τ) ?_ ?_ ?_ ?_)
  · intro x hx
    obtain ⟨hxC, hxe⟩ := mem_mlWinners.mp (Finset.mem_coe.mp hx)
    refine Finset.mem_coe.mpr (mem_mlWinners.mpr ⟨comp_mem_orbitCode hxC (G.inv_mem hτ), ?_⟩)
    rw [← maxLikelihood_orbit_comp p hp0 hp1 v G hτ y, hxe.symm,
      ← power_trans_comp_perm p hp0 hp1 (x ∘ ⇑τ⁻¹) y τ]
    congr 1
    funext i; simp
  · intro x hx
    obtain ⟨hxC, hxe⟩ := mem_mlWinners.mp (Finset.mem_coe.mp hx)
    refine Finset.mem_coe.mpr (mem_mlWinners.mpr ⟨comp_mem_orbitCode hxC hτ, ?_⟩)
    rw [maxLikelihood_orbit_comp p hp0 hp1 v G hτ y, power_trans_comp_perm, hxe]
  · intro x _
    funext i; simp
  · intro x _
    funext i; simp

/-- On a single orbit, the per-codeword success is the same at every codeword. -/
theorem wordSuccess_orbit_comp (v : Fin n → Bool) (G : Subgroup (Equiv.Perm (Fin n)))
    {τ : Equiv.Perm (Fin n)} (hτ : τ ∈ G) (x : Fin n → Bool) :
    wordSuccess ((bsc p hp0 hp1).power n) (orbitCode v G) (x ∘ τ) =
      wordSuccess ((bsc p hp0 hp1).power n) (orbitCode v G) x := by
  unfold wordSuccess
  rw [← (compPerm τ).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show (compPerm τ) y = y ∘ ⇑τ from rfl]
  rw [power_trans_comp_perm, maxLikelihood_orbit_comp p hp0 hp1 v G hτ y,
    mlWinners_card_orbit_comp p hp0 hp1 v G hτ y]

/-- Every codeword of an orbit code succeeds with exactly the code's optimal
average success probability. -/
theorem wordSuccess_orbitCode_eq {v x : Fin n → Bool} {G : Subgroup (Equiv.Perm (Fin n))}
    (hx : x ∈ orbitCode v G) :
    wordSuccess ((bsc p hp0 hp1).power n) (orbitCode v G) x =
      1 - codeMinError p hp0 hp1 (orbitCode v G) := by
  set W := (bsc p hp0 hp1).power n
  set C := orbitCode v G
  have hc : C.Nonempty := orbitCode_nonempty v G
  have hconst : ∀ z ∈ C, wordSuccess W C z = wordSuccess W C v := by
    intro z hz
    obtain ⟨σ, hσ, rfl⟩ := mem_orbitCode.mp hz
    exact wordSuccess_orbit_comp p hp0 hp1 v G hσ v
  have hcard : (0 : ℝ) < C.card := by exact_mod_cast hc.card_pos
  have hs := card_mul_channelSuccess_eq_sum_wordSuccess W hc
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul] at hs
  have hv : wordSuccess W C v = channelSuccess W C :=
    (mul_left_cancel₀ hcard.ne' hs).symm
  rw [hconst x hx, hv, channelSuccess_eq_one_sub_codeMinError p hp0 hp1 C hc]

/-- **Cover bound for arbitrary unions of orbit codes.** Components may
overlap and use different permutation groups. With a size cutoff `k` on
component codes, the union succeeds with probability at most the
large-component success ceiling `η` plus the mass budget `m k` of the small
components, divided by the number of distinct codewords. -/
theorem orbitCodeUnion_success_le_of_cover {m : ℕ} (v : Fin m → Fin n → Bool)
    (G : Fin m → Subgroup (Equiv.Perm (Fin n)))
    (hU : (orbitCodeUnion v G).Nonempty) {k η : ℝ} (hk : 0 ≤ k) (hη : 0 ≤ η)
    (hlarge : ∀ i, k ≤ ((orbitCode (v i) (G i)).card : ℝ) →
      1 - codeMinError p hp0 hp1 (orbitCode (v i) (G i)) ≤ η) :
    1 - codeMinError p hp0 hp1 (orbitCodeUnion v G) ≤
      ((m : ℝ) * k) / (orbitCodeUnion v G).card + η := by
  classical
  set W := (bsc p hp0 hp1).power n
  set O := fun i => orbitCode (v i) (G i)
  set U := orbitCodeUnion v G
  set small : Finset (Fin m) := Finset.univ.filter fun i => ((O i).card : ℝ) < k
  set Sm := small.biUnion O
  have hsub (i : Fin m) : O i ⊆ U := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  have hpoint : ∀ x ∈ U, wordSuccess W U x ≤ η + if x ∈ Sm then 1 else 0 := by
    intro x hx
    by_cases hs : x ∈ Sm
    · rw [if_pos hs]
      linarith [wordSuccess_le_one W U x]
    · rw [if_neg hs, add_zero]
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      have hi : k ≤ ((O i).card : ℝ) := by
        by_contra hlt
        exact hs (Finset.mem_biUnion.mpr
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_not_ge hlt⟩, hxi⟩)
      calc wordSuccess W U x ≤ wordSuccess W (O i) x := wordSuccess_mono W (hsub i) hxi
        _ = 1 - codeMinError p hp0 hp1 (O i) := wordSuccess_orbitCode_eq p hp0 hp1 hxi
        _ ≤ η := hlarge i hi
  have hSm : (Sm.card : ℝ) ≤ (m : ℝ) * k := by
    calc (Sm.card : ℝ) ≤ ∑ i ∈ small, ((O i).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ small, k := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le
      _ = small.card * k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * k := by
          apply mul_le_mul_of_nonneg_right _ hk
          have := Finset.card_le_univ small
          rw [Fintype.card_fin] at this
          exact_mod_cast this
  have htot : (U.card : ℝ) * channelSuccess W U ≤ η * U.card + m * k := by
    rw [card_mul_channelSuccess_eq_sum_wordSuccess W hU]
    calc ∑ x ∈ U, wordSuccess W U x ≤ ∑ x ∈ U, (η + if x ∈ Sm then 1 else 0) :=
          Finset.sum_le_sum hpoint
      _ = η * U.card + ((U.filter fun x => x ∈ Sm).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm,
            ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ η * U.card + m * k := by
          have hf : U.filter (fun x => x ∈ Sm) ⊆ Sm := fun x hx => (Finset.mem_filter.mp hx).2
          have hc : ((U.filter fun x => x ∈ Sm).card : ℝ) ≤ Sm.card := by
            exact_mod_cast Finset.card_le_card hf
          linarith
  have hpos : (0 : ℝ) < U.card := by exact_mod_cast hU.card_pos
  rw [← channelSuccess_eq_one_sub_codeMinError p hp0 hp1 U hU]
  rw [div_add' _ _ _ hpos.ne', le_div_iff₀ hpos]
  linarith

end Orbit

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
