import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.PureWreath
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.OneBit
import InfoTheory.PaperProofs.OrbitalCodesBscConverseSupport.Iso5

/-! The removal step of Theorem 1 (isolation of a small diagonal class).

`IsoCase.pureTop`: in the situation `IsoCase S G y₁` with a class of fewer than `m (log₂ m)²`
coordinates, the class, its labels and the pure part of `G` satisfy `PureTop`.

`IsoRate p c θ m₀` is the rate bound for full wreath products that Theorem 5 supplies.
`IsoCase.isolation` (Theorem 5) splits the class off.
`IsoCase.step_remove`: under `IsoRate`, the class can be split off: there is a group `K` fixing
the class pointwise, with orbits inside those of `G`, with `P_c(vK) ≥ c`, and with
`log₂ |vG| ≤ |class| (1 - θ) + log₂ |vK|`. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.OrbitalCodesBscConverse

open Equiv Real
open scoped BigOperators

universe u

variable {α : Type u} [Fintype α] [DecidableEq α]

section Iso

open Classical

variable {S : ℕ} {G : Subgroup (Perm α)} {y₁ : α}

theorem outsideFix_comap_normal {Ω : Finset α} (hinv : ∀ g : G, ∀ z ∈ Ω, (g : Perm α) z ∈ Ω) :
    ((outsideFix Ω).comap G.subtype).Normal := by
  refine ⟨fun j hj k z hz => ?_⟩
  have h1 : (k : Perm α)⁻¹ z ∉ Ω := fun h => by
    have := hinv k _ h
    rw [perm_apply_inv] at this
    exact hz this
  show (k : Perm α) ((j : Perm α) ((k : Perm α)⁻¹ z)) = z
  have h2 : (j : Perm α) ((k : Perm α)⁻¹ z) = (k : Perm α)⁻¹ z := hj _ h1
  rw [h2, perm_apply_inv]

/-- **The isolation setting holds on a small class.** -/
theorem IsoCase.pureTop (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 65536 ≤ S)
    (hB : ((cls S G y₁).card : ℝ) < (deg G y₁ : ℝ) * (logb 2 (deg G y₁ : ℝ)) ^ 2)
    [Fintype (G ⧸ bsys G y₁)] :
    PureTop (MulAction.toPermHom G (G ⧸ bsys G y₁)) (cls S G y₁) (lab S G y₁)
      ((outsideFix (cls S G y₁)).comap G.subtype) := by
  have hS' : 1024 ≤ S := by omega
  set m := deg G y₁ with hm
  have hSm : S < m := h.deg_gt h.big1
  set ρ := MulAction.toPermHom G (G ⧸ bsys G y₁)
  have hcard : Fintype.card (G ⧸ bsys G y₁) = m := by rw [Fintype.card_eq_nat_card]; rfl
  have hT : SimTop ρ (cls S G y₁) (lab S G y₁) :=
    ⟨fun g z hz => apply_mem_cls g hz, fun g z hz => by rw [h.lab_smul hI hS' g hz]; rfl⟩
  set B' := (cls S G y₁).card / m
  have hm0 : 0 < m := by omega
  have hfib : ∀ c, ((cls S G y₁).filter fun z => lab S G y₁ z = c).card ≤ B' := by
    intro c
    have := h.card_fiber hI hS' c
    exact (Nat.div_eq_of_eq_mul_left hm0 (by rw [← this]; ring)).ge
  have hJ : ∀ g ∈ (outsideFix (cls S G y₁)).comap G.subtype, ∀ z ∉ cls S G y₁,
      (g : Perm α) z = z := fun g hg z hz => hg z hz
  have hA := (altIn_iff _ _).mp (h.alt_pure hS')
  have hmR : (65536 : ℝ) ≤ m := by exact_mod_cast (by omega : 65536 ≤ m)
  have h4 := four_logb_sq_le hmR
  have hB'R : (B' : ℝ) < (logb 2 (m : ℝ)) ^ 2 := by
    have h1 : (B' : ℝ) ≤ ((cls S G y₁).card : ℝ) / m := Nat.cast_div_le
    have hmpos : (0 : ℝ) < m := by linarith
    have h2 : ((cls S G y₁).card : ℝ) / m < (logb 2 (m : ℝ)) ^ 2 := by
      rw [div_lt_iff₀ hmpos]; linarith
    linarith
  have hm4 : 4 * max B' 2 ≤ Fintype.card (G ⧸ bsys G y₁) := by
    rw [hcard]
    rcases le_total B' 2 with hb | hb
    · rw [max_eq_right hb]; omega
    · rw [max_eq_left hb]
      have : (4 * B' : ℝ) < m := by nlinarith
      exact_mod_cast this.le
  refine { toSimTop := hT, surj := fun c => ?_, pure := hJ, normal := ?_, three := ?_, big := ?_ }
  · have h1 := h.card_fiber hI hS' c
    have h2 : 0 < (cls S G y₁).card := Finset.card_pos.mpr ⟨y₁, h.mem_cls_self⟩
    have h3 : 0 < ((cls S G y₁).filter fun z => lab S G y₁ z = c).card := by
      rcases Nat.eq_zero_or_pos ((cls S G y₁).filter fun z => lab S G y₁ z = c).card with h0 | h0
      · rw [h0, mul_zero] at h1; omega
      · exact h0
    obtain ⟨z, hz⟩ := Finset.card_pos.mp h3
    exact ⟨z, (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2⟩
  · exact outsideFix_comap_normal hT.inv
  · intro U V W hUV hUW hVW
    obtain ⟨c, hcJ, hρc, hcf, -⟩ := hT.exists_local_three hfib hJ hA hm4 hUV hUW hVW
    exact ⟨c, hcJ, hρc, fun z _ h1 h2 h3 => hcf z (Or.inr ⟨h1, h2, h3⟩)⟩
  · rw [hcard]; omega

/-- **Theorem 5 (isolation of a class).** The class has `m` blocks of `B < (log₂ m)²`
coordinates. There are a group `K` fixing the class pointwise, with orbits inside those of `G`,
and a full wreath product `N ≀ S_m` with a seed `w`, such that `P_c(vG) ≤ P_c(vK)`,
`P_c(vG) ≤ 2 B! P_c(w (N ≀ S_m))` and `|vG| ≤ B! |vK| |w (N ≀ S_m)|`. -/
theorem IsoCase.isolation (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 65536 ≤ S)
    (v : α → Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hB : ((cls S G y₁).card : ℝ) < (deg G y₁ : ℝ) * (logb 2 (deg G y₁ : ℝ)) ^ 2) :
    ∃ (B : ℕ) (K : Subgroup (Perm α)) (N : Subgroup (Perm (Fin B)))
      (w : Fin (deg G y₁) × Fin B → Bool),
      (cls S G y₁).card = deg G y₁ * B ∧ 1 ≤ B ∧ (B : ℝ) < (logb 2 (deg G y₁ : ℝ)) ^ 2 ∧
      (∀ k ∈ K, ∀ z ∈ cls S G y₁, k z = z) ∧ (∀ z, orbitF K z ⊆ orbitF G z) ∧
      succ p hp0 hp1 α (orb v G) ≤ succ p hp0 hp1 α (orb v K) ∧
      succ p hp0 hp1 α (orb v G) ≤
        2 * (B.factorial : ℝ) * succ p hp0 hp1 _ (orb w (wreath N)) ∧
      (orb v G).card ≤ B.factorial * ((orb v K).card * (orb w (wreath N)).card) := by
  letI : Fintype (G ⧸ bsys G y₁) := Fintype.ofFinite _
  have hS' : 1024 ≤ S := by omega
  have hP := h.pureTop hI hS hB
  have hSm : S < deg G y₁ := h.deg_gt h.big1
  have hcard : Fintype.card (G ⧸ bsys G y₁) = deg G y₁ := by
    rw [Fintype.card_eq_nat_card]; rfl
  have hm0 : 0 < deg G y₁ := by omega
  have hmpos : (0 : ℝ) < deg G y₁ := by exact_mod_cast hm0
  obtain ⟨B, hBdef⟩ : ∃ B, B = (cls S G y₁).card / deg G y₁ := ⟨_, rfl⟩
  have hfib : ∀ Y, (fib (cls S G y₁) (lab S G y₁) Y).card = B := by
    intro Y
    have := h.card_fiber hI hS' Y
    rw [hBdef]
    exact (Nat.div_eq_of_eq_mul_left hm0 (by rw [← this, mul_comm]; rfl)).symm
  have hΩB : (cls S G y₁).card = deg G y₁ * B := by
    have h1 := h.card_fiber hI hS' (1 : G)
    rw [← h1, ← hfib (1 : G)]; rfl
  have hB1 : 1 ≤ B := by
    have h2 : 0 < (cls S G y₁).card := Finset.card_pos.mpr ⟨y₁, h.mem_cls_self⟩
    rcases Nat.eq_zero_or_pos B with h0 | h0
    · rw [hΩB, h0, mul_zero] at h2; omega
    · exact h0
  have hBL : (B : ℝ) < (logb 2 (deg G y₁ : ℝ)) ^ 2 := by
    rw [hΩB, Nat.cast_mul] at hB
    exact lt_of_mul_lt_mul_left hB hmpos.le
  obtain ⟨N, w, hNc, hNs⟩ := hP.exists_wreath v hcard hfib p hp0 hp1
  have h1 := hP.succ_le_locWreath (1 : G) v p hp0 hp1
  have h2 := hP.card_orb_split (1 : G) v
  rw [hfib, hNs] at h1
  rw [hfib, hNc] at h2
  push_cast at h1
  exact ⟨B, outStab hP v, N, w, hΩB, hB1, hBL, fun k hk z hz => hP.outStab_fix v hk hz,
    hP.orbitF_outStab v, hP.succ_le_outStab v p hp0 hp1, h1, h2⟩

/-- **The removal step (Theorem 1).** -/
theorem IsoCase.step_remove (hI : AltIndexStab.{u}) (h : IsoCase S G y₁) (hS : 65536 ≤ S)
    (v : α → Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c θ : ℝ} {m₀ : ℕ} (hm₀ : m₀ ≤ S)
    (hIso : IsoRate p hp0 hp1 c θ m₀) {A : Finset α} (hGA : G ≤ outsideFix A)
    (hsucc : c ≤ succ p hp0 hp1 α (orb v G))
    (hB : ((cls S G y₁).card : ℝ) < (deg G y₁ : ℝ) * (logb 2 (deg G y₁ : ℝ)) ^ 2) :
    ∃ K : Subgroup (Perm α), K ≤ outsideFix (A \ cls S G y₁) ∧ cls S G y₁ ⊆ A ∧ mu K < mu G ∧
      potH S K ≤ potH S G ∧ potT S K ≤ potT S G ∧ c ≤ succ p hp0 hp1 α (orb v K) ∧
      logb 2 ((orb v G).card : ℝ) ≤
        (cls S G y₁).card * (1 - θ) + logb 2 ((orb v K).card : ℝ) := by
  obtain ⟨B, K, N, w, hΩB, hB1, hBL, hKfix, hKorb, hKs, h1, h2⟩ :=
    h.isolation hI hS v p hp0 hp1 hB
  have hSm : S < deg G y₁ := h.deg_gt h.big1
  have horb : ∀ z, (orbitF K z).card ≤ (orbitF G z).card :=
    fun z => Finset.card_le_card (hKorb z)
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, hsucc.trans hKs, ?_⟩
  · intro k hk z hz
    rw [Finset.mem_sdiff, not_and_or, not_not] at hz
    rcases hz with hz | hz
    · have h3 := hKorb z (mem_orbitF.mpr ⟨⟨k, hk⟩, rfl⟩)
      rw [orbitF_eq_singleton_of_outsideFix hGA hz, Finset.mem_singleton] at h3
      exact h3
    · exact hKfix k hk z hz
  · intro z hz
    by_contra hzA
    have h3 := (mem_cls.mp hz).1.1
    rw [orbitF_eq_singleton_of_outsideFix hGA hzA, Finset.card_singleton] at h3
    omega
  · refine Finset.sum_lt_sum (fun z _ => horb z) ⟨y₁, Finset.mem_univ _, ?_⟩
    have h3 : orbitF K y₁ = {y₁} := by
      ext y
      rw [mem_orbitF, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩; exact hKfix k k.2 _ h.mem_cls_self
      · rintro rfl; exact ⟨1, rfl⟩
    rw [h3, Finset.card_singleton]
    exact h.big1.1
  · exact Finset.sum_le_sum fun z _ => psiH_mono (by omega) (horb z)
  · exact Finset.sum_le_sum fun z _ => psiT_mono (by omega) (horb z)
  · have hfac : (0 : ℝ) < B.factorial := by exact_mod_cast B.factorial_pos
    have h3 := hIso (deg G y₁) (by omega) B hB1 hBL N w (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    have hKpos : (0 : ℝ) < (orb v K).card := by exact_mod_cast (orb_nonempty v _).card_pos
    have hWpos : (0 : ℝ) < (orb w (wreath N)).card := by
      exact_mod_cast (orb_nonempty w _).card_pos
    have h4 : ((orb v G).card : ℝ) ≤
        2 * (B.factorial : ℝ) * ((orb v K).card * (orb w (wreath N)).card) := by
      have h5 : ((orb v G).card : ℝ) ≤
          (B.factorial : ℝ) * ((orb v K).card * (orb w (wreath N)).card) := by exact_mod_cast h2
      have h6 : 0 ≤ (B.factorial : ℝ) * ((orb v K).card * (orb w (wreath N)).card) := by
        positivity
      linarith
    have h6 := logb_le_logb_of_le (b := 2) (by norm_num)
      (by exact_mod_cast (orb_nonempty v G).card_pos) h4
    rw [logb_mul (by positivity) (by positivity), logb_mul hKpos.ne' hWpos.ne'] at h6
    rw [hΩB, Nat.cast_mul]
    linarith

end Iso

end InfoTheory.PaperProofs.OrbitalCodesBscConverse
