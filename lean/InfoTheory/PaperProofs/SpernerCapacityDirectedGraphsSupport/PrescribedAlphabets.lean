import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Final
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype

/-! Transport the disjoint-alphabet lower bound to any prescribed disjoint alphabets. -/

noncomputable section

open scoped Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private def permuteTournamentBits {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (ori : TournamentBits n) : TournamentBits n :=
  fun e => decide ((tournamentOfBits n ori).edge (σ e.val.1) (σ e.val.2))

private theorem permuteTournamentBits_iso {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (ori : TournamentBits n) :
    IsDiGraphIso (tournamentOfBits n (permuteTournamentBits σ ori))
      (tournamentOfBits n ori) σ := by
  intro u v
  change (if h : u < v then permuteTournamentBits σ ori ⟨(u, v), h⟩ = true
    else if h : v < u then permuteTournamentBits σ ori ⟨(v, u), h⟩ = false
    else False) ↔ (tournamentOfBits n ori).edge (σ u) (σ v)
  rcases lt_trichotomy u v with h | h | h
  · simp [h, permuteTournamentBits]
  · subst v
    simp [(tournamentOfBits n ori).irrefl]
  · simp only [not_lt.mpr h.le, dite_false, h, dite_true, permuteTournamentBits,
      decide_eq_false_iff_not]
    have hTour := isTournament_tournamentOfBits n ori
    exact ⟨fun hrev => (hTour.2 _ _ (σ.injective.ne (ne_of_gt h))).resolve_right hrev,
      fun huv => hTour.1 _ _ huv⟩

private theorem tournamentBits_ext {n : ℕ} {α β : TournamentBits n}
    (h : ∀ u v, (tournamentOfBits n α).edge u v ↔ (tournamentOfBits n β).edge u v) :
    α = β := by
  funext ⟨⟨u, v⟩, huv⟩
  have heq := h u v
  simp only [tournamentOfBits, huv, dite_true] at heq
  cases ha : α ⟨(u, v), huv⟩ <;> cases hb : β ⟨(u, v), huv⟩ <;> simp_all

private def permuteTournamentBitsEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (TournamentBits n) where
  toFun := permuteTournamentBits σ
  invFun := permuteTournamentBits σ.symm
  left_inv ori := tournamentBits_ext fun u v =>
    (permuteTournamentBits_iso σ.symm (permuteTournamentBits σ ori) u v).trans
      (by simpa using permuteTournamentBits_iso σ ori (σ.symm u) (σ.symm v))
  right_inv ori := tournamentBits_ext fun u v =>
    (permuteTournamentBits_iso σ (permuteTournamentBits σ.symm ori) u v).trans
      (by simpa using permuteTournamentBits_iso σ.symm ori (σ u) (σ v))

private theorem lower_bound_prob_relabel {n : ℕ} (σ : Equiv.Perm (Fin n))
    {P Q : TournamentBits n → Prop}
    (h : ∀ ori, P (permuteTournamentBits σ ori) → Q ori) :
    randomTournamentProb n P ≤ randomTournamentProb n Q := by
  let e := permuteTournamentBitsEquiv σ
  have hm : (Finset.univ.filter P).map e.symm.toEmbedding ⊆ Finset.univ.filter Q := by
    intro ori ho
    obtain ⟨ω, hω, he⟩ := Finset.mem_map.mp ho
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ori ?_⟩
    have heq : permuteTournamentBits σ ori = ω := by
      rw [← he]
      exact e.apply_symm_apply ω
    rw [heq]
    exact (Finset.mem_filter.mp hω).2
  have hc := Finset.card_le_card hm
  rw [Finset.card_map] at hc
  unfold randomTournamentProb
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

private theorem map_disjointInjectiveSpernerCode {n k : ℕ}
    (σ : Equiv.Perm (Fin n)) (ori : TournamentBits n)
    {C : Finset (Fin k → Fin n)}
    (hC : IsDisjointInjectiveSpernerCode (tournamentOfBits n (permuteTournamentBits σ ori)) k C) :
    IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) k
      (C.map ((Equiv.arrowCongr (Equiv.refl (Fin k)) σ).toEmbedding)) := by
  let e := Equiv.arrowCongr (Equiv.refl (Fin k)) σ
  have hEval (x : Fin k → Fin n) (i : Fin k) : e x i = σ (x i) := rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨i, hi⟩ := hC.1.1 u hu v hv (fun huv => hxy (congrArg e huv))
    exact ⟨i, (permuteTournamentBits_iso σ ori _ _).mp hi⟩
  · intro i x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact congrArg e (hC.1.2 i u hu v hv (σ.injective hxy))
  · intro i j hij x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hC.2 i j hij u hu v hv (σ.injective hxy)

/-- Coordinate intervals of size `n/k` can be relabeled onto any disjoint
family of subsets of that size. -/
private theorem canonicalBlocks_permutation {n k : ℕ} (A : Fin k → Finset (Fin n))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hcard : ∀ i, (A i).card = n / k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ (i : Fin k) (x : Fin n),
      i.val * (n / k) ≤ x.val → x.val < (i.val + 1) * (n / k) → σ x ∈ A i := by
  let N := n / k
  have hmul : k * N ≤ n := by
    dsimp [N]
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  let f : Fin k × Fin N → Fin n := fun x =>
    ⟨(finProdFinEquiv x : Fin (k * N)).val, (finProdFinEquiv x : Fin (k * N)).isLt.trans_le hmul⟩
  let equivA (i : Fin k) : A i ≃ Fin N := Fintype.equivFinOfCardEq (by simpa using hcard i)
  let g : Fin k × Fin N → Fin n := fun x => ((equivA x.1).symm x.2).val
  have hf : Function.Injective f := by
    intro x y h
    exact finProdFinEquiv.injective (Fin.ext (congrArg (fun z : Fin n => z.val) h))
  have hg : Function.Injective g := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    change ((equivA i).symm a).val = ((equivA j).symm b).val at h
    have hij : i = j := by
      by_contra hne
      exact (Finset.disjoint_left.mp (hdisj hne)) ((equivA i).symm a).property
        (by rw [h]; exact ((equivA j).symm b).property)
    subst j
    have hab : a = b := (equivA i).symm.injective (Subtype.ext h)
    subst b
    rfl
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, fun i x hx1 hx2 => ?_⟩
  change i.val * N ≤ x.val at hx1
  let j : Fin N := ⟨x.val - i.val * N, by
    change x.val < (i.val + 1) * N at hx2
    rw [Nat.succ_mul] at hx2
    omega⟩
  have hx : f (i, j) = x := by
    apply Fin.ext
    change j.val + N * i.val = x.val
    rw [Nat.mul_comm N i.val]
    exact Nat.sub_add_cancel hx1
  rw [← hx, hσ]
  exact ((equivA i).symm j).property

/-- The lower half of Theorem 2(1) holds for every family of prescribed disjoint
subsets of size `⌊n/k⌋`, with a probability bound independent of the family. -/
theorem thm2_part1_prescribed_alphabets (k : ℕ → ℕ)
    (hk2 : ∀ᶠ n in atTop, 2 ≤ k n)
    (hk_o : Tendsto (fun n : ℕ => (k n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0))
    {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∀ A : Fin (k n) → Finset (Fin n),
        Pairwise (fun i j => Disjoint (A i) (A j)) →
        (∀ i, (A i).card = n / k n) →
        randomTournamentProb n (fun ori =>
          ∃ C : Finset (Fin (k n) → Fin n),
            IsDisjointInjectiveSpernerCode (tournamentOfBits n ori) (k n) C ∧
            (1 - η) * (2 * (k n : ℝ) * Real.log (n : ℝ) / lambdaK (k n)) ≤ (C.card : ℝ) ∧
            ∀ x ∈ C, ∀ i, x i ∈ A i) ≥ 1 - ε := by
  filter_upwards [thm2_part1_disjoint_threshold k hk2 hk_o hη hε] with n hbound
  intro A hdisj hcard
  obtain ⟨σ, hσ⟩ := canonicalBlocks_permutation A hdisj hcard
  refine hbound.trans (lower_bound_prob_relabel σ ?_)
  rintro ori ⟨_, C, hC, hsize, halph⟩
  let e := Equiv.arrowCongr (Equiv.refl (Fin (k n))) σ
  refine ⟨C.map e.toEmbedding, map_disjointInjectiveSpernerCode σ ori hC, ?_, ?_⟩
  · simpa only [Finset.card_map] using hsize
  · intro x hx i
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    exact hσ i (y i) (halph y hy i).1 (halph y hy i).2

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
