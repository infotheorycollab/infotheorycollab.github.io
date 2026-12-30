import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.FairBitCountTail
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Overlapping

/-! Directional degree concentration for the uniform random tournament. -/

noncomputable section

open scoped Classical
open Filter InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- An in-degree or out-degree has the Hoeffding tail of n-1 independent
fair bits under the uniform tournament model. -/
theorem tournament_directional_degree_tail {n : ℕ} (hn : 2 ≤ n)
    (v : Fin n) (outgoing : Bool) {a : ℝ} (ha : 0 ≤ a) :
    randomTournamentProb n (fun ω =>
      ((n - 1 : ℕ) : ℝ) / 2 + a <
        ((Finset.univ.filter (fun u : Fin n => if outgoing then
          (tournamentOfBits n ω).edge v u else (tournamentOfBits n ω).edge u v)).card : ℝ)) ≤
      Real.exp (-(2 * a ^ 2 / ((n - 1 : ℕ) : ℝ))) := by
  let E := {p : Fin n × Fin n // p.1 < p.2}
  let V := {u : Fin n // u ≠ v}
  let test (u : V) : E := edgeBit v u.1 u.2.symm
  let other (e : E) : Fin n := if e.1.1 = v then e.1.2 else e.1.1
  have hother (u : V) : other (test u) = u.1 := by
    by_cases h : v < u.1
    · simp [other, test, edgeBit, h]
    · simp [other, test, edgeBit, h, u.2]
  let emb : V ↪ E := ⟨test, fun x y h => Subtype.ext (by simpa only [hother] using congrArg other h)⟩
  let s : Finset E := Finset.univ.map emb
  let want (e : E) := if outgoing then decide (v < other e) else decide (other e < v)
  let edge (ω : TournamentBits n) (u : Fin n) :=
    if outgoing then (tournamentOfBits n ω).edge v u else (tournamentOfBits n ω).edge u v
  have htest (ω : TournamentBits n) (u : V) : ω (test u) = want (test u) ↔ edge ω u.1 := by
    cases outgoing
    · have h := (tournamentOfBits_edge_iff_edgeBit ω u.2).symm
      rw [edgeBit_comm u.1 v u.2] at h
      simpa only [want, edge, Bool.false_eq_true, ite_false, hother, test] using h
    · simpa only [want, edge, ite_true, hother, test] using
        (tournamentOfBits_edge_iff_edgeBit ω u.2.symm).symm
  have hcard : s.card = n - 1 := by
    rw [Finset.card_map, Finset.card_univ]
    let e : V ≃ (Finset.univ.erase v : Finset (Fin n)) :=
      { toFun := fun u => ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩⟩
        invFun := fun u => ⟨u.1, (Finset.mem_erase.mp u.2).1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hcount (ω : TournamentBits n) :
      (s.filter (fun e => ω e = want e)).card =
        (Finset.univ.filter (edge ω)).card := by
    suffices h : (s.filter (fun e => ω e = want e)) =
        (Finset.univ.filter (fun u : V => edge ω u.1)).map emb by
      rw [h, Finset.card_map]
      apply Finset.card_bij (fun (u : V) _ => u.1)
      · intro u hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
      · intro u _ w _ he
        exact Subtype.ext he
      · intro u hu
        have hv : u ≠ v := by
          intro he
          subst u
          have h := (Finset.mem_filter.mp hu).2
          cases outgoing <;> exact (tournamentOfBits n ω).irrefl v h
        exact ⟨⟨u, hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩
    ext e
    constructor
    · intro he
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp he).1
      exact Finset.mem_map.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (htest ω u).mp (Finset.mem_filter.mp he).2⟩, rfl⟩
    · intro he
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp he
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨u, Finset.mem_univ _, rfl⟩,
        (htest ω u).mpr (Finset.mem_filter.mp hu).2⟩
  have hs : 0 < s.card := by rw [hcard]; omega
  have h := fair_bit_count_upper s want ha hs
  rw [hcard] at h
  have hEvent :
      (fun ω : E → Bool => ((n - 1 : ℕ) : ℝ) / 2 + a <
        ((s.filter (fun e => ω e = want e)).card : ℝ)) =
      (fun ω : E → Bool => ((n - 1 : ℕ) : ℝ) / 2 + a <
        ((Finset.univ.filter (edge ω)).card : ℝ)) := by
    funext ω
    rw [hcount ω]
  rw [hEvent] at h
  rw [randomTournamentProb_eq_boolProb]
  exact h

/-- Probability that a directional degree exceeds the balance threshold in
Theorem 3, with the factor 2n for both directions at every vertex. -/
theorem tournament_unbalanced_prob_le {n : ℕ} (hn : 2 ≤ n) :
    randomTournamentProb n (fun ω => ∃ (v : Fin n) (b : Bool),
      ((n : ℝ) - 1) / 2 + (n : ℝ) ^ (2 / 3 : ℝ) <
        ((Finset.univ.filter (fun u : Fin n => if b then
          (tournamentOfBits n ω).edge v u else (tournamentOfBits n ω).edge u v)).card : ℝ)) ≤
    2 * (n : ℝ) * Real.exp (-(2 * (n : ℝ) ^ (4 / 3 : ℝ) / ((n : ℝ) - 1))) := by
  let a := (n : ℝ) ^ (2 / 3 : ℝ)
  let Bad (i : Fin n × Bool) (ω : TournamentBits n) := ((n - 1 : ℕ) : ℝ) / 2 + a <
    ((Finset.univ.filter (fun u : Fin n => if i.2 then
      (tournamentOfBits n ω).edge i.1 u else (tournamentOfBits n ω).edge u i.1)).card : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_sub hn1
  have hunion := probability_le_sum_of_cover (Finset.univ : Finset (Fin n × Bool))
    (fun ω => ∃ (v : Fin n) (b : Bool), ((n : ℝ) - 1) / 2 + a <
      ((Finset.univ.filter (fun u : Fin n => if b then
        (tournamentOfBits n ω).edge v u else (tournamentOfBits n ω).edge u v)).card : ℝ))
    Bad (by
      rintro ω ⟨v, b, h⟩
      exact ⟨(v, b), Finset.mem_univ _, by simpa only [Bad, hcast] using h⟩)
  refine hunion.trans ?_
  have hbound (i : Fin n × Bool) (hi : i ∈ Finset.univ) :=
    tournament_directional_degree_tail hn i.1 i.2 (by positivity : 0 ≤ a)
  refine (Finset.sum_le_sum hbound).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, hcast]
  have ha : a ^ 2 = (n : ℝ) ^ (4 / 3 : ℝ) := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [ha, mul_comm (n : ℝ)]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
