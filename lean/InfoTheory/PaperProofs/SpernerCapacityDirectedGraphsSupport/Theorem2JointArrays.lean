import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Theorem2Injective

/-! Lemma 1 applied to two candidate arrays on the same tournament. -/

noncomputable section

open scoped BigOperators Classical
open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

private def signedTest {X P : Type*} {k : ℕ}
    (e : Bool → P × Fin k → X) (s : Bool → P × Fin k → Bool) (a : Bool × P) :
    Finset (X × Bool) :=
  Finset.univ.image (fun i : Fin k => (e a.1 (a.2, i), s a.1 (a.2, i)))

private theorem signedTest_bit {X P : Type*} {k : ℕ}
    (e : Bool → P × Fin k → X) (s : Bool → P × Fin k → Bool) (a : Bool × P) (x : X) :
    (∃ v : Bool, (x, v) ∈ signedTest e s a) ↔ ∃ i : Fin k, e a.1 (a.2, i) = x := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
    exact ⟨i, (Prod.mk.inj hi).1⟩
  · rintro ⟨i, rfl⟩
    exact ⟨s a.1 (a.2, i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

private theorem signedTest_no_auto {X P : Type*} {k : ℕ}
    (e : Bool → P × Fin k → X) (s : Bool → P × Fin k → Bool)
    (hinj : ∀ b, Function.Injective (e b)) (a : Bool × P) :
    ¬ isAutomaticTest (signedTest e s a) := by
  rintro ⟨x, ht, hf⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hf
  have hij : i = j := congrArg Prod.snd
    (hinj a.1 ((Prod.mk.inj hi).1.trans (Prod.mk.inj hj).1.symm))
  subst j
  exact (by decide : true ≠ false) ((Prod.mk.inj hi).2.symm.trans (Prod.mk.inj hj).2)

private theorem signedTest_degree_le_two {X P : Type*} [Fintype P] {k : ℕ}
    (e : Bool → P × Fin k → X) (s : Bool → P × Fin k → Bool)
    (hinj : ∀ b, Function.Injective (e b)) (x : X) :
    (Finset.univ.filter (fun a : Bool × P => ∃ v : Bool, (x, v) ∈ signedTest e s a)).card ≤ 2 := by
  change _ ≤ Fintype.card Bool
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
  rintro ⟨b, p⟩ hp ⟨b', q⟩ hq he
  change b = b' at he
  subst b'
  obtain ⟨i, hi⟩ := (signedTest_bit e s (b, p) x).mp (Finset.mem_filter.mp hp).2
  obtain ⟨j, hj⟩ := (signedTest_bit e s (b, q) x).mp (Finset.mem_filter.mp hq).2
  have hpq : p = q := congrArg Prod.fst (hinj b (hi.trans hj.symm))
  exact Prod.ext rfl hpq

private theorem signedTest_usedBits {X P : Type*} [Fintype X] [Fintype P] {k : ℕ}
    (e : Bool → P × Fin k → X) (s : Bool → P × Fin k → Bool)
    (hinj : ∀ b, Function.Injective (e b)) :
    let edges (b : Bool) := Finset.univ.image (e b)
    let rem := Finset.univ.filter (fun a => ¬ isAutomaticTest (signedTest e s a))
    Finset.univ.filter (fun x : X => ∃ a ∈ rem, ∃ v : Bool, (x, v) ∈ signedTest e s a) =
      edges false ∪ edges true := by
  intro edges rem
  ext x
  constructor
  · intro hx
    obtain ⟨⟨b, p⟩, _, hv⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨i, hi⟩ := (signedTest_bit e s (b, p) x).mp hv
    have he : x ∈ edges b := Finset.mem_image.mpr ⟨(p, i), Finset.mem_univ _, hi⟩
    cases b
    · exact Finset.mem_union_left _ he
    · exact Finset.mem_union_right _ he
  · intro hx
    have hsurj (b : Bool) (hb : x ∈ edges b) :
        x ∈ Finset.univ.filter (fun x : X => ∃ a ∈ rem, ∃ v : Bool, (x, v) ∈ signedTest e s a) := by
      obtain ⟨⟨p, i⟩, _, hi⟩ := Finset.mem_image.mp hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(b, p),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, signedTest_no_auto e s hinj _⟩,
        (signedTest_bit e s (b, p) x).mpr ⟨i, hi⟩⟩⟩
    exact (Finset.mem_union.mp hx).elim (hsurj false) (hsurj true)

private theorem joint_signed_test_prob {X P : Type*} [Fintype X] [Fintype P]
    {k : ℕ} (hk : 2 ≤ k) (e : Bool → P × Fin k → X) (s : Bool → P × Fin k → Bool)
    (hinj : ∀ b, Function.Injective (e b)) :
    let edges (b : Bool) := Finset.univ.image (e b)
    boolProb X (fun ω => ∀ a : Bool × P, nonconstTest (signedTest e s a) ω) ≤
      pkParam k ^ (((edges false ∪ edges true).card : ℝ) / (k : ℝ)) := by
  have hcard (a : Bool × P) : (signedTest e s a).card ≤ k :=
    Finset.card_image_le.trans_eq (by simp)
  have bound := lemma1_hetero_finner hk (signedTest e s) hcard
    (fun x => (signedTest_degree_le_two e s hinj x).trans hk)
  dsimp only at bound
  rw [signedTest_usedBits e s hinj] at bound
  exact bound

set_option maxHeartbeats 1000000 in
private theorem disjoint_arrays_joint_prob_le_union {n m k : ℕ} (hk : 2 ≤ k)
    (f : Bool → Fin m → Fin k → Fin n)
    (hf : ∀ b i, Function.Injective (fun r : Fin m => f b r i))
    (hdisj : ∀ b (i j : Fin k), i ≠ j → ∀ r s : Fin m, f b r i ≠ f b s j) :
    let E (b : Bool) := Finset.univ.image (arrayEdgeOf (f b) (hf b))
    randomTournamentProb n (fun ω => ∀ b (r s : Fin m), r ≠ s →
      ∃ i : Fin k, (tournamentOfBits n ω).edge (f b r i) (f b s i)) ≤
      pkParam k ^ (((E false ∪ E true).card : ℝ) / (k : ℝ)) := by
  intro edges
  let X := {p : Fin n × Fin n // p.1 < p.2}
  let P := {p : Fin m × Fin m // p.1 < p.2}
  let e (b : Bool) := arrayEdgeOf (f b) (hf b)
  let s (b : Bool) (a : P × Fin k) : Bool := decide (f b a.1.1.1 a.2 < f b a.1.1.2 a.2)
  have hTest (b : Bool) (p : P) :
      signedTest e s (b, p) = arrayRowPairTest (f b) (hf b) p.1.1 p.1.2 p.2 := by
    ext z
    simp only [signedTest, arrayRowPairTest, Finset.mem_image, Finset.mem_univ, true_and,
      e, s, arrayEdgeOf, P]
  have hinj (b : Bool) : Function.Injective (e b) := disjoint_array_edge_injective (f b) (hf b) (hdisj b)
  have hP : (fun ω : TournamentBits n => ∀ b (r s : Fin m), r ≠ s →
      ∃ i : Fin k, (tournamentOfBits n ω).edge (f b r i) (f b s i)) =
      (fun ω : X → Bool => ∀ a : Bool × P, nonconstTest (signedTest e s a) ω) := by
    funext ω
    apply propext
    constructor
    · intro h ⟨b, p⟩
      rw [hTest]
      exact (array_sperner_iff_tests (f b) (hf b) ω).mp (h b) p
    · intro h b
      exact (array_sperner_iff_tests (f b) (hf b) ω).mpr (fun p => by
        rw [← hTest b p]
        exact h (b, p))
  have hProb := (randomTournamentProb_eq_boolProb n _).trans (congrArg (boolProb X) hP)
  have hBound := hProb.trans_le (joint_signed_test_prob hk e s hinj)
  apply hBound.trans_eq
  apply congrArg (fun F : Finset X => pkParam k ^ ((F.card : ℝ) / (k : ℝ)))
  ext x
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, edges, e]

set_option maxHeartbeats 600000 in
/-- Each candidate uses a bit at most once. The two candidates therefore meet
the multiplicity bound in Lemma 1, and its exponent counts the union of their
edge sets. -/
theorem disjoint_arrays_joint_prob_le {n m k : ℕ} (hk : 2 ≤ k)
    (f : Bool → Fin m → Fin k → Fin n)
    (hf : ∀ b i, Function.Injective (fun r : Fin m => f b r i))
    (hdisj : ∀ b (i j : Fin k), i ≠ j → ∀ r s : Fin m, f b r i ≠ f b s j) :
    let E (b : Bool) := Finset.univ.image (arrayEdgeOf (f b) (hf b))
    randomTournamentProb n (fun ω => ∀ b (r s : Fin m), r ≠ s →
      ∃ i : Fin k, (tournamentOfBits n ω).edge (f b r i) (f b s i)) ≤
    pkParam k ^ (2 * m.choose 2) *
      pkParam k ^ (-((E false ∩ E true).card : ℝ) / (k : ℝ)) := by
  intro edges
  let e (b : Bool) := arrayEdgeOf (f b) (hf b)
  have hinj (b : Bool) : Function.Injective (e b) := disjoint_array_edge_injective (f b) (hf b) (hdisj b)
  have heq (b : Bool) : (edges b).card = m.choose 2 * k := by
    change (Finset.univ.image (e b)).card = _
    rw [Finset.card_image_of_injective _ (hinj b), Finset.card_univ, Fintype.card_prod,
      card_increasingRowPairs, Fintype.card_fin]
  have htotal : ((edges false ∪ edges true).card : ℝ) + ((edges false ∩ edges true).card : ℝ) =
      2 * (m.choose 2 : ℝ) * (k : ℝ) := by
    have h := Finset.card_union_add_card_inter (edges false) (edges true)
    rw [heq false, heq true, ← two_mul, ← mul_assoc] at h
    exact_mod_cast h
  have hratio : ((edges false ∪ edges true).card : ℝ) / (k : ℝ) =
      ((2 * m.choose 2 : ℕ) : ℝ) + -((edges false ∩ edges true).card : ℝ) / (k : ℝ) := by
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk0]
    linarith only [htotal]
  have hL := disjoint_arrays_joint_prob_le_union hk f hf hdisj
  change randomTournamentProb n (fun ω => ∀ b (r s : Fin m), r ≠ s →
      ∃ i : Fin k, (tournamentOfBits n ω).edge (f b r i) (f b s i)) ≤
    pkParam k ^ (((edges false ∪ edges true).card : ℝ) / (k : ℝ)) at hL
  rw [hratio, Real.rpow_add (pkParam_pos hk), Real.rpow_natCast] at hL
  exact hL

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
