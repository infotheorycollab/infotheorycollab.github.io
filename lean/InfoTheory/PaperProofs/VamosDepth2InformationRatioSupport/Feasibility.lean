import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.SymmetrizedVector
import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.CopyRows

/-! The symmetrized coupled extension of a perfect scheme satisfies every row of the relaxation. -/

open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.LinearInformationInequalityDecidability
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

/-- The dealer of a case as an element of the ground set. -/
def Case.dealerFin (c : Case) : Fin 8 := ⟨c.dealer, by cases c <;> decide⟩

theorem permute_dealer {c : Case} {p : List ℕ} (hp : p ∈ stabilizer c.dealer) :
    permute p (2 ^ c.dealer) = 2 ^ c.dealer := by
  have h : ∀ e ∈ [0, 4], ((stabilizer e).all fun p => permute p (2 ^ e) == 2 ^ e) = true := by
    decide
  have he : c.dealer ∈ [0, 4] := by rcases dealer_cases c with h | h <;> simp [h]
  simpa using List.all_eq_true.mp (h _ he) p hp

/-- Relabeling by a dealer automorphism keeps the secret entropy and all base rows. -/
theorem relabel_baseRows {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    (hP : PerfectPort c.dealerFin P) {M : ℝ}
    (hcap : ∀ i : Fin 8, i ≠ c.dealerFin → normalizedEntropy c.dealerFin P (2 ^ i.val) ≤ M)
    {p : List ℕ} (hp : p ∈ stabilizer c.dealer) :
    BaseEntropyRows c.dealerFin M
      (fun m => maskEnt (relabelByList p P) m / maskEnt P (2 ^ c.dealer)) := by
  have hpair : p ∈ pairPermutations := (List.mem_filter.mp hp).1
  have hfix : p[c.dealer]! = c.dealer := by simpa using (List.mem_filter.mp hp).2
  have hperm := stabilizer_perm hp
  have hQ : relabelByList p P = relabelDist (listToPerm p hperm) P := dite_eq_left hperm
  have hsec : maskEnt (relabelByList p P) (2 ^ c.dealer) = maskEnt P (2 ^ c.dealer) := by
    rw [hQ, maskEnt_relabelDist hperm P, permute_dealer hp]
  have hPQ : PerfectPort c.dealerFin (relabelByList p P) := by
    rw [hQ]
    exact perfectPort_relabel hpair hfix hP
  have hcapQ : ∀ i : Fin 8, i ≠ c.dealerFin →
      normalizedEntropy c.dealerFin (relabelByList p P) (2 ^ i.val) ≤ M := by
    rw [hQ]
    exact relabelDist_cap hpair hfix hcap
  have hbase := normalized_port_base c c.dealerFin rfl (relabelByList p P) hPQ M hcapQ
  have hfun : (fun m => maskEnt (relabelByList p P) m / maskEnt P (2 ^ c.dealer)) =
      normalizedEntropy c.dealerFin (relabelByList p P) := by
    funext m
    rw [← hsec]
    rfl
  rw [hfun]
  exact hbase

theorem base_width (c : Case) : 2 ^ (c.layout .base).width = 256 := by cases c <;> rfl

theorem parent_admissible (c : Case) {b : Block} (hb : b ≠ .base) :
    parent b ≠ .depthOne := by
  cases b <;> simp [parent] at hb ⊢

/-- Parent masks lie in the domain of the parent block. -/
theorem toParent_lt_parent (c : Case) {b : Block} (hb : b ≠ .base) (sp pg : ℕ) :
    (c.layout b).toParent sp pg < 2 ^ (c.layout (parent b)).width := by
  apply toParent_lt
  · cases b with
    | base => exact absurd rfl hb
    | depthOne => cases c <;> decide
    | first => cases c <;> decide
    | second => cases c <;> decide
  · cases b with
    | base => exact absurd rfl hb
    | depthOne => cases c <;> decide
    | first => cases c <;> decide
    | second => cases c <;> decide

theorem blockBar_marginal {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {b : Block}
    (hb : b ≠ .base) (hc : b ≠ .depthOne ∨ c.depthOneCopies ≠ 0) (m : ℕ)
    (hle : (nonemptyPages (c.layout b) m).length ≤ 1) :
    blockBar c P b m = blockBar c P (parent b) (pageParent (c.layout b) m) := by
  cases b with
  | base => exact absurd rfl hb
  | depthOne => exact hd1Bar_marginal c (hc.resolve_left fun h => h rfl) P m hle
  | first =>
    refine avgStab_congr fun p _ => ?_
    rw [flatCopyDist_marginal (c.layout .first) (by rw [(first_dims c).2.2.1]; decide) m hle]
  | second =>
    refine avgStab_congr fun p _ => ?_
    rw [flatCopyDist_marginal (c.layout .second) (by cases c <;> decide) m hle]

theorem blockBar_independent {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k)) {b : Block}
    (hb : b ≠ .base) (m : ℕ)
    (hsp : (c.layout b).spineMask m = 2 ^ (c.layout b).spine.length - 1) :
    blockBar c P b m + ((nonemptyPages (c.layout b) m).length - 1 : ℝ) *
        blockBar c P (parent b) (fullParent (c.layout b) 0) =
      ((nonemptyPages (c.layout b) m).map fun pg =>
        blockBar c P (parent b) (fullParent (c.layout b) pg)).sum := by
  cases b with
  | base => exact absurd rfl hb
  | depthOne => exact hd1Bar_independent c P m hsp
  | first =>
    exact avg_independent (dealer_cases c) (c.layout .first) m hsp
      (fun p => relabelByList p P) (maskEnt P (2 ^ c.dealer))
  | second =>
    exact avg_independent (dealer_cases c) (c.layout .second) m hsp
      (fun p => flatCopyDist (c.layout .first) (relabelByList p P)) (maskEnt P (2 ^ c.dealer))

theorem singleBit_lt {w u : ℕ} (h : singleBit w u = true) : u < 2 ^ w := by
  obtain ⟨r, hr, hu⟩ := List.any_eq_true.mp h
  rw [show u = 2 ^ r by simpa using hu]
  exact Nat.pow_lt_pow_right (by omega) (List.mem_range.mp hr)

/-- Structured form of manuscript Lemma 2: the vector with one coordinate for each symmetry
orbit satisfies all share-cap, Shannon, secrecy, marginal, and independence rows. -/
theorem symVec_feasible {k : ℕ} (c : Case) (P : ProbDist (Fin 8 → Fin k))
    (hP : PerfectPort c.dealerFin P) (M : ℝ)
    (hcap : ∀ i : Fin 8, i ≠ c.dealerFin → normalizedEntropy c.dealerFin P (2 ^ i.val) ≤ M) :
    Feasible c (symVec c M P) := by
  have hpos : 0 < maskEnt P (2 ^ c.dealer) := hP.secretPos
  have he := dealer_cases c
  have hrows : ∀ p ∈ stabilizer c.dealer, BaseEntropyRows c.dealerFin M
      (fun m => maskEnt (relabelByList p P) m / maskEnt P (2 ^ c.dealer)) :=
    fun p hp => relabel_baseRows c P hP hcap hp
  have hpoly := maskPolymatroid_blockBar c P hpos
  constructor
  · rfl
  · intro i hval
    cases i with
    | cap i =>
      simp only [Inequality.valid, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hval
      simp only [Inequality.row, Row.value, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_zero, symVec_one]
      rw [symVec_base c M P (show 2 ^ i < 2 ^ 8 from Nat.pow_lt_pow_right (by omega) hval.1),
        sub_nonpos, ← avgStab_const he M]
      exact avgStab_le fun p hp => (hrows p hp).cap ⟨i, hval.1⟩
        fun h => hval.2 (congrArg Fin.val h)
    | mono b lo hi =>
      simp only [Inequality.valid, Bool.and_eq_true, beq_iff_eq] at hval
      obtain ⟨⟨hlo, hhi⟩, _⟩ := hval
      obtain ⟨hc, hlt⟩ := inRange_spec hlo
      have hhi_lt : hi < 2 ^ (c.layout b).width := by
        rw [hhi]
        exact Nat.sub_lt (by positivity) (by omega)
      simp only [Inequality.row, Row.value, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_zero]
      rw [symVec_block c M P hc hlt, symVec_block c M P hc hhi_lt, sub_nonpos]
      apply (hpoly b).mono
      intro t _
      rw [hhi]
      simp only [maskSubset, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_true t.isLt
    | submod b m i j =>
      simp only [Inequality.valid, Bool.and_eq_true] at hval
      obtain ⟨⟨⟨⟨⟨hm, hi⟩, hj⟩, _⟩, _⟩, _⟩ := hval
      obtain ⟨hc, hlt⟩ := inRange_spec hm
      have h1 := Nat.or_lt_two_pow hlt (singleBit_lt hi)
      have h2 := Nat.or_lt_two_pow hlt (singleBit_lt hj)
      have h3 := Nat.or_lt_two_pow h1 (singleBit_lt hj)
      simp only [Inequality.row, Row.value, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_zero]
      rw [symVec_block c M P hc hlt, symVec_block c M P hc h1, symVec_block c M P hc h2,
        symVec_block c M P hc h3, sub_nonpos]
      exact (hpoly b).submod m i j
  · intro i hval
    cases i with
    | empty =>
      simp only [Equality.row, Row.value, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, sub_zero, Int.cast_zero]
      rw [symVec_base c M P (by omega), ← avgStab_const he 0]
      exact avgStab_congr fun p hp => (hrows p hp).empty
    | secret m =>
      simp only [Equality.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
      have hlt : m ||| 2 ^ c.dealer < 256 := Nat.or_lt_two_pow (n := 8) hval.1
        (Nat.pow_lt_pow_right (by omega) c.dealerFin.isLt)
      simp only [Equality.row, Row.value, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_sub, Int.cast_natCast]
      rw [symVec_base c M P hlt, symVec_base c M P hval.1]
      unfold gBar
      rw [← avgStab_sub,
        ← avgStab_const he ((rankMask (m ||| 2 ^ c.dealer) : ℝ) - rankMask m)]
      exact avgStab_congr fun p hp => (hrows p hp).secret m hval.1 hval.2 hlt
    | marginal b m =>
      simp only [Equality.valid, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hval
      obtain ⟨⟨hb, hm⟩, hle⟩ := hval
      obtain ⟨hc, hlt⟩ := inRange_spec hm
      simp only [Equality.row, Row.value, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Int.cast_zero]
      rw [symVec_block c M P hc hlt,
        symVec_block c M P (Or.inl (parent_admissible c hb)) (toParent_lt_parent c hb _ _),
        sub_eq_zero]
      exact blockBar_marginal c P hb hc m hle
    | independent b m =>
      simp only [Equality.valid, Bool.and_eq_true, bne_iff_ne, beq_iff_eq,
        decide_eq_true_eq] at hval
      obtain ⟨⟨⟨hb, hm⟩, hsp⟩, hlen⟩ := hval
      obtain ⟨hc, hlt⟩ := inRange_spec hm
      have hpar (pg : ℕ) : symVec c M P (coordinate c (parent b)
          ((c.layout b).toParent (2 ^ (c.layout b).spine.length - 1) pg)) =
          blockBar c P (parent b) (fullParent (c.layout b) pg) :=
        symVec_block c M P (Or.inl (parent_admissible c hb)) (toParent_lt_parent c hb _ _)
      have hind := blockBar_independent c P hb m hsp
      have hcast : (((nonemptyPages (c.layout b) m).length - 1 : ℕ) : ℝ) =
          ((nonemptyPages (c.layout b) m).length : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      simp only [Equality.row, Row.value, List.map_cons, List.sum_cons, List.map_replicate,
        List.sum_replicate, nsmul_eq_mul, Int.cast_zero, List.map_map]
      rw [symVec_block c M P hc hlt, hcast, hpar 0, sub_eq_zero, hind]
      exact congrArg List.sum (List.map_congr_left fun pg _ => (hpar pg).symm)

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
