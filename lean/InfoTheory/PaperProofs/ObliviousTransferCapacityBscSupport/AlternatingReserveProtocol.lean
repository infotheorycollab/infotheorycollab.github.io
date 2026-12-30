import InfoTheory.PaperProofs.ObliviousTransferCapacityBscSupport.AlternatingReserveCore

/-!
# Alternating-Reserve Interactive OT Protocol (Theorem 1, Steps 2–3)

Constructs the genuine `n`-use `0`-position-label interactive passive OT protocol
`arProtocol` over `BSC(p)` for any `m ≥ 1` with `d_m = 1 - (1 - p)^m ≤ 1/4`,
depth `K ≥ 1`, margin `η ∈ (0, 1/4)`, and block count `N = n / m`, and proves:
- **Step 2 (Slepian–Wolf block-level coupling):**
  `Pr(E_dec ∪ E_abort) ≤ (2 M + 1) exp(-N c₀)` for an explicit `c₀ > 0`,
  and reply length `b / N ≤ (h(d) + 2 d)/(1 - 2 d) + m (2 d)^K + (M + m) η + (M + m + 1)/N`.
- **Step 3 (Privacy amplification, correctness, full-view secrecy, 0-position-label):**
  Correctness `errProb ≤ ν_N`, Bob's privacy `bobLeakage ≤ h(2 ν_N)` (via Lemma 2),
  Alice's privacy `aliceLeakage ≤ ε_N ℓ + h(ε_N)` (via injectivity on `G_{b₀, w}`,
  Lemma 1, and Lemma 2), and `IsPositionLabel p hp0 hp1 0` (via Proposition 1).
- **Theorem 1 (`alternating_reserve_achievability`, `alternating_reserve_posLabelCapacity_le`):**
  Every nonnegative rate `R < h(p) - (h(d_m) + 2 d_m)/(m (1 - 2 d_m))` satisfies
  `IsAchievableOTRate p hp0 hp1 R ∧ IsAchievablePosLabelRate p hp0 hp1 R`,
  and `h(p) - (h(d_m) + 2 d_m)/(m (1 - 2 d_m)) ≤ posLabelCapacity p hp0 hp1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.ObliviousTransferCapacityBsc

noncomputable instance instDecidableEqTreeCheckIdx {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4}
    {K : ℕ} {v : IdealTreeNode m d} : DecidableEq (TreeCheckIdx hd K v) :=
  Classical.decEq _

/-! ### Part 1: Pre-Order Check Traversal and Parity-Table Tree Execution -/

/-- Pre-order topological traversal of all checks in the tree of depth `K` rooted at `v`. -/
noncomputable def checkOrder {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    (K : ℕ) → (v : IdealTreeNode m d) → List (TreeCheckIdx hd K v)
  | 0, _ => []
  | K + 1, v =>
    (List.finRange (halvingCheckList v.Pv).length).map TreeCheckIdx.here ++
    ((List.finRange (halvingCheckList v.Pv).length).flatMap fun j =>
      (checkOrder hd K (childNode hd v j)).map (TreeCheckIdx.child j))

lemma mem_checkOrder {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d) (c : TreeCheckIdx hd K v), c ∈ checkOrder hd K v
  | 0, _, c => nomatch c
  | K + 1, v, .here j => by
    unfold checkOrder
    rw [List.mem_append]; left
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  | K + 1, v, .child j sub => by
    unfold checkOrder
    rw [List.mem_append]; right
    rw [List.mem_flatMap]
    refine ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨sub, mem_checkOrder hd K (childNode hd v j) sub, rfl⟩⟩

lemma nodup_checkOrder {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d), (checkOrder hd K v).Nodup
  | 0, _ => List.nodup_nil
  | K + 1, v => by
    unfold checkOrder
    rw [List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact (List.nodup_finRange _).map (fun _ _ h => by cases h; rfl)
    · rw [List.nodup_flatMap]
      refine ⟨fun j _ => (nodup_checkOrder hd K (childNode hd v j)).map
          (fun _ _ h => by cases h; rfl), ?_⟩
      refine (List.nodup_finRange _).pairwise_of_forall_ne fun j₁ _ j₂ _ hne => ?_
      intro c hc₁ hc₂
      rcases List.mem_map.mp hc₁ with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hc₂ with ⟨_, _, heq⟩
      cases heq; exact hne rfl
    · intro c₁ hc₁ c₂ hc₂ heq
      subst heq
      rcases List.mem_map.mp hc₁ with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hc₂ with ⟨_, _, hmap⟩
      rcases List.mem_map.mp hmap with ⟨_, _, hcon⟩
      cases hcon

/-- Index of a check `c` in `checkOrder hd K v`. -/
noncomputable def checkPos {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {K : ℕ} {v : IdealTreeNode m d}
    (c : TreeCheckIdx hd K v) : Fin (checkOrder hd K v).length :=
  ⟨(checkOrder hd K v).idxOf c, List.idxOf_lt_length_iff.mpr (mem_checkOrder hd K v c)⟩

lemma checkOrder_get_checkPos {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {K : ℕ} {v : IdealTreeNode m d}
    (c : TreeCheckIdx hd K v) :
    (checkOrder hd K v).get (checkPos c) = c := by
  simp [checkPos]

lemma checkPos_get {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {K : ℕ} {v : IdealTreeNode m d}
    (t : Fin (checkOrder hd K v).length) :
    checkPos ((checkOrder hd K v).get t) = t := by
  ext
  exact (nodup_checkOrder hd K v).idxOf_getElem t.1 t.2

/-- Pre-order property: every `.here j'` with `j' < j` precedes `.here j`, and every
    `.here j'` with `j' ≤ j` precedes `.child j sub`, and `sub₁` precedes `sub₂` in child
    iff `.child j sub₁` precedes `.child j sub₂`. -/
lemma checkPos_here_lt_here {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {K : ℕ} {v : IdealTreeNode m d}
    {j₁ j₂ : Fin (halvingCheckList v.Pv).length} (h : j₁.1 < j₂.1) :
    (checkPos (TreeCheckIdx.here (hd := hd) (K := K) j₁)).1 <
    (checkPos (TreeCheckIdx.here (hd := hd) (K := K) j₂)).1 := by
  have hget : ∀ j : Fin (halvingCheckList v.Pv).length,
      (checkOrder hd (K + 1) v).get ⟨j.1, by
        rw [checkOrder, List.length_append, List.length_map, List.length_finRange]; omega⟩ =
      TreeCheckIdx.here j := by
    intro j
    rw [List.get_eq_getElem]
    simp only [checkOrder]
    rw [List.getElem_append_left (by simp [j.2]), List.getElem_map, List.getElem_finRange]
    rfl
  have hidx : ∀ j : Fin (halvingCheckList v.Pv).length,
      (checkPos (TreeCheckIdx.here (hd := hd) (K := K) j)).1 = j.1 := by
    intro j
    have h1 := checkPos_get (hd := hd) (K := K + 1) (v := v)
      ⟨j.1, by rw [checkOrder, List.length_append, List.length_map, List.length_finRange]; omega⟩
    rw [hget j] at h1
    exact congrArg Fin.val h1
  rw [hidx j₁, hidx j₂]; exact h

lemma checkPos_here_lt_child {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {K : ℕ} {v : IdealTreeNode m d}
    (j₁ j₂ : Fin (halvingCheckList v.Pv).length) (sub : TreeCheckIdx hd K (childNode hd v j₂)) :
    (checkPos (TreeCheckIdx.here (hd := hd) (K := K) j₁)).1 <
    (checkPos (TreeCheckIdx.child j₂ sub)).1 := by
  have hlen : (halvingCheckList v.Pv).length ≤ (checkPos (TreeCheckIdx.child j₂ sub)).1 := by
    by_contra hlt; push_neg at hlt
    have hg := checkOrder_get_checkPos (TreeCheckIdx.child j₂ sub)
    rw [List.get_eq_getElem] at hg
    simp only [checkOrder] at hg
    rw [List.getElem_append_left (by simp [hlt]), List.getElem_map] at hg
    cases hg
  have h1 : (checkPos (TreeCheckIdx.here (hd := hd) (K := K) j₁)).1 < (halvingCheckList v.Pv).length := by
    have hget : (checkOrder hd (K + 1) v).get ⟨j₁.1, by
        rw [checkOrder, List.length_append, List.length_map, List.length_finRange]; omega⟩ =
      TreeCheckIdx.here j₁ := by
      rw [List.get_eq_getElem]
      simp only [checkOrder]
      rw [List.getElem_append_left (by simp [j₁.2]), List.getElem_map, List.getElem_finRange]
      rfl
    have hp := checkPos_get (hd := hd) (K := K + 1) (v := v)
      ⟨j₁.1, by rw [checkOrder, List.length_append, List.length_map, List.length_finRange]; omega⟩
    rw [hget] at hp
    have : (checkPos (TreeCheckIdx.here (hd := hd) (K := K) j₁)).1 = j₁.1 := congrArg Fin.val hp
    omega
  omega

/-- Exact position of `.child j x` in `checkOrder hd (K + 1) v` (shifted by prefix length). -/
lemma checkPos_child_eq {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} {K : ℕ} {v : IdealTreeNode m d}
    (j : Fin (halvingCheckList v.Pv).length) (x : TreeCheckIdx hd K (childNode hd v j)) :
    (checkPos (TreeCheckIdx.child j x)).1 =
      (halvingCheckList v.Pv).length +
      (((List.finRange (halvingCheckList v.Pv).length).take j.1).map
        (fun j' => (checkOrder hd K (childNode hd v j')).length)).sum +
      (checkPos x).1 := by
  set pref := (halvingCheckList v.Pv).length +
    (((List.finRange (halvingCheckList v.Pv).length).take j.1).map
      (fun j' => (checkOrder hd K (childNode hd v j')).length)).sum
  have hdecomp : checkOrder hd (K + 1) v =
      ((List.finRange (halvingCheckList v.Pv).length).map TreeCheckIdx.here ++
        ((List.finRange (halvingCheckList v.Pv).length).take j.1).flatMap
          (fun j' => (checkOrder hd K (childNode hd v j')).map (TreeCheckIdx.child j'))) ++
      ((checkOrder hd K (childNode hd v j)).map (TreeCheckIdx.child j)) ++
      (((List.finRange (halvingCheckList v.Pv).length).drop (j.1 + 1)).flatMap
        (fun j' => (checkOrder hd K (childNode hd v j')).map (TreeCheckIdx.child j'))) := by
    rw [checkOrder]
    have hfr : List.finRange (halvingCheckList v.Pv).length =
        (List.finRange (halvingCheckList v.Pv).length).take j.1 ++
        [j] ++
        (List.finRange (halvingCheckList v.Pv).length).drop (j.1 + 1) := by
      have h1 := (List.take_append_drop j.1 (List.finRange (halvingCheckList v.Pv).length)).symm
      have h2 : (List.finRange (halvingCheckList v.Pv).length).drop j.1 =
          j :: (List.finRange (halvingCheckList v.Pv).length).drop (j.1 + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [j.2]), List.getElem_finRange]
        simp
      rw [h2] at h1
      simpa [List.append_assoc] using h1
    conv_lhs => arg 2; rw [hfr]
    simp [List.flatMap_append, List.append_assoc]
  have hpref_len :
      ((List.finRange (halvingCheckList v.Pv).length).map TreeCheckIdx.here ++
        ((List.finRange (halvingCheckList v.Pv).length).take j.1).flatMap
          (fun j' => (checkOrder hd K (childNode hd v j')).map (TreeCheckIdx.child j'))).length = pref := by
    rw [List.length_append, List.length_map, List.length_finRange, List.length_flatMap]
    dsimp only [pref]; congr 1
    congr 1; exact List.map_congr_left fun j' _ => List.length_map _
  have hlt_len : pref + (checkPos x).1 < (checkOrder hd (K + 1) v).length := by
    rw [hdecomp, List.length_append, List.length_append, hpref_len, List.length_map]
    omega
  have hget : (checkOrder hd (K + 1) v).get ⟨pref + (checkPos x).1, hlt_len⟩ =
      TreeCheckIdx.child j x := by
    rw [List.get_eq_getElem]
    simp only [hdecomp]
    rw [List.getElem_append_left (by rw [List.length_append, hpref_len, List.length_map]; omega)]
    rw [List.getElem_append_right (by rw [hpref_len]; omega)]
    simp only [hpref_len, Nat.add_sub_cancel_left, List.getElem_map]
    exact congrArg (TreeCheckIdx.child j) (checkOrder_get_checkPos x)
  have hp := checkPos_get (hd := hd) (K := K + 1) (v := v) ⟨pref + (checkPos x).1, hlt_len⟩
  rw [hget] at hp
  exact congrArg Fin.val hp

/-- Extract per-check stop bits from a `TreeSignal`. -/
noncomputable def stopsOfSignal {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → TreeSignal hd K v → TreeCheckIdx hd K v → Bool
  | _ + 1, _, .done, _ => false
  | _ + 1, _, .branch j _, .here j' => decide (j = j')
  | _ + 1, _, .branch j sub, .child j' c =>
    if h : j' = j then stopsOfSignal sub (h ▸ c) else false

/-- Reconstruct a `TreeSignal` from per-check stop bits. -/
noncomputable def signalFromStops {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → (TreeCheckIdx hd K v → Bool) → TreeSignal hd K v
  | 0, _, _ => TreeSignal.drop
  | K + 1, v, stops =>
    match firstTrue (fun j : Fin (halvingCheckList v.Pv).length => stops (.here j)) with
    | none => TreeSignal.done
    | some j => TreeSignal.branch j (signalFromStops (fun c => stops (.child j c)))

lemma signalFromStops_stopsOfSignal {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    ∀ {K : ℕ} {v : IdealTreeNode m d} (s : TreeSignal hd K v),
      signalFromStops (stopsOfSignal s) = s
  | 0, _, .drop => rfl
  | K + 1, v, .done => by
    rw [signalFromStops]
    have hnone : firstTrue (fun j : Fin (halvingCheckList v.Pv).length =>
        stopsOfSignal (TreeSignal.done (hd := hd) (K := K) (v := v)) (.here j)) = none :=
      (firstTrue_eq_none_iff _).mpr fun _ => rfl
    rw [hnone]
  | K + 1, v, .branch j sub => by
    rw [signalFromStops]
    have hsome : firstTrue (fun j' : Fin (halvingCheckList v.Pv).length =>
        stopsOfSignal (TreeSignal.branch j sub) (.here j')) = some j := by
      rw [firstTrue_eq_some_iff]
      refine ⟨fun i => ?_, by simp [stopsOfSignal]⟩
      simp only [stopsOfSignal, decide_eq_false_iff_not]
      intro heq; have h1 := congrArg Fin.val heq; simp only at h1; have h2 := i.2; omega
    rw [hsome]; dsimp only
    congr 1
    have hfn : (fun c => stopsOfSignal (TreeSignal.branch j sub) (.child j c)) = stopsOfSignal sub := by
      funext c; simp [stopsOfSignal]
    rw [hfn]
    exact signalFromStops_stopsOfSignal sub

/-- Determine from per-check stop bits whether a block reaches check `c`. -/
noncomputable def reachesFromStops {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    {K : ℕ} → {v : IdealTreeNode m d} → (TreeCheckIdx hd K v → Bool) → TreeCheckIdx hd K v → Bool
  | _ + 1, _, stops, .here j =>
    decide (∀ j' : Fin _, j'.1 < j.1 → stops (.here j') = false)
  | _ + 1, _, stops, .child j sub =>
    stops (.here j) &&
      decide (∀ j' : Fin _, j'.1 < j.1 → stops (.here j') = false) &&
      reachesFromStops (fun c => stops (.child j c)) sub

lemma reachesFromStops_stopsOfSignal {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    ∀ {K : ℕ} {v : IdealTreeNode m d} (s : TreeSignal hd K v) (c : TreeCheckIdx hd K v),
      reachesFromStops (stopsOfSignal s) c = signalReaches c s
  | 0, _, _, c => nomatch c
  | K + 1, _, .done, .here j => by simp [reachesFromStops, stopsOfSignal, signalReaches]
  | K + 1, _, .done, .child j sub => by simp [reachesFromStops, stopsOfSignal, signalReaches]
  | K + 1, _, .branch j' _, .here j => by
    simp only [reachesFromStops, stopsOfSignal, signalReaches, decide_eq_false_iff_not]
    by_cases h : j.1 ≤ j'.1
    · rw [decide_eq_true h, decide_eq_true]
      intro i hi heq; have := congrArg Fin.val heq; omega
    · rw [decide_eq_false h, decide_eq_false]
      intro hall; exact hall j' (by omega) rfl
  | K + 1, _, .branch j' sub', .child j sub => by
    simp only [reachesFromStops, stopsOfSignal, signalReaches]
    by_cases hjj : j = j'
    · subst hjj
      simp only [↓reduceIte, ↓reduceDIte, decide_true, Bool.true_and]
      have hprev : decide (∀ i : Fin _, i.1 < j.1 → decide (j = i) = false) = true := by
        rw [decide_eq_true_eq]; intro i hi
        rw [decide_eq_false_iff_not]; intro heq; have := congrArg Fin.val heq; omega
      rw [hprev, Bool.true_and]
      exact reachesFromStops_stopsOfSignal sub' sub
    · have hne : j' ≠ j := Ne.symm hjj
      rw [dif_neg hjj, decide_eq_false hne, Bool.false_and, Bool.false_and]

/-- Ideal tree execution driven by an explicit parity table `par : TreeCheckIdx hd K v → Bool`
    instead of the full noise vector `e`. -/
noncomputable def idealBlockExecFromParities {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    (K : ℕ) → (v : IdealTreeNode m d) →
    Bool → Bool → (TreeCheckIdx hd K v → Bool) → RBTree hd K v → TreeSignal hd K v
  | 0, _, _, _, _, _ => TreeSignal.drop
  | K + 1, v, b, inReserve, par, rb =>
    if b = v.av then
      match firstTrue (fun j : Fin (halvingCheckList v.Pv).length => par (.here j) || rb.1 j) with
      | none => TreeSignal.done
      | some j =>
        TreeSignal.branch j
          (idealBlockExecFromParities hd K (childNode hd v j) b (!(par (.here j)))
            (fun c => par (.child j c)) (rb.2.2 j))
    else
      if inReserve then
        match rb.2.1 with
        | none => TreeSignal.done
        | some j =>
          TreeSignal.branch j
            (idealBlockExecFromParities hd K (childNode hd v j) b true
              (fun c => par (.child j c)) (rb.2.2 j))
      else
        TreeSignal.done

lemma idealBlockExecFromParities_eq {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d) (b inReserve : Bool) (e : Fin m → Bool) (rb : RBTree hd K v),
      idealBlockExecFromParities hd K v b inReserve (fun c => dotF2 (checkVec c) e) rb =
        idealBlockExec hd K v b inReserve e rb
  | 0, _, _, _, _, _ => rfl
  | K + 1, v, b, inReserve, e, rb => by
    rw [idealBlockExecFromParities, idealBlockExec]
    split_ifs with hba hres
    · have hfn : (fun j : Fin (halvingCheckList v.Pv).length =>
          dotF2 (checkVec (hd := hd) (K := K + 1) (TreeCheckIdx.here j)) e || rb.1 j) =
          (fun j : Fin (halvingCheckList v.Pv).length => dotF2 ((halvingCheckList v.Pv).get j) e || rb.1 j) := rfl
      dsimp only
      rw [hfn]
      cases hft : firstTrue (fun j : Fin (halvingCheckList v.Pv).length =>
          dotF2 ((halvingCheckList v.Pv).get j) e || rb.1 j) with
      | none => rfl
      | some j =>
        dsimp only [checkVec]
        congr 1
        exact idealBlockExecFromParities_eq hd K (childNode hd v j) b
          (!(dotF2 ((halvingCheckList v.Pv).get j) e)) e (rb.2.2 j)
    · cases rb.2.1 with
      | none => rfl
      | some j =>
        dsimp only [checkVec]
        congr 1
        exact idealBlockExecFromParities_eq hd K (childNode hd v j) b true e (rb.2.2 j)
    · rfl

/-- Locality of `stopsOfSignal (idealBlockExecFromParities ...) c`:
    it depends ONLY on `par` at checks `c'` that precede or equal `c` in `checkOrder`,
    are tested by `b` (`b = checkTester c'`), and are reached in the `par₂` execution! -/
lemma stopsOfSignal_idealBlockExecFromParities_congr {m : ℕ} {d : ℝ} (hd : d ≤ 1 / 4) :
    ∀ (K : ℕ) (v : IdealTreeNode m d) (b inReserve : Bool)
      (par₁ par₂ : TreeCheckIdx hd K v → Bool) (rb : RBTree hd K v)
      (c : TreeCheckIdx hd K v),
      (∀ c' : TreeCheckIdx hd K v,
        (checkPos c').1 ≤ (checkPos c).1 →
        b = checkTester c' →
        reachesFromStops (stopsOfSignal (idealBlockExecFromParities hd K v b inReserve par₂ rb)) c' = true →
        par₁ c' = par₂ c') →
      stopsOfSignal (idealBlockExecFromParities hd K v b inReserve par₁ rb) c =
      stopsOfSignal (idealBlockExecFromParities hd K v b inReserve par₂ rb) c
  | 0, _, _, _, _, _, _, c, _ => nomatch c
  | K + 1, v, b, inReserve, par₁, par₂, rb, c, hagree => by
    -- Helper: if `par₂` produces `.done` or `.branch j₂ _`, then every `.here j'` with `j' ≤ j₂` is reached.
    cases c with
    | here j =>
      by_cases hba : b = v.av
      · -- Tester case
        have hpar_reach : ∀ j' : Fin (halvingCheckList v.Pv).length, j'.1 ≤ j.1 →
            reachesFromStops (stopsOfSignal (idealBlockExecFromParities hd (K + 1) v b inReserve par₂ rb)) (.here j') = true →
            par₁ (.here j') = par₂ (.here j') := by
          intro j' hj' hreach
          apply hagree (.here j')
          · rcases lt_or_eq_of_le hj' with hlt | heq
            · exact le_of_lt (checkPos_here_lt_here hlt)
            · have : j' = j := Fin.ext heq; subst this; exact le_rfl
          · exact hba
          · exact hreach
        rw [idealBlockExecFromParities, idealBlockExecFromParities, if_pos hba, if_pos hba]
        cases h2 : firstTrue (fun i : Fin (halvingCheckList v.Pv).length => par₂ (.here i) || rb.1 i) with
        | none =>
          have hall2 := (firstTrue_eq_none_iff _).mp h2
          have hpar_le : ∀ j' : Fin (halvingCheckList v.Pv).length, j'.1 ≤ j.1 → par₁ (.here j') = par₂ (.here j') := by
            intro j' hj'
            apply hpar_reach j' hj'
            rw [idealBlockExecFromParities, if_pos hba, h2]
            simp [reachesFromStops, stopsOfSignal]
          cases h1 : firstTrue (fun i : Fin (halvingCheckList v.Pv).length => par₁ (.here i) || rb.1 i) with
          | none => rfl
          | some j₁ =>
            have hj₁ := (firstTrue_eq_some_iff _ j₁).mp h1
            simp only [stopsOfSignal]
            rw [decide_eq_false_iff_not]
            intro heq; subst heq
            have h2j := hall2 j₁
            rw [← hpar_le j₁ le_rfl] at h2j
            rw [h2j] at hj₁; cases hj₁.2
        | some j₂ =>
          have hj₂ := (firstTrue_eq_some_iff _ j₂).mp h2
          have hpar_min : ∀ j' : Fin (halvingCheckList v.Pv).length, j'.1 ≤ j.1 → j'.1 ≤ j₂.1 →
              par₁ (.here j') = par₂ (.here j') := by
            intro j' hj' hj'2
            apply hpar_reach j' hj'
            rw [idealBlockExecFromParities, if_pos hba, h2, reachesFromStops_stopsOfSignal]
            simp [signalReaches, hj'2]
          cases h1 : firstTrue (fun i : Fin (halvingCheckList v.Pv).length => par₁ (.here i) || rb.1 i) with
          | none =>
            have hall1 := (firstTrue_eq_none_iff _).mp h1
            simp only [stopsOfSignal]
            symm; rw [decide_eq_false_iff_not]
            intro heq; subst heq
            have h1j := hall1 j₂
            rw [hpar_min j₂ le_rfl le_rfl] at h1j
            rw [h1j] at hj₂; cases hj₂.2
          | some j₁ =>
            have hj₁ := (firstTrue_eq_some_iff _ j₁).mp h1
            simp only [stopsOfSignal]
            by_cases h1j : j₁ = j
            · subst h1j
              have h2j : j₂ = j₁ := by
                ext; by_contra hne
                rcases lt_trichotomy j₂.1 j₁.1 with hlt | heq | hgt
                · have := hj₁.1 ⟨j₂.1, hlt⟩
                  rw [hpar_min j₂ (le_of_lt hlt) le_rfl] at this
                  rw [this] at hj₂; cases hj₂.2
                · exact hne heq
                · have := hj₂.1 ⟨j₁.1, hgt⟩
                  rw [← hpar_min j₁ le_rfl (le_of_lt hgt)] at this
                  rw [this] at hj₁; cases hj₁.2
              simp [h2j]
            · by_cases h2j : j₂ = j
              · subst h2j
                exfalso; apply h1j; ext
                rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
                · have := hj₂.1 ⟨j₁.1, hlt⟩
                  rw [← hpar_min j₁ (le_of_lt hlt) (le_of_lt hlt)] at this
                  rw [this] at hj₁; cases hj₁.2
                · exact heq
                · have := hj₁.1 ⟨j₂.1, hgt⟩
                  rw [hpar_min j₂ le_rfl le_rfl] at this
                  rw [this] at hj₂; cases hj₂.2
              · simp [h1j, h2j]
      · -- Non-tester case: par₁, par₂ not used at `.here j`
        rw [idealBlockExecFromParities, idealBlockExecFromParities, if_neg hba, if_neg hba]
        split_ifs with hres
        · cases rb.2.1 <;> rfl
        · rfl
    | child j sub =>
      have hchild_mono : ∀ c' : TreeCheckIdx hd K (childNode hd v j),
          (checkPos c').1 ≤ (checkPos sub).1 →
          (checkPos (TreeCheckIdx.child j c')).1 ≤ (checkPos (TreeCheckIdx.child j sub)).1 := by
        intro c' hc'
        rw [checkPos_child_eq j c', checkPos_child_eq j sub]; omega
      by_cases hba : b = v.av
      · -- Tester case: compare firstTrue at root
        have hpar_here_reach : ∀ j' : Fin (halvingCheckList v.Pv).length,
            reachesFromStops (stopsOfSignal (idealBlockExecFromParities hd (K + 1) v b inReserve par₂ rb)) (.here j') = true →
            par₁ (.here j') = par₂ (.here j') := by
          intro j' hreach
          exact hagree (.here j') (le_of_lt (checkPos_here_lt_child j' j sub)) hba hreach
        cases h2 : firstTrue (fun i : Fin (halvingCheckList v.Pv).length => par₂ (.here i) || rb.1 i) with
        | none =>
          have hall2 := (firstTrue_eq_none_iff _).mp h2
          have hhere_all : ∀ j', par₁ (.here j') = par₂ (.here j') := fun j' => by
            apply hpar_here_reach j'
            rw [idealBlockExecFromParities, if_pos hba, h2]
            simp [reachesFromStops, stopsOfSignal]
          have h1 : firstTrue (fun i : Fin (halvingCheckList v.Pv).length => par₁ (.here i) || rb.1 i) = none := by
            rw [firstTrue_eq_none_iff]; intro i; rw [hhere_all i]; exact hall2 i
          rw [idealBlockExecFromParities, idealBlockExecFromParities, if_pos hba, if_pos hba, h1, h2]
        | some j₂ =>
          have hj₂ := (firstTrue_eq_some_iff _ j₂).mp h2
          have hhere_le : ∀ j' : Fin (halvingCheckList v.Pv).length, j'.1 ≤ j₂.1 → par₁ (.here j') = par₂ (.here j') := by
            intro j' hj'2
            apply hpar_here_reach j'
            rw [idealBlockExecFromParities, if_pos hba, h2, reachesFromStops_stopsOfSignal]
            simp [signalReaches, hj'2]
          have h1 : firstTrue (fun i : Fin (halvingCheckList v.Pv).length => par₁ (.here i) || rb.1 i) = some j₂ := by
            rw [firstTrue_eq_some_iff]
            refine ⟨fun i => ?_, ?_⟩
            · rw [hhere_le ⟨i.1, lt_trans i.2 j₂.2⟩ (le_of_lt i.2)]; exact hj₂.1 i
            · rw [hhere_le j₂ le_rfl]; exact hj₂.2
          rw [idealBlockExecFromParities, idealBlockExecFromParities, if_pos hba, if_pos hba, h1, h2]
          simp only [stopsOfSignal]
          by_cases hjj : j = j₂
          · subst hjj
            simp only [↓reduceDIte, hhere_le j le_rfl]
            refine stopsOfSignal_idealBlockExecFromParities_congr hd K (childNode hd v j)
              b (!(par₂ (.here j))) (fun c => par₁ (.child j c)) (fun c => par₂ (.child j c))
              (rb.2.2 j) sub ?_
            intro c' hc' htest hreach
            apply hagree (.child j c') (hchild_mono c' hc') htest
            rw [idealBlockExecFromParities, if_pos hba, h2, reachesFromStops_stopsOfSignal]
            rw [reachesFromStops_stopsOfSignal] at hreach
            simpa [signalReaches] using hreach
          · simp [hjj]
      · -- Non-tester case
        rw [idealBlockExecFromParities, idealBlockExecFromParities, if_neg hba, if_neg hba]
        by_cases hres : inReserve = true
        · rw [if_pos hres, if_pos hres]
          cases hrb : rb.2.1 with
          | none => rfl
          | some j' =>
            simp only [stopsOfSignal]
            by_cases hjj : j = j'
            · subst hjj
              simp only [↓reduceDIte]
              refine stopsOfSignal_idealBlockExecFromParities_congr hd K (childNode hd v j)
                b true (fun c => par₁ (.child j c)) (fun c => par₂ (.child j c))
                (rb.2.2 j) sub ?_
              intro c' hc' htest hreach
              apply hagree (.child j c') (hchild_mono c' hc') htest
              rw [idealBlockExecFromParities, if_neg hba, if_pos hres, hrb, reachesFromStops_stopsOfSignal]
              rw [reachesFromStops_stopsOfSignal] at hreach
              simpa [signalReaches] using hreach
            · simp [hjj]
        · rw [if_neg hres, if_neg hres]

/-- Locality of `reachesFromStops stops c`: it depends ONLY on `stops c'` for `c'` strictly
    preceding `c` in `checkOrder`! -/
lemma reachesFromStops_congr {m : ℕ} {d : ℝ} {hd : d ≤ 1 / 4} :
    ∀ {K : ℕ} {v : IdealTreeNode m d} (s₁ s₂ : TreeCheckIdx hd K v → Bool)
      (c : TreeCheckIdx hd K v),
      (∀ c' : TreeCheckIdx hd K v, (checkPos c').1 < (checkPos c).1 → s₁ c' = s₂ c') →
      reachesFromStops s₁ c = reachesFromStops s₂ c
  | 0, _, _, _, c, _ => nomatch c
  | K + 1, v, s₁, s₂, .here j, hagree => by
    simp only [reachesFromStops]
    congr 1; apply propext
    exact forall_congr' fun j' => imp_congr_right fun hj' => by
      rw [hagree (.here j') (checkPos_here_lt_here hj')]
  | K + 1, v, s₁, s₂, .child j sub, hagree => by
    simp only [reachesFromStops]
    have h1 : s₁ (.here j) = s₂ (.here j) := hagree (.here j) (checkPos_here_lt_child j j sub)
    have h2 : decide (∀ j' : Fin _, j'.1 < j.1 → s₁ (.here j') = false) =
        decide (∀ j' : Fin _, j'.1 < j.1 → s₂ (.here j') = false) := by
      congr 1; apply propext
      exact forall_congr' fun j' => imp_congr_right fun _ => by
        rw [hagree (.here j') (checkPos_here_lt_child j' j sub)]
    rw [h1, h2]
    congr 1
    refine reachesFromStops_congr (fun c => s₁ (.child j c)) (fun c => s₂ (.child j c)) sub ?_
    intro c' hc'
    apply hagree (.child j c')
    rw [checkPos_child_eq j c', checkPos_child_eq j sub]; omega

/-! ### Part 2: Slepian–Wolf Typical Set and Linear Hash Decoder -/

/-- Bernoulli negative log-likelihood `-log₂ P_q(e)` restricted to active coordinates `I : Fin N → Bool`.
    Returns `0` for coordinates outside `I` and for `q = 0` when `e i = false`. -/
noncomputable def swNegLogLike {N : ℕ} (q : ℝ) (I e : Fin N → Bool) : ℝ :=
  ∑ i : Fin N,
    if I i = true then
      if e i = true then (if 0 < q then log2 (1 / q) else 0)
      else (if q < 1 then log2 (1 / (1 - q)) else 0)
    else 0

/-- Support-restricted Slepian–Wolf typical set `A_{q, I, thresh}` of vectors `e : Fin N → Bool`
    supported on `I` (`∀ i, I i = false → e i = false`) with `swNegLogLike q I e ≤ thresh`
    (and `e = 0` if `q = 0`). -/
noncomputable def swTypicalSet {N : ℕ} (q thresh : ℝ) (I : Fin N → Bool) :
    Finset (Fin N → Bool) :=
  Finset.univ.filter fun e =>
    (∀ i : Fin N, I i = false → e i = false) ∧
    (q = 0 → ∀ i : Fin N, e i = false) ∧
    swNegLogLike q I e ≤ thresh

/-- Cardinality bound on `swTypicalSet`:
    `|A_{q, I, thresh}| ≤ 2^thresh` for any `q ∈ [0, 1/4]` and `thresh ≥ 0`. -/
lemma card_swTypicalSet_le {N : ℕ} {q thresh : ℝ} (hq0 : 0 ≤ q) (hq4 : q ≤ 1 / 4)
    (hth : 0 ≤ thresh) (I : Fin N → Bool) :
    ((swTypicalSet q thresh I).card : ℝ) ≤ (2 : ℝ) ^ thresh := by
  by_cases hq_zero : q = 0
  · -- Only the zero vector is in swTypicalSet!
    have hsub : swTypicalSet q thresh I ⊆ {fun _ => false} := by
      intro e he
      have h := (Finset.mem_filter.mp he).2.2.1 hq_zero
      rw [Finset.mem_singleton]; funext i; exact h i
    have hcard : (swTypicalSet q thresh I).card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ thresh := Real.one_le_rpow (by norm_num) hth
    have hcr : ((swTypicalSet q thresh I).card : ℝ) ≤ 1 := by exact_mod_cast hcard
    linarith
  · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
    have h1mq_pos : 0 < 1 - q := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    -- Product probability P_q(e) on I satisfies P_q(e) = 2^(-swNegLogLike q I e) ≥ 2^(-thresh)
    let P_I : (Fin N → Bool) → ℝ := fun e =>
      if ∀ i : Fin N, I i = false → e i = false then
        ∏ i : Fin N, if I i = true then (if e i = true then q else 1 - q) else 1
      else 0
    have hsum_le1 : ∑ e : Fin N → Bool, P_I e ≤ 1 := by
      have hprod : ∀ e : Fin N → Bool, P_I e =
          ∏ i : Fin N,
            if I i = true then (if e i = true then q else 1 - q)
            else (if e i = false then (1 : ℝ) else 0) := by
        intro e; dsimp only [P_I]
        by_cases hsupp : ∀ i : Fin N, I i = false → e i = false
        · rw [if_pos hsupp]
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hIi : I i = true
          · rw [if_pos hIi, if_pos hIi]
          · have hIf : I i = false := by cases h : I i <;> simp_all
            rw [if_neg hIi, if_neg hIi, if_pos (hsupp i hIf)]
        · rw [if_neg hsupp]; push_neg at hsupp
          obtain ⟨i₀, hI0, he0⟩ := hsupp
          symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hI0, he0])
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun (i : Fin N) (b : Bool) =>
        if I i = true then (if b = true then q else 1 - q)
        else (if b = false then (1 : ℝ) else 0))]
      have hone : ∀ i : Fin N,
          (∑ b : Bool, if I i = true then (if b = true then q else 1 - q)
            else (if b = false then (1 : ℝ) else 0)) = 1 := by
        intro i; by_cases hIi : I i = true <;> simp [hIi, Fintype.sum_bool]
      simp_rw [hone, Finset.prod_const_one]; exact le_rfl
    have hlb : ∀ e ∈ swTypicalSet q thresh I, (2 : ℝ) ^ (-thresh) ≤ P_I e := by
      intro e he
      have hmem := (Finset.mem_filter.mp he).2
      have hP_eq : P_I e = (2 : ℝ) ^ (-swNegLogLike q I e) := by
        dsimp only [P_I]; rw [if_pos hmem.1]
        unfold swNegLogLike
        rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hIi : I i = true
        · rw [if_pos hIi, if_pos hIi]
          by_cases hei : e i = true
          · rw [if_pos hei, if_pos hei, if_pos hq_pos]
            unfold log2; rw [one_div, Real.log_inv, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            have : Real.log 2 * -(-Real.log q / Real.log 2) = Real.log q := by
              field_simp [ne_of_gt hlog2_pos]
            rw [this, Real.exp_log hq_pos]
          · rw [if_neg hei, if_neg hei, if_pos (by linarith : q < 1)]
            unfold log2; rw [one_div, Real.log_inv, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            have : Real.log 2 * -(-Real.log (1 - q) / Real.log 2) = Real.log (1 - q) := by
              field_simp [ne_of_gt hlog2_pos]
            rw [this, Real.exp_log h1mq_pos]
        · rw [if_neg hIi, if_neg hIi, neg_zero, Real.rpow_zero]
      rw [hP_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hmem.2.2])
    have hsum_typ : ((swTypicalSet q thresh I).card : ℝ) * (2 : ℝ) ^ (-thresh) ≤ 1 := by
      calc ((swTypicalSet q thresh I).card : ℝ) * (2 : ℝ) ^ (-thresh)
          = ∑ _e ∈ swTypicalSet q thresh I, (2 : ℝ) ^ (-thresh) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ e ∈ swTypicalSet q thresh I, P_I e := Finset.sum_le_sum hlb
        _ ≤ ∑ e : Fin N → Bool, P_I e := Finset.sum_le_univ_sum_of_nonneg fun e => by
            dsimp only [P_I]; split_ifs
            · exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
            · exact le_rfl
        _ ≤ 1 := hsum_le1
    have hmul := mul_le_mul_of_nonneg_right hsum_typ (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) thresh))
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero, mul_one, one_mul] at hmul
    exact hmul

/-- Deterministic typical-set linear-hash decoder: returns the unique `e ∈ swTypicalSet q thresh I`
    matching `linHash A e = s`, or `fun _ => false` if none or multiple exist. -/
noncomputable def swDecode {N r : ℕ} (q thresh : ℝ) (I : Fin N → Bool)
    (A : Fin r → Fin N → Bool) (s : Fin r → Bool) : Fin N → Bool :=
  let cands := (swTypicalSet q thresh I).filter (fun e => linHash A e = s)
  if h : cands.card = 1 then
    Classical.choose (Finset.card_eq_one.mp h)
  else
    fun _ => false

/-- If `e₀ ∈ swTypicalSet q thresh I` and no other `e' ∈ swTypicalSet q thresh I` collides with
    `e₀` under `linHash A`, then `swDecode q thresh I A (linHash A e₀) = e₀`! -/
lemma swDecode_eq_of_unique {N r : ℕ} {q thresh : ℝ} {I : Fin N → Bool}
    {A : Fin r → Fin N → Bool} {e₀ : Fin N → Bool}
    (htyp : e₀ ∈ swTypicalSet q thresh I)
    (huniq : ∀ e' ∈ swTypicalSet q thresh I, linHash A e' = linHash A e₀ → e' = e₀) :
    swDecode q thresh I A (linHash A e₀) = e₀ := by
  unfold swDecode
  set cands := (swTypicalSet q thresh I).filter (fun e => linHash A e = linHash A e₀)
  have hsing : cands = {e₀} := by
    ext e
    simp only [cands, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hhash⟩; exact huniq e he hhash
    · rintro rfl; exact ⟨htyp, rfl⟩
  have hcard1 : cands.card = 1 := by rw [hsing, Finset.card_singleton]
  rw [dif_pos hcard1]
  have hspec := Classical.choose_spec (Finset.card_eq_one.mp hcard1)
  have heq : ({Classical.choose (Finset.card_eq_one.mp hcard1)} : Finset (Fin N → Bool)) = {e₀} :=
    hspec.symm.trans hsing
  exact Finset.singleton_injective heq

/-! ### Part 3: The Genuine `n`-Use `0`-Position-Label Interactive Protocol `arProtocol` -/

/-- Message alphabet for the alternating-reserve interactive OT protocol. -/
inductive ARMsg (N m M D_max ℓ : ℕ) (r : Fin M → ℕ) where
  | empty : ARMsg N m M D_max ℓ r
  | matrices (Ms : ∀ t : Fin M, Fin (r t) → Fin N → Bool) : ARMsg N m M D_max ℓ r
  | checkHash (t : Fin M) (h : Fin (r t) → Bool) : ARMsg N m M D_max ℓ r
  | bobStops (stops : Fin N → Bool) : ARMsg N m M D_max ℓ r
  | final (abort : Bool) (dropBits : Fin D_max → Fin m → Bool)
          (K0 K1 : Fin ℓ → Fin (N * m) → Bool) (C0 C1 : Fin ℓ → Bool) : ARMsg N m M D_max ℓ r

instance instNonemptyARMsg {N m M D_max ℓ : ℕ} {r : Fin M → ℕ} :
    Nonempty (ARMsg N m M D_max ℓ r) :=
  ⟨.empty⟩

/-- Equivalence of `ARMsg` with a finite sum type, yielding `Fintype (ARMsg ...)`. -/
def arMsgEquiv (N m M D_max ℓ : ℕ) (r : Fin M → ℕ) :
    ARMsg N m M D_max ℓ r ≃
      Unit ⊕
      (∀ t : Fin M, Fin (r t) → Fin N → Bool) ⊕
      (Σ t : Fin M, Fin (r t) → Bool) ⊕
      (Fin N → Bool) ⊕
      (Bool × (Fin D_max → Fin m → Bool) ×
        (Fin ℓ → Fin (N * m) → Bool) × (Fin ℓ → Fin (N * m) → Bool) ×
        (Fin ℓ → Bool) × (Fin ℓ → Bool)) where
  toFun
    | .empty => Sum.inl ()
    | .matrices Ms => Sum.inr (Sum.inl Ms)
    | .checkHash t h => Sum.inr (Sum.inr (Sum.inl ⟨t, h⟩))
    | .bobStops s => Sum.inr (Sum.inr (Sum.inr (Sum.inl s)))
    | .final ab db k0 k1 c0 c1 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (ab, db, k0, k1, c0, c1))))
  invFun
    | Sum.inl () => .empty
    | Sum.inr (Sum.inl Ms) => .matrices Ms
    | Sum.inr (Sum.inr (Sum.inl ⟨t, h⟩)) => .checkHash t h
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl s))) => .bobStops s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (ab, db, k0, k1, c0, c1)))) => .final ab db k0 k1 c0 c1
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | Ms | ⟨t, h⟩ | s | ⟨ab, db, k0, k1, c0, c1⟩ <;> rfl

noncomputable instance instFintypeARMsg {N m M D_max ℓ : ℕ} {r : Fin M → ℕ} :
    Fintype (ARMsg N m M D_max ℓ r) :=
  Fintype.ofEquiv _ (arMsgEquiv N m M D_max ℓ r).symm

/-- Encode the raw bits of dropped blocks `L_drop` verbatim into a fixed `D_max × m` buffer. -/
def encodeDrop {N m D_max : ℕ} (L_drop : Fin N → Bool) (X_blocks : Fin N → Fin m → Bool) :
    Fin D_max → Fin m → Bool :=
  let dropList := (List.finRange N).filter (fun i => L_drop i)
  fun k => if h : k.1 < dropList.length then X_blocks (dropList.get ⟨k.1, h⟩) else fun _ => false

/-- Whenever `|dropList| ≤ D_max` and `L_drop i = true`, `encodeDrop` recovers `X_blocks i`. -/
lemma encodeDrop_recovers {N m D_max : ℕ} {L_drop : Fin N → Bool}
    {X₁ X₂ : Fin N → Fin m → Bool}
    (hlen : ((List.finRange N).filter (fun i => L_drop i)).length ≤ D_max)
    (heq : encodeDrop (D_max := D_max) L_drop X₁ = encodeDrop (D_max := D_max) L_drop X₂)
    {i : Fin N} (hi : L_drop i = true) :
    X₁ i = X₂ i := by
  set dropList := (List.finRange N).filter (fun j => L_drop j)
  have hmem : i ∈ dropList := List.mem_filter.mpr ⟨List.mem_finRange i, hi⟩
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hkD : k < D_max := lt_of_lt_of_le hk hlen
  have h := congrFun heq ⟨k, hkD⟩
  unfold encodeDrop at h
  dsimp only at h
  rw [dif_pos hk, dif_pos hk] at h
  rw [List.get_eq_getElem] at h
  change X₁ dropList[k] = X₂ dropList[k] at h
  rwa [hget] at h

/-- Pack `N` blocks of length `m` masked by `mask : Fin N → Bool` into `Fin (N * m) → Bool`. -/
def packMaskedBlocks {N m : ℕ} (hm : 0 < m) (mask : Fin N → Bool)
    (blocks : Fin N → Fin m → Bool) : Fin (N * m) → Bool :=
  fun pos =>
    let blk : Fin N := ⟨pos.1 / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos.2 (mul_comm N m))⟩
    let off : Fin m := ⟨pos.1 % m, Nat.mod_lt pos.1 hm⟩
    if mask blk = true then blocks blk off else false

/-- Recover `blocks i` from `packMaskedBlocks hm mask blocks` when `mask i = true`. -/
lemma packMaskedBlocks_recovers {N m : ℕ} (hm : 0 < m) {mask : Fin N → Bool}
    {B₁ B₂ : Fin N → Fin m → Bool}
    (heq : packMaskedBlocks hm mask B₁ = packMaskedBlocks hm mask B₂)
    {i : Fin N} (hi : mask i = true) :
    B₁ i = B₂ i := by
  funext u
  have hpos_lt : i.1 * m + u.1 < N * m := by
    have hi1 : i.1 + 1 ≤ N := i.2
    have h1 : (i.1 + 1) * m ≤ N * m := Nat.mul_le_mul_right m hi1
    have h2 : i.1 * m + u.1 < (i.1 + 1) * m := by rw [add_mul, one_mul]; omega
    exact lt_of_lt_of_le h2 h1
  have h := congrFun heq ⟨i.1 * m + u.1, hpos_lt⟩
  unfold packMaskedBlocks at h
  have hdiv : (i.1 * m + u.1) / m = i.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt u.2, zero_add]
  have hmod : (i.1 * m + u.1) % m = u.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
  have hblk : (⟨(i.1 * m + u.1) / m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hpos_lt (mul_comm N m))⟩ : Fin N) = i :=
    Fin.ext hdiv
  have hoff : (⟨(i.1 * m + u.1) % m, Nat.mod_lt _ hm⟩ : Fin m) = u := Fin.ext hmod
  dsimp only at h
  rw [hblk, hoff, if_pos hi, if_pos hi] at h
  exact h

/-- Bundle of parameters for the alternating-reserve protocol. -/
structure ARParams where
  p : ℝ
  hp0 : 0 < p
  hp_half : p < 1 / 2
  m : ℕ
  hm : 1 ≤ m
  hd : 1 - (1 - p) ^ m ≤ 1 / 4
  K : ℕ
  hK : 1 ≤ K
  η : ℝ
  hη0 : 0 < η
  hη4 : η < 1 / 4
  n : ℕ
  hmn : m ≤ n
  ℓ : ℕ

namespace ARParams

lemma hp0' (P : ARParams) : 0 ≤ P.p := le_of_lt P.hp0
lemma hp1' (P : ARParams) : P.p ≤ 1 := by linarith [P.hp_half]
lemma hm_pos (P : ARParams) : 0 < P.m := P.hm

/-- Number of full blocks `N = n / m ≥ 1`. -/
def N (P : ARParams) : ℕ := P.n / P.m

lemma N_pos (P : ARParams) : 0 < P.N := Nat.div_pos P.hmn P.hm_pos

lemma Nm_le_n (P : ARParams) : P.N * P.m ≤ P.n := Nat.div_mul_le_self P.n P.m

/-- Root node of the alternating-reserve tree for `P`. -/
noncomputable def root (P : ARParams) : IdealTreeNode P.m (1 - (1 - P.p) ^ P.m) :=
  rootNode P.m P.hp0' P.hp1' P.hd

/-- Topological check list `checks` and its length `M`. -/
noncomputable def checks (P : ARParams) : List (TreeCheckIdx P.hd P.K P.root) :=
  checkOrder P.hd P.K P.root

noncomputable def M (P : ARParams) : ℕ := P.checks.length

/-- Hash output length `r_t = ⌈N (w_t h(q_t) + η)⌉` at check `t`. -/
noncomputable def rOf (P : ARParams) (t : Fin P.M) : ℕ :=
  Nat.ceil ((P.N : ℝ) * (checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t)) + P.η))

/-- Typicality threshold `N (w_t h(q_t) + η/2)` at check `t`. -/
noncomputable def threshOf (P : ARParams) (t : Fin P.M) : ℝ :=
  (P.N : ℝ) * (checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t)) + P.η / 2)

/-- Maximum allowed dropped blocks `D_max = ⌈N ((2 d)^K + η)⌉`. -/
noncomputable def Dmax (P : ARParams) : ℕ :=
  Nat.ceil ((P.N : ℝ) * ((2 * (1 - (1 - P.p) ^ P.m)) ^ P.K + P.η))

/-- Total fixed reply bit-length `b = 1 + D_max * m + ∑_t r_t`. -/
noncomputable def replyBits (P : ARParams) : ℕ :=
  1 + P.Dmax * P.m + ∑ t : Fin P.M, P.rOf t

/-- **Reply budget bound (eq. (11) in Theorem 1)**:
    `b / N ≤ (h(d) + 2 d)/(1 - 2 d) + m (2 d)^K + (M + m) η + (M + m + 1) / N`. -/
theorem replyBits_div_N_le (P : ARParams) :
    let d := 1 - (1 - P.p) ^ P.m
    (P.replyBits : ℝ) / (P.N : ℝ) ≤
      (binaryEntropy d + 2 * d) / (1 - 2 * d) +
      (P.m : ℝ) * (2 * d) ^ P.K +
      ((P.M : ℝ) + (P.m : ℝ)) * P.η +
      ((P.M : ℝ) + (P.m : ℝ) + 1) / (P.N : ℝ) := by
  dsimp only
  set d := 1 - (1 - P.p) ^ P.m
  have hd0 : 0 ≤ d := by
    have : (1 - P.p) ^ P.m ≤ 1 := pow_le_one₀ (by linarith [P.hp_half]) (by linarith [P.hp0])
    linarith
  have hN_pos : (0 : ℝ) < (P.N : ℝ) := Nat.cast_pos.mpr P.N_pos
  have hr_le : ∀ t : Fin P.M, (P.rOf t : ℝ) ≤
      (P.N : ℝ) * (checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t)) + P.η) + 1 := by
    intro t; unfold rOf
    have hnn : 0 ≤ (P.N : ℝ) * (checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t)) + P.η) := by
      have hW := checkW_nonneg (P.checks.get t)
      have hq := checkQ_bounds (P.checks.get t)
      have hh := binaryEntropy_nonneg _ hq.1 (by linarith [hq.2])
      exact mul_nonneg (le_of_lt hN_pos) (add_nonneg (mul_nonneg hW hh) (le_of_lt P.hη0))
    exact le_of_lt (Nat.ceil_lt_add_one hnn)
  have hD_le : (P.Dmax : ℝ) ≤ (P.N : ℝ) * ((2 * d) ^ P.K + P.η) + 1 := by
    unfold Dmax
    exact le_of_lt (Nat.ceil_lt_add_one (mul_nonneg (le_of_lt hN_pos)
      (add_nonneg (pow_nonneg (by linarith) P.K) (le_of_lt P.hη0))))
  -- Sum of checkW * binaryEntropy over checks = treeEntropyCost ≤ (h(d) + 2 d) / (1 - 2 d)
  have hsum_ent : ∑ t : Fin P.M, checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t)) ≤
      (binaryEntropy d + 2 * d) / (1 - 2 * d) := by
    have hbij : (∑ t : Fin P.M, checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t))) =
        ∑ c : TreeCheckIdx P.hd P.K P.root, checkW c * binaryEntropy (checkQ c) := by
      refine Finset.sum_bij (fun t _ => P.checks.get t) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro t₁ _ t₂ _ heq
        have h1 := checkPos_get (hd := P.hd) (K := P.K) (v := P.root) t₁
        have h2 := checkPos_get (hd := P.hd) (K := P.K) (v := P.root) t₂
        change checkPos (P.checks.get t₁) = t₁ at h1
        change checkPos (P.checks.get t₂) = t₂ at h2
        rw [← h1, ← h2, heq]
      · intro c _
        exact ⟨checkPos c, Finset.mem_univ _, checkOrder_get_checkPos c⟩
    rw [hbij, sum_checkW_entropy_eq]
    exact treeEntropyCost_le hd0 P.hd P.K P.root
  have hsum_r : (∑ t : Fin P.M, (P.rOf t : ℝ)) ≤
      (P.N : ℝ) * ((binaryEntropy d + 2 * d) / (1 - 2 * d)) + (P.N : ℝ) * (P.M : ℝ) * P.η + (P.M : ℝ) := by
    calc ∑ t : Fin P.M, (P.rOf t : ℝ)
        ≤ ∑ t : Fin P.M, ((P.N : ℝ) * (checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t)) + P.η) + 1) :=
          Finset.sum_le_sum fun t _ => hr_le t
      _ = (P.N : ℝ) * (∑ t : Fin P.M, checkW (P.checks.get t) * binaryEntropy (checkQ (P.checks.get t))) +
          (P.N : ℝ) * (P.M : ℝ) * P.η + (P.M : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := by
          have := mul_le_mul_of_nonneg_left hsum_ent (le_of_lt hN_pos)
          linarith
  have hDm : (P.Dmax : ℝ) * (P.m : ℝ) ≤
      (P.N : ℝ) * ((P.m : ℝ) * (2 * d) ^ P.K) + (P.N : ℝ) * (P.m : ℝ) * P.η + (P.m : ℝ) := by
    have := mul_le_mul_of_nonneg_right hD_le (Nat.cast_nonneg P.m)
    linarith
  rw [div_le_iff₀ hN_pos]
  unfold replyBits
  push_cast
  have hring : ((binaryEntropy d + 2 * d) / (1 - 2 * d) + (P.m : ℝ) * (2 * d) ^ P.K +
      ((P.M : ℝ) + (P.m : ℝ)) * P.η + ((P.M : ℝ) + (P.m : ℝ) + 1) / (P.N : ℝ)) * (P.N : ℝ) =
      (P.N : ℝ) * ((binaryEntropy d + 2 * d) / (1 - 2 * d)) +
      (P.N : ℝ) * ((P.m : ℝ) * (2 * d) ^ P.K) +
      (P.N : ℝ) * (P.M : ℝ) * P.η + (P.N : ℝ) * (P.m : ℝ) * P.η + (P.M : ℝ) + (P.m : ℝ) + 1 := by
    field_simp [ne_of_gt hN_pos]; ring
  linarith

/-- Extract the stop bit for block `i` at check `c` from a transcript prefix `pi : Fin k → ARMsg ...`. -/
noncomputable def stopsFromPrefix (P : ARParams) {k : ℕ}
    (pi : Fin k → ARMsg P.N P.m P.M P.Dmax P.ℓ P.rOf)
    (i : Fin P.N) (c : TreeCheckIdx P.hd P.K P.root) : Bool :=
  let t := checkPos c
  let idx := P.N * P.m + 1 + 2 * t.1 + 1
  if h : idx < k then
    match pi ⟨idx, h⟩ with
    | .bobStops s => s i
    | _ => false
  else false

/-- Extract the public matrices from a transcript prefix `pi : Fin k → ARMsg ...`. -/
noncomputable def matricesFromPrefix (P : ARParams) {k : ℕ}
    (pi : Fin k → ARMsg P.N P.m P.M P.Dmax P.ℓ P.rOf) :
    ∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool :=
  if h : P.N * P.m < k then
    match pi ⟨P.N * P.m, h⟩ with
    | .matrices Ms => Ms
    | _ => fun _ _ _ => false
  else fun _ _ _ => false

/-- Extract Alice's check hash at step `t` from a transcript prefix `pi : Fin k → ARMsg ...`. -/
noncomputable def hashFromPrefix (P : ARParams) {k : ℕ}
    (pi : Fin k → ARMsg P.N P.m P.M P.Dmax P.ℓ P.rOf) (t : Fin P.M) : Fin (P.rOf t) → Bool :=
  let idx := P.N * P.m + 1 + 2 * t.1
  if h : idx < k then
    match pi ⟨idx, h⟩ with
    | .checkHash t' hvec => if ht : t' = t then ht ▸ hvec else fun _ => false
    | _ => fun _ => false
  else fun _ => false

/-- Extract Bob's received `N` blocks of length `m` from `yPrev : Fin P.n → Option Bool`. -/
def yBlocksFromPrev (P : ARParams) (yPrev : Fin P.n → Option Bool) : Fin P.N → Fin P.m → Bool :=
  fun i u =>
    have hlt : i.1 * P.m + u.1 < P.n := by
      have hi1 : i.1 + 1 ≤ P.N := i.2
      have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
      have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le (lt_of_lt_of_le h2 h1) P.Nm_le_n
    (yPrev ⟨i.1 * P.m + u.1, hlt⟩).getD false

/-- Bob's decoded parity table up to check index `t_max` from `(b, yBlocks, piPrev)`. -/
noncomputable def bobDecodedParities (P : ARParams) {k : ℕ} (b : Bool)
    (yBlocks : Fin P.N → Fin P.m → Bool)
    (pi : Fin k → ARMsg P.N P.m P.M P.Dmax P.ℓ P.rOf)
    (i : Fin P.N) (c : TreeCheckIdx P.hd P.K P.root) : Bool :=
  let t := checkPos c
  if b = checkTester c then
    let I_t : Fin P.N → Bool := fun j => reachesFromStops (P.stopsFromPrefix pi j) c
    let Ms := P.matricesFromPrefix pi
    let h_t := P.hashFromPrefix pi t
    let y_t : Fin P.N → Bool := fun j => if I_t j = true then dotF2 (checkVec c) (yBlocks j) else false
    let synd : Fin (P.rOf t) → Bool := fun row => xor (h_t row) (linHash (Ms t) y_t row)
    swDecode (checkQ c) (P.threshOf t) I_t (Ms t) synd i
  else false

/-- The concrete `n`-use interactive passive OT protocol `arProtocol` for Theorem 1! -/
noncomputable def toProtocol (P : ARParams) : PassiveOTProtocol P.n P.ℓ where
  RA := (Fin P.N → Fin P.m → Bool) ×
        (∀ t : Fin P.M, Fin (P.rOf t) → Fin P.N → Bool) ×
        (Fin P.ℓ → Fin (P.N * P.m) → Bool) ×
        (Fin P.ℓ → Fin (P.N * P.m) → Bool)
  RB := Fin P.N → RBTree P.hd P.K P.root
  MsgT := ARMsg P.N P.m P.M P.Dmax P.ℓ P.rOf
  Pa := ProbDist.uniform
  Pb := iidDist (rbTreeDist P.hd P.K P.root) P.N
  numSteps := P.N * P.m + 1 + 2 * P.M + 1
  stepKind := fun step =>
    if h : step.1 < P.N * P.m then
      .channelUse ⟨step.1, lt_of_lt_of_le h P.Nm_le_n⟩
    else if step.1 = P.N * P.m then
      .aliceMsg
    else if step.1 < P.N * P.m + 1 + 2 * P.M then
      if (step.1 - (P.N * P.m + 1)) % 2 = 0 then .aliceMsg else .bobMsg
    else
      .aliceMsg
  channelUse_inj := fun t₁ t₂ idx h₁ h₂ => by
    split_ifs at h₁ with h1a <;> try (cases h₁; fail)
    split_ifs at h₂ with h2a <;> try (cases h₂; fail)
    have e1 : t₁.1 = idx.1 := congrArg Fin.val (ProtocolStep.channelUse.inj h₁)
    have e2 : t₂.1 = idx.1 := congrArg Fin.val (ProtocolStep.channelUse.inj h₂)
    exact Fin.ext (e1.trans e2.symm)
  defaultMsg := .empty
  aliceChan := fun step _ _ ra _ =>
    if h : step.1 < P.N * P.m then
      let blk : Fin P.N := ⟨step.1 / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq h (mul_comm P.N P.m))⟩
      let off : Fin P.m := ⟨step.1 % P.m, Nat.mod_lt step.1 P.hm_pos⟩
      ra.1 blk off
    else false
  aliceSend := fun step s0 s1 ra piPrev =>
    if step.1 = P.N * P.m then
      .matrices ra.2.1
    else if hlt : step.1 < P.N * P.m + 1 + 2 * P.M then
      let t_val := (step.1 - (P.N * P.m + 1)) / 2
      if ht : t_val < P.M then
        let t : Fin P.M := ⟨t_val, ht⟩
        let c := P.checks.get t
        let I_t : Fin P.N → Bool := fun j => reachesFromStops (P.stopsFromPrefix piPrev j) c
        let x_t : Fin P.N → Bool := fun j => if I_t j = true then dotF2 (checkVec c) (ra.1 j) else false
        .checkHash t (linHash (ra.2.1 t) x_t)
      else .empty
    else
      -- Final message: dropBits + privacy amplification
      let lab : Fin P.N → Option Bool := fun i => treeSignalLabel (signalFromStops (P.stopsFromPrefix piPrev i))
      let L0 : Fin P.N → Bool := fun i => decide (lab i = some false)
      let L1 : Fin P.N → Bool := fun i => decide (lab i = some true)
      let Ldrop : Fin P.N → Bool := fun i => decide (lab i = none)
      let dropLen := ((List.finRange P.N).filter (fun i => Ldrop i)).length
      let abort := decide (P.Dmax < dropLen)
      let dropBits := if abort then (fun _ _ => false) else encodeDrop (D_max := P.Dmax) Ldrop ra.1
      let Z0 := packMaskedBlocks P.hm_pos L0 ra.1
      let Z1 := packMaskedBlocks P.hm_pos L1 ra.1
      let C0 : Fin P.ℓ → Bool := fun r => xor (s0 r) (linHash ra.2.2.1 Z0 r)
      let C1 : Fin P.ℓ → Bool := fun r => xor (s1 r) (linHash ra.2.2.2 Z1 r)
      .final abort dropBits ra.2.2.1 ra.2.2.2 C0 C1
  bobSend := fun step b rb yPrev piPrev =>
    let t_val := (step.1 - (P.N * P.m + 1)) / 2
    if ht : t_val < P.M then
      let t : Fin P.M := ⟨t_val, ht⟩
      let c := P.checks.get t
      let yBlocks := P.yBlocksFromPrev yPrev
      let stops_t : Fin P.N → Bool := fun i =>
        stopsOfSignal (idealBlockExecFromParities P.hd P.K P.root b true
          (P.bobDecodedParities b yBlocks piPrev i) (rb i)) c
      .bobStops stops_t
    else .empty
  bobEst := fun b _ yFull piFull =>
    let lab : Fin P.N → Option Bool := fun i => treeSignalLabel (signalFromStops (P.stopsFromPrefix piFull i))
    let Lb : Fin P.N → Bool := fun i => decide (lab i = some b)
    let yBlocks : Fin P.N → Fin P.m → Bool := fun i u =>
      have hlt : i.1 * P.m + u.1 < P.n := by
        have hi1 : i.1 + 1 ≤ P.N := i.2
        have h1 : (i.1 + 1) * P.m ≤ P.N * P.m := Nat.mul_le_mul_right P.m hi1
        have h2 : i.1 * P.m + u.1 < (i.1 + 1) * P.m := by rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le (lt_of_lt_of_le h2 h1) P.Nm_le_n
      yFull ⟨i.1 * P.m + u.1, hlt⟩
    let Zb_hat := packMaskedBlocks P.hm_pos Lb yBlocks
    match piFull ⟨P.N * P.m + 1 + 2 * P.M, by omega⟩ with
    | .final _ _ K0 K1 C0 C1 =>
      fun r => xor (if b then C1 r else C0 r) (linHash (if b then K1 else K0) Zb_hat r)
    | _ => fun _ => false

/-- Public disjoint coordinate sets `A₀(π), A₁(π) ⊆ Fin n` for `0`-position-label membership. -/
noncomputable def posLabelSet (P : ARParams) (c : Bool)
    (pi : Fin P.toProtocol.numSteps → P.toProtocol.MsgT) : Finset (Fin P.n) :=
  Finset.univ.filter fun j =>
    ∃ h : j.1 < P.N * P.m,
      treeSignalLabel (signalFromStops (P.stopsFromPrefix pi
        ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩)) = some c

/-- **Channel input evaluation**: `toProtocol.Xof` at `j < N * m` is `ra.1 (j/m) (j%m)`. -/
lemma toProtocol_execPrefix_channelUses (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) :
    ∀ (k : ℕ) (hk : k ≤ P.N * P.m),
      (∀ j : Fin P.n,
        (P.toProtocol.execPrefix s0 s1 b ra rb e k (le_trans hk (by dsimp only [toProtocol]; omega))).1 j =
          if hj : j.1 < k then
            ra.1 ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le hj hk)⟩
                 ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
          else false) ∧
      (∀ j : Fin P.n,
        (P.toProtocol.execPrefix s0 s1 b ra rb e k (le_trans hk (by dsimp only [toProtocol]; omega))).2.1 j =
          if hj : j.1 < k then
            some (xor (ra.1 ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact lt_of_lt_of_le hj hk)⟩
                            ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩) (e j))
          else none)
  | 0, _ => by
    constructor <;> intro j <;> simp [PassiveOTProtocol.execPrefix]
  | k + 1, hk => by
    have hk' : k ≤ P.N * P.m := Nat.le_of_succ_le hk
    have ih := toProtocol_execPrefix_channelUses P s0 s1 b ra rb e k hk'
    have hlt : k < P.N * P.m := hk
    have hstep : P.toProtocol.stepKind ⟨k, by dsimp only [toProtocol]; omega⟩ =
        .channelUse ⟨k, lt_of_lt_of_le hlt P.Nm_le_n⟩ := by
      dsimp only [toProtocol]; rw [dif_pos hlt]
    constructor <;> intro j
    · rw [PassiveOTProtocol.execPrefix]; dsimp only
      rw [hstep]; dsimp only
      by_cases hj : j = ⟨k, lt_of_lt_of_le hlt P.Nm_le_n⟩
      · subst hj; simp only [↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
        dsimp only [toProtocol]; rw [dif_pos hlt]
      · rw [if_neg hj, ih.1 j]
        have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
        by_cases hjk : j.1 < k
        · rw [dif_pos hjk, dif_pos (Nat.lt_succ_of_lt hjk)]
        · rw [dif_neg hjk, dif_neg (by omega)]
    · rw [PassiveOTProtocol.execPrefix]; dsimp only
      rw [hstep]; dsimp only
      by_cases hj : j = ⟨k, lt_of_lt_of_le hlt P.Nm_le_n⟩
      · subst hj; simp only [↓reduceIte, Nat.lt_succ_self, ↓reduceDIte]
        dsimp only [toProtocol]; rw [dif_pos hlt]
      · rw [if_neg hj, ih.2 j]
        have hne : j.1 ≠ k := fun h => hj (Fin.ext h)
        by_cases hjk : j.1 < k
        · rw [dif_pos hjk, dif_pos (Nat.lt_succ_of_lt hjk)]
        · rw [dif_neg hjk, dif_neg (by omega)]

/-- After step `N * m`, `execPrefix`'s `X` and `yPrev` never change! -/
lemma toProtocol_execPrefix_after_channel (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) :
    ∀ (k : ℕ) (hk1 : P.N * P.m ≤ k) (hk2 : k ≤ P.toProtocol.numSteps),
      (P.toProtocol.execPrefix s0 s1 b ra rb e k hk2).1 =
        (P.toProtocol.execPrefix s0 s1 b ra rb e (P.N * P.m) (by dsimp only [toProtocol]; omega)).1 ∧
      (P.toProtocol.execPrefix s0 s1 b ra rb e k hk2).2.1 =
        (P.toProtocol.execPrefix s0 s1 b ra rb e (P.N * P.m) (by dsimp only [toProtocol]; omega)).2.1 := by
  intro k hk1 hk2
  induction k, hk1 using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ k hk1 ih =>
    have hnot : ¬ (k < P.N * P.m) := by omega
    have hih := ih (Nat.le_of_succ_le hk2)
    rw [PassiveOTProtocol.execPrefix]; dsimp only
    cases hsk : P.toProtocol.stepKind ⟨k, hk2⟩ with
    | aliceMsg => exact hih
    | bobMsg => exact hih
    | channelUse idx =>
      exfalso
      dsimp only [toProtocol] at hsk
      rw [dif_neg hnot] at hsk
      split_ifs at hsk <;> cases hsk

/-- Exact formula for `toProtocol.Xof`: `ra.1 (j/m) (j%m)` for `j < N * m`, else `false`. -/
lemma toProtocol_Xof (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) (j : Fin P.n) :
    P.toProtocol.Xof s0 s1 b ra rb e j =
      if hj : j.1 < P.N * P.m then
        ra.1 ⟨j.1 / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hj (mul_comm P.N P.m))⟩
             ⟨j.1 % P.m, Nat.mod_lt j.1 P.hm_pos⟩
      else false := by
  unfold PassiveOTProtocol.Xof
  have h1 := (toProtocol_execPrefix_after_channel P s0 s1 b ra rb e P.toProtocol.numSteps
    (by dsimp only [toProtocol]; omega) le_rfl).1
  have h2 := (toProtocol_execPrefix_channelUses P s0 s1 b ra rb e (P.N * P.m) le_rfl).1 j
  rw [h1, h2]

/-- Final message of `toProtocol.Piof` is `.final ...` with `C0 = s0 ⊕ linHash K0 Z0`, `C1 = s1 ⊕ linHash K1 Z1`. -/
lemma toProtocol_Piof_final (P : ARParams)
    (s0 s1 : Fin P.ℓ → Bool) (b : Bool) (ra : P.toProtocol.RA) (rb : P.toProtocol.RB)
    (e : Fin P.n → Bool) :
    let pi := P.toProtocol.Piof s0 s1 b ra rb e
    let lab : Fin P.N → Option Bool := fun i => treeSignalLabel (signalFromStops (P.stopsFromPrefix pi i))
    let L0 : Fin P.N → Bool := fun i => decide (lab i = some false)
    let L1 : Fin P.N → Bool := fun i => decide (lab i = some true)
    let Ldrop : Fin P.N → Bool := fun i => decide (lab i = none)
    let dropLen := ((List.finRange P.N).filter (fun i => Ldrop i)).length
    let abort := decide (P.Dmax < dropLen)
    let dropBits := if abort then (fun _ _ => false) else encodeDrop (D_max := P.Dmax) Ldrop ra.1
    let Z0 := packMaskedBlocks P.hm_pos L0 ra.1
    let Z1 := packMaskedBlocks P.hm_pos L1 ra.1
    pi ⟨P.N * P.m + 1 + 2 * P.M, by dsimp only [toProtocol]; omega⟩ =
      .final abort dropBits ra.2.2.1 ra.2.2.2
        (fun r => xor (s0 r) (linHash ra.2.2.1 Z0 r))
        (fun r => xor (s1 r) (linHash ra.2.2.2 Z1 r)) := by
  dsimp only
  unfold PassiveOTProtocol.Piof
  set last := P.N * P.m + 1 + 2 * P.M
  have hstep : P.toProtocol.stepKind ⟨last, by dsimp only [toProtocol]; omega⟩ = .aliceMsg := by
    dsimp only [toProtocol, last]
    rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hpi_last : (P.toProtocol.execPrefix s0 s1 b ra rb e (last + 1) le_rfl).2.2 ⟨last, Nat.lt_succ_self last⟩ =
      P.toProtocol.aliceSend ⟨last, by dsimp only [toProtocol]; omega⟩ s0 s1 ra
        (P.toProtocol.execPrefix s0 s1 b ra rb e last (Nat.le_succ last)).2.2 := by
    simp only [PassiveOTProtocol.execPrefix, hstep, lt_irrefl, ↓reduceDIte]
  have hstops_eq : ∀ i, P.stopsFromPrefix (P.toProtocol.execPrefix s0 s1 b ra rb e (last + 1) le_rfl).2.2 i =
      P.stopsFromPrefix (P.toProtocol.execPrefix s0 s1 b ra rb e last (Nat.le_succ last)).2.2 i := by
    intro i; funext c
    unfold stopsFromPrefix
    have hlt_last : P.N * P.m + 1 + 2 * (checkPos c).1 + 1 < last := by
      have := (checkPos c).2; dsimp only [last, M, checks]; omega
    rw [dif_pos (Nat.lt_succ_of_lt hlt_last), dif_pos hlt_last]
    simp only [PassiveOTProtocol.execPrefix, hstep, dif_pos hlt_last]
  have hgoal_lhs : (P.toProtocol.execPrefix s0 s1 b ra rb e P.toProtocol.numSteps le_rfl).2.2
        ⟨P.N * P.m + 1 + 2 * P.M, by dsimp only [toProtocol]; omega⟩ =
      (P.toProtocol.execPrefix s0 s1 b ra rb e (last + 1) le_rfl).2.2 ⟨last, Nat.lt_succ_self last⟩ := rfl
  rw [hgoal_lhs, hpi_last]
  have halice : P.toProtocol.aliceSend ⟨last, by dsimp only [toProtocol]; omega⟩ s0 s1 ra
      (P.toProtocol.execPrefix s0 s1 b ra rb e last (Nat.le_succ last)).2.2 =
      let piPrev := (P.toProtocol.execPrefix s0 s1 b ra rb e last (Nat.le_succ last)).2.2
      let lab : Fin P.N → Option Bool := fun i => treeSignalLabel (signalFromStops (P.stopsFromPrefix piPrev i))
      let L0 : Fin P.N → Bool := fun i => decide (lab i = some false)
      let L1 : Fin P.N → Bool := fun i => decide (lab i = some true)
      let Ldrop : Fin P.N → Bool := fun i => decide (lab i = none)
      let dropLen := ((List.finRange P.N).filter (fun i => Ldrop i)).length
      let abort := decide (P.Dmax < dropLen)
      let dropBits := if abort then (fun _ _ => false) else encodeDrop (D_max := P.Dmax) Ldrop ra.1
      let Z0 := packMaskedBlocks P.hm_pos L0 ra.1
      let Z1 := packMaskedBlocks P.hm_pos L1 ra.1
      .final abort dropBits ra.2.2.1 ra.2.2.2
        (fun r => xor (s0 r) (linHash ra.2.2.1 Z0 r))
        (fun r => xor (s1 r) (linHash ra.2.2.2 Z1 r)) := by
    dsimp only [toProtocol]
    rw [if_neg (by dsimp only [last]; omega), dif_neg (by dsimp only [last]; omega)]
  rw [halice]
  have hstops_full : ∀ i, P.stopsFromPrefix (P.toProtocol.execPrefix s0 s1 b ra rb e P.toProtocol.numSteps le_rfl).2.2 i =
      P.stopsFromPrefix (P.toProtocol.execPrefix s0 s1 b ra rb e last (Nat.le_succ last)).2.2 i := hstops_eq
  simp_rw [hstops_full]
  rfl

/-- **Proposition 1 applied to `arProtocol`**:
    `P.toProtocol` is ALWAYS a `0`-position-label protocol! -/
theorem toProtocol_isPositionLabel (P : ARParams) :
    P.toProtocol.IsPositionLabel P.p P.hp0' P.hp1' 0 := by
  refine PassiveOTProtocol.zero_position_label_of_disjoint_key_recovery P.toProtocol P.hp0' P.hp1'
    (P.posLabelSet false) (P.posLabelSet true) ?_ ?_
  · intro π
    rw [Finset.disjoint_left]
    intro j hj0 hj1
    obtain ⟨h0, heq0⟩ := (Finset.mem_filter.mp hj0).2
    obtain ⟨h1, heq1⟩ := (Finset.mem_filter.mp hj1).2
    rw [heq0] at heq1; cases heq1
  · intro b
    -- Reconstruct S_{1-b} from (maskVec (posLabelSet (!b) π) X, V_B)!
    refine ⟨fun xMask vb =>
      let pi := vb.2.2.2
      let Z_unchosen : Fin (P.N * P.m) → Bool := fun pos =>
        (xMask ⟨pos.1, lt_of_lt_of_le pos.2 P.Nm_le_n⟩).getD false
      match pi ⟨P.N * P.m + 1 + 2 * P.M, by dsimp only [toProtocol]; omega⟩ with
      | .final _ _ K0 K1 C0 C1 =>
        fun r => xor (if b then C0 r else C1 r) (linHash (if b then K0 else K1) Z_unchosen r)
      | _ => fun _ => false, ?_⟩
    intro w
    dsimp only [PassiveOTProtocol.VBof]
    have hfin := P.toProtocol_Piof_final w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2
    dsimp only at hfin
    rw [hfin]
    -- Show Z_unchosen = packMaskedBlocks P.hm_pos (if b then L0 else L1) w.2.2.1.1
    set pi := P.toProtocol.Piof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2
    have hZ_eq : (fun pos : Fin (P.N * P.m) =>
        (PassiveOTProtocol.maskVec ((if b then P.posLabelSet false else P.posLabelSet true) pi)
          (P.toProtocol.Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2)
          ⟨pos.1, lt_of_lt_of_le pos.2 P.Nm_le_n⟩).getD false) =
        packMaskedBlocks P.hm_pos
          (fun i => decide (treeSignalLabel (signalFromStops (P.stopsFromPrefix pi i)) = some (!b)))
          w.2.2.1.1 := by
      funext pos
      unfold PassiveOTProtocol.maskVec packMaskedBlocks
      have hX := P.toProtocol_Xof w.1 w.2.1 b w.2.2.1 w.2.2.2.1 w.2.2.2.2
        ⟨pos.1, lt_of_lt_of_le pos.2 P.Nm_le_n⟩
      rw [dif_pos pos.2] at hX
      have hset : (if b then P.posLabelSet false else P.posLabelSet true) pi = P.posLabelSet (!b) pi := by
        cases b <;> rfl
      rw [hset]
      by_cases hmem : ⟨pos.1, lt_of_lt_of_le pos.2 P.Nm_le_n⟩ ∈ P.posLabelSet (!b) pi
      · rw [if_pos hmem]
        obtain ⟨_, hlab⟩ := (Finset.mem_filter.mp hmem).2
        simp only [Option.getD_some, hX, hlab, decide_true, ↓reduceIte]
      · rw [if_neg hmem]
        have hnot : treeSignalLabel (signalFromStops (P.stopsFromPrefix pi
            ⟨pos.1 / P.m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq pos.2 (mul_comm P.N P.m))⟩)) ≠ some (!b) := by
          intro h; exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pos.2, h⟩)
        simp [hnot]
    rw [hZ_eq]
    cases b <;> funext r <;> simp

end ARParams
end InfoTheory.PaperProofs.ObliviousTransferCapacityBsc
