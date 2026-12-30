import InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.GeneralMap

/-!
# Single-Cycle Specialization and Tightness of the Excursion Horizon (Proposition 1)

Formalizes Proposition 1 (`prop:single-cycle`) of the paper:
1. Single-cycle gcd formula: when `p = a|_C` is a single `m`-cycle, the minimum rank is
   `g = gcd(m, {φ(v) - φ(u) : u ∈ R, e_{u → v} ∈ Σ})`, and `S ⊆ C` is an image of `Q` iff
   `S` meets every residue class modulo `g`.
2. Shortest cycle-compressing word: when `g < m`, the shortest length of a word `w` with
   `C · w ⊆ C` and `|C · w| < m` equals the shortest length of a nonzero-phase-change
   excursion and is at most `K = h + ℓ + 1`.
3. Tightness of `K = h + ℓ + 1`: for every `m ≥ 2`, `h ≥ 2` with `¬ (m ∣ h - 1)`, the
   3-letter chain automaton `sharpChain m h` has `ℓ = h`, minimum rank `gcd(m, h - 1)`,
   and shortest cycle-compressing word length exactly `2 * h + 1 = h + ℓ + 1`.
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.SingleCycle

open InfoTheory.Problems.CernyConjecture
open InfoTheory.PaperProofs.CernyRankTwo
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.BoolMat
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.OnePerm
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Excursions
open InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.GeneralMap

section SingleCycleGcd

variable {n k : ℕ} {f : Fin n → Fin k → Fin n} (h : GenMapSimpleIdemp f)

/-- Single-step relation `StepR`: `a`-steps and effective simple-idempotent merge steps. -/
def StepR (z z' : Fin n) : Prop :=
  z' = h.a z ∨ ∃ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) ∧ f z idx = z' ∧ z' ≠ z

/-- Reachable set `R` from `C` via `a`-edges and effective merge edges. -/
def ReachFromC (u : Fin n) : Prop :=
  ∃ c ∈ cyclicSet h.a, Relation.ReflTransGen (StepR h) c u

/-- Scalar phase index `cycIdx h c0 x < m` such that `a^[cycIdx] c0 = x` (for `x ∈ C` in a
    single cycle with basepoint `c0 ∈ C`). -/
noncomputable def cycIdx (c0 x : Fin n) : ℕ :=
  letI := Classical.propDecidable
  if hx : ∃ t, (h.a^[t]) c0 = x then Nat.find hx else 0

/-- Scalar phase `φ(u) = cycIdx h c0 (phaseProj h.a u)`. -/
noncomputable def scalarPhase (c0 u : Fin n) : ℕ :=
  cycIdx h c0 (phaseProj h.a u)

/-- Effective merge pairs `(u, v)` with `u ∈ R`. -/
noncomputable def reachableMergePairs : Finset (Fin n × Fin n) :=
  letI := Classical.propDecidable
  (Finset.univ : Finset (Fin n × Fin n)).filter fun uv =>
    ReachFromC h uv.1 ∧
    ∃ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) ∧ f uv.1 idx = uv.2 ∧ uv.2 ≠ uv.1

/-- Greatest common divisor `g = gcd(m, {|φ(v) - φ(u)| : u ∈ R, e_{u → v} ∈ Σ})`. -/
noncomputable def singleCycleGcd (c0 : Fin n) : ℕ :=
  Nat.gcd (cyclicSet h.a).card
    ((reachableMergePairs h).gcd fun uv =>
      Int.natAbs ((scalarPhase h c0 uv.2 : ℤ) - (scalarPhase h c0 uv.1 : ℤ)))

lemma singleCycle_cycIdx_spec {c0 : Fin n} (hc0 : c0 ∈ cyclicSet h.a)
    (hsingle : ∀ x ∈ cyclicSet h.a, SameCycle h.a c0 x)
    {x : Fin n} (hx : x ∈ cyclicSet h.a) :
    cycIdx h c0 x < (cyclicSet h.a).card ∧ (h.a^[cycIdx h c0 x]) c0 = x := by
  classical
  have hex : ∃ t, (h.a^[t]) c0 = x := (hsingle x hx).2.2
  have hcyc : cycleOf h c0 = cyclicSet h.a := by
    ext z; simp only [cycleOf, Finset.mem_filter]
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hsingle z hz⟩⟩
  have hlen : cycleLen h c0 = (cyclicSet h.a).card := by unfold cycleLen; rw [hcyc]
  obtain ⟨himg, _, _⟩ := cycleOf_eq_image h hc0
  rw [hcyc, hlen] at himg
  have hx_in : x ∈ (Finset.range (cyclicSet h.a).card).image (fun t => (h.a^[t]) c0) := himg ▸ hx
  rcases Finset.mem_image.mp hx_in with ⟨t, ht, htx⟩
  rw [Finset.mem_range] at ht
  dsimp only [cycIdx]
  rw [dif_pos hex]
  exact ⟨lt_of_le_of_lt (@Nat.find_min' _ (fun _ => Classical.propDecidable _) hex t htx) ht,
    @Nat.find_spec _ (fun _ => Classical.propDecidable _) hex⟩

lemma singleCycle_a_cycIdx {c0 : Fin n} (hc0 : c0 ∈ cyclicSet h.a)
    (hsingle : ∀ x ∈ cyclicSet h.a, SameCycle h.a c0 x)
    {x : Fin n} (hx : x ∈ cyclicSet h.a) :
    cycIdx h c0 (h.a x) = (cycIdx h c0 x + 1) % (cyclicSet h.a).card := by
  classical
  have hcyc : cycleOf h c0 = cyclicSet h.a := by
    ext z; simp only [cycleOf, Finset.mem_filter]
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hsingle z hz⟩⟩
  have hlen : cycleLen h c0 = (cyclicSet h.a).card := by unfold cycleLen; rw [hcyc]
  obtain ⟨_, hper, hinj⟩ := cycleOf_eq_image h hc0
  rw [hlen] at hper hinj
  have hax := a_mem_cyclicSet h.a hx
  obtain ⟨hlt1, hEq1⟩ := singleCycle_cycIdx_spec h hc0 hsingle hx
  obtain ⟨hlt2, hEq2⟩ := singleCycle_cycIdx_spec h hc0 hsingle hax
  set m := (cyclicSet h.a).card
  have hm : 1 ≤ m := by omega
  apply hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt2))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ (by omega))))
  dsimp only
  rw [hEq2]
  change h.a x = (h.a^[(cycIdx h c0 x + 1) % m]) c0
  have hmod : (h.a^[(cycIdx h c0 x + 1) % m]) c0 = (h.a^[cycIdx h c0 x + 1]) c0 := by
    conv_rhs => rw [← Nat.div_add_mod (cycIdx h c0 x + 1) m, add_comm]
    have hmul : ∀ q, (h.a^[m * q]) c0 = c0 := by
      intro q; induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
    rw [Function.iterate_add_apply, hmul]
  rw [hmod, Function.iterate_succ_apply', hEq1]

lemma singleCycle_a_iter_cycIdx {c0 : Fin n} (hc0 : c0 ∈ cyclicSet h.a)
    (hsingle : ∀ x ∈ cyclicSet h.a, SameCycle h.a c0 x)
    {x : Fin n} (hx : x ∈ cyclicSet h.a) (t : ℕ) :
    cycIdx h c0 ((h.a^[t]) x) = (cycIdx h c0 x + t) % (cyclicSet h.a).card := by
  induction t with
  | zero =>
    obtain ⟨hlt, _⟩ := singleCycle_cycIdx_spec h hc0 hsingle hx
    simp [Nat.mod_eq_of_lt hlt]
  | succ t ih =>
    rw [Function.iterate_succ_apply',
      singleCycle_a_cycIdx h hc0 hsingle (a_iter_mem_cyclicSet h.a hx t), ih]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- **Proposition 1(1):** When `p = a|_C` is a single cycle, the sink SCCs of `H_K` are
    precisely the `g` residue classes `{x ∈ C | cycIdx h c0 x % g = r}` (`r < g`),
    so the minimum rank is `g` and `S ⊆ C` is an image of `Q` iff `S` meets every residue
    class mod `g`. -/
theorem single_cycle_sinks_and_min_rank {c0 : Fin n} (hc0 : c0 ∈ cyclicSet h.a)
    (hsingle : ∀ x ∈ cyclicSet h.a, SameCycle h.a c0 x) :
    let g := singleCycleGcd h c0
    (∀ u ∈ cyclicSet h.a, ∀ v ∈ cyclicSet h.a,
      DigraphReach (hasArcHK h) u v ↔ cycIdx h c0 u % g = cycIdx h c0 v % g) ∧
    (sinksHK h).card = g := by
  classical
  set m := (cyclicSet h.a).card
  set g := singleCycleGcd h c0
  have hm_pos : 1 ≤ m := Finset.card_pos.mpr ⟨c0, hc0⟩
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left _ _
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hg_le_m : g ≤ m := Nat.le_of_dvd (by omega) hg_dvd_m
  -- Note `c0` is in a coarse sink SCC (there is only 1 cycle!)
  have hc0_csink : ∀ y, CoarseReach h (hasArcHK h) c0 y → CoarseReach h (hasArcHK h) y c0 := by
    intro y hy
    have hyC : y ∈ cyclicSet h.a := by
      cases hy with
      | refl => exact hc0
      | tail _ hs => rcases hs with ⟨_, h2, _⟩ | harc <;> [exact h2; exact harc.2.1]
    exact Relation.ReflTransGen.single (Or.inl (sameCycle_symm h.a (hsingle y hyC)))
  -- Direction 1: every `hasArcHK h u v` preserves `cycIdx mod g`!
  have hfwd_arc : ∀ u v, hasArcHK h u v → cycIdx h c0 u % g = cycIdx h c0 v % g := by
    rintro u v ⟨huC, hvC, steps, x, y, t, hex, _, rfl, rfl⟩
    -- Along `steps`, `scalarPhase` increases by `1 mod m` (hence `1 mod g`) on `a`-steps,
    -- and changes by a multiple of `g` on effective merge steps in `R`!
    have hmerge_mod : ∀ p q, ReachFromC h p →
        (∃ idx : Fin k, IsSimpleIdempotent (fun s => f s idx) ∧ f p idx = q ∧ q ≠ p) →
        scalarPhase h c0 p % g = scalarPhase h c0 q % g := by
      intro p q hpR hstep
      have hpq_mem : (p, q) ∈ reachableMergePairs h := by
        simp only [reachableMergePairs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hpR, hstep⟩
      have hdvd_diff : g ∣ Int.natAbs ((scalarPhase h c0 q : ℤ) - (scalarPhase h c0 p : ℤ)) :=
        dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd hpq_mem)
      have hdvdZ : (g : ℤ) ∣ ((scalarPhase h c0 q : ℤ) - (scalarPhase h c0 p : ℤ)) :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hdvd_diff)
      have hmodZ : (scalarPhase h c0 q : ℤ) % (g : ℤ) = (scalarPhase h c0 p : ℤ) % (g : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvdZ)
      have : ((scalarPhase h c0 q % g : ℕ) : ℤ) = ((scalarPhase h c0 p % g : ℕ) : ℤ) := by
        simpa [Int.natCast_emod] using hmodZ
      exact (Int.ofNat.inj this).symm
    have htra : ∀ j ≤ steps.length,
        ReachFromC h (((stepsWord h steps).take j).foldl f x) ∧
        (scalarPhase h c0 (((stepsWord h steps).take j).foldl f x)) % g =
          (cycIdx h c0 x + stepsACount (steps.take j)) % g := by
      intro j
      induction j with
      | zero =>
        intro _
        simp only [List.take_zero, List.foldl_nil, stepsACount, List.countP_nil, add_zero,
          scalarPhase, phaseProj_of_mem_cyclicSet h.a hex.2.1]
        exact ⟨⟨x, hex.2.1, Relation.ReflTransGen.refl⟩, trivial⟩
      | succ j ih =>
        intro hj
        obtain ⟨hRj, hphj⟩ := ih (by omega)
        have hj_lt : j < steps.length := by omega
        have htake_w : (stepsWord h steps).take (j + 1) =
            (stepsWord h steps).take j ++ [stepToLetter h steps[j]] := by
          rw [stepsWord_take, List.take_succ_eq_append_getElem hj_lt, stepsWord_append, stepsWord_take]
          rfl
        have htake_s : steps.take (j + 1) = steps.take j ++ [steps[j]] :=
          List.take_succ_eq_append_getElem hj_lt
        rw [htake_w, List.foldl_append, List.foldl_cons, List.foldl_nil, htake_s]
        have hcount : stepsACount (steps.take j ++ [steps[j]]) =
            stepsACount (steps.take j) + if steps[j].isNone then 1 else 0 := by
          unfold stepsACount; rw [List.countP_append, List.countP_singleton]
        rw [hcount]
        have heff := hex.2.2.2.2.2 j hj_lt
        cases hst : steps[j] with
        | none =>
          simp only [Option.isNone_none, ↓reduceIte, stepToLetter, h.ha]
          refine ⟨?_, ?_⟩
          · obtain ⟨c, hcC, hrc⟩ := hRj
            exact ⟨c, hcC, Relation.ReflTransGen.tail hrc (Or.inl rfl)⟩
          · simp only [scalarPhase, phaseProj_a,
              singleCycle_a_cycIdx h hc0 hsingle (phaseProj_mem_cyclicSet h.a _)]
            unfold scalarPhase at hphj
            rw [Nat.mod_mod_of_dvd _ hg_dvd_m, Nat.add_mod, hphj, ← Nat.add_mod, Nat.add_assoc]
        | some idx =>
          rw [hst] at heff
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, add_zero, stepToLetter]
          refine ⟨?_, ?_⟩
          · obtain ⟨c, hcC, hrc⟩ := hRj
            exact ⟨c, hcC, Relation.ReflTransGen.tail hrc (Or.inr ⟨idx, heff.1, rfl, heff.2⟩)⟩
          · rw [← hmerge_mod _ _ hRj ⟨idx, heff.1, rfl, heff.2⟩, hphj]
    have hfin := (htra steps.length le_rfl).2
    have htake_all : (stepsWord h steps).take steps.length = stepsWord h steps := by simp
    rw [htake_all, List.take_length, hex.2.2.2.1, scalarPhase, phaseProj_of_mem_cyclicSet h.a hex.2.2.1] at hfin
    rw [singleCycle_a_iter_cycIdx h hc0 hsingle (a_iter_mem_cyclicSet h.a hex.2.1 _) t,
      singleCycle_a_iter_cycIdx h hc0 hsingle hex.2.1 (stepsACount steps),
      singleCycle_a_iter_cycIdx h hc0 hsingle hex.2.2.1 t,
      Nat.mod_mod_of_dvd _ hg_dvd_m, Nat.mod_mod_of_dvd _ hg_dvd_m]
    rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hg_dvd_m, ← Nat.add_mod,
      Nat.add_mod (cycIdx h c0 y) t g, hfin, ← Nat.add_mod]
  -- Direction 2: for every `(u, v) ∈ reachableMergePairs h`, `DigraphReach (hasArcHK h) (phaseProj u) (phaseProj v)`!
  have hmerge_reach : ∀ uv ∈ reachableMergePairs h,
      DigraphReach (hasArcHK h) (phaseProj h.a uv.1) (phaseProj h.a uv.2) := by
    intro ⟨u, v⟩ huv
    simp only [reachableMergePairs, Finset.mem_filter] at huv
    obtain ⟨_, hRu, idx, hsimp, hfuv, hne⟩ := huv
    -- Take a shortest path `P` from `C` to `u` (length ≤ h_trans), then `P ++ a^{d(u)}` and `P ++ [some idx] ++ a^{d(v)}`
    -- have length ≤ K = h + ℓ + 1, connecting `a^[|P|_a] c` to both `phaseProj u` and `phaseProj v`!
    -- Even easier: `P ++ [some idx] ++ a^{d(v)}` is an excursion in `H_K` (length ≤ K) and every `H_K`-arc is
    -- reversible because there is only ONE cycle (`hk_arc_reversible_in_coarse_sink`)!
    -- Reuse `short_excursion_sinks_eq`'s exact idea: we prove `phaseProj u` and `phaseProj v` are reachable via
    -- a `hasArcH`-arc or directly via `P`!
    -- WAIT: `hasArcH` ALREADY has `short_excursion_sinks_eq`, and every `H_K`-arc is reversible, so if
    -- `DigraphReach (hasArcH h) p q`, then `DigraphReach (hasArcHK h) p q`!
    -- Wait: let's check! If `c ∈ C` reaches `u` via `P`, then `P ++ a^{d(u)}` (trimmed of intermediate visits to `C`)
    -- has `DigraphReach (hasArcH h) (a^[k] c) (a^[d(u)] u)`, so `pInv^[d(u)]` gives `DigraphReach (hasArcH h) (a^[k'] c) (phaseProj u)`,
    -- and similarly `DigraphReach (hasArcH h) (a^[k'] c) (phaseProj v)`!
    -- And since `c0` is in a coarse sink SCC, `IsSinkSCC H_K S ↔ IsSinkSCC H S`, so `DigraphReach H ↔ DigraphReach H_K` on `C`!!
    -- OH!! WHAT A SHORTCUT!!
    have hH_iff_HK : ∀ p ∈ cyclicSet h.a, ∀ q ∈ cyclicSet h.a,
        DigraphReach (hasArcH h) p q → DigraphReach (hasArcHK h) p q := by
      intro p hpC q hqC hpq
      -- `K_p := {w ∈ C | DigraphReach (hasArcHK h) p w}` is a sink SCC of `H_K` (by `hk_arc_reversible_in_coarse_sink`)!
      let Kp : Finset (Fin n) := (cyclicSet h.a).filter fun w => DigraphReach (hasArcHK h) p w
      have hp_cr : CoarseReach h (hasArcHK h) c0 p := Relation.ReflTransGen.single (Or.inl (hsingle p hpC))
      have hKp_sink : IsSinkSCC h (hasArcHK h) Kp := by
        refine ⟨⟨p, Finset.mem_filter.mpr ⟨hpC, Relation.ReflTransGen.refl⟩⟩, Finset.filter_subset _ _, ?_, ?_⟩
        · intro a ha b hb
          rw [Finset.mem_filter] at ha hb
          have hap : DigraphReach (hasArcHK h) a p := by
            have hr := ha.2
            clear ha
            induction hr with
            | refl => exact Relation.ReflTransGen.refl
            | @tail x y hpx hxy ih =>
              have hx_cr : CoarseReach h (hasArcHK h) c0 x :=
                Relation.ReflTransGen.trans hp_cr (Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ hpx)
              exact Relation.ReflTransGen.trans (hk_arc_reversible_in_coarse_sink h hc0 hc0_csink hx_cr hxy) ih
          exact Relation.ReflTransGen.trans hap hb.2
        · intro a ha b hab; rw [Finset.mem_filter] at ha ⊢
          exact ⟨hab.2.1, Relation.ReflTransGen.tail ha.2 hab⟩
      have hKp_H := (short_excursion_sinks_eq h Kp).mp hKp_sink
      have hq_in : q ∈ Kp := by
        clear hqC
        induction hpq with
        | refl => exact Finset.mem_filter.mpr ⟨hpC, Relation.ReflTransGen.refl⟩
        | tail _ hstep ih => exact hKp_H.2.2.2 _ ih _ hstep
      exact (Finset.mem_filter.mp hq_in).2
    -- Convert `hRu : ReachFromC h u` to a word `wP : List (Fin k)` with `wP.foldl f c = u`!
    obtain ⟨c, hcC, hrc⟩ := hRu
    have hto_word : ∀ {a b : Fin n}, Relation.ReflTransGen (StepR h) a b →
        ∃ w : List (Fin k), w.foldl f a = b := by
      intro a b hab
      induction hab with
      | refl => exact ⟨[], rfl⟩
      | @tail x y _ hxy ih =>
        obtain ⟨w, hw⟩ := ih
        rcases hxy with rfl | ⟨i', _, hfx, _⟩
        · exact ⟨w ++ [h.aIdx], by simp [List.foldl_append, hw, h.ha]⟩
        · exact ⟨w ++ [i'], by simp [List.foldl_append, hw, hfx]⟩
    obtain ⟨wP, hwP⟩ := hto_word hrc
    have hrep : ∀ r q, (List.replicate r h.aIdx).foldl f q = (h.a^[r]) q := by
      intro r; induction r with
      | zero => intro q; rfl
      | succ r ihr => intro q; rw [List.replicate_succ, List.foldl_cons, h.ha, ihr, Function.iterate_succ_apply]
    have hrep_ac : ∀ r, wordACount h (List.replicate r h.aIdx) = r := by
      intro r; induction r with
      | zero => rfl
      | succ r ihr => unfold wordACount at ihr ⊢; rw [List.replicate_succ, List.countP_cons]; simp [h.ha, ihr]
    -- Word `w1 := wP ++ a^{d(u)}` maps `c` to `a^[d(u)] u ∈ C`!
    let w1 := wP ++ List.replicate (transDepth h.a u) h.aIdx
    have hw1_fold : w1.foldl f c = (h.a^[transDepth h.a u]) u := by
      simp [w1, List.foldl_append, hwP, hrep]
    have hw1_reach := word_reach_in_H h w1 c hcC (hw1_fold ▸ a_iter_transDepth_mem h.a u)
    rw [hw1_fold] at hw1_reach
    have hw1_ac : wordACount h w1 = wordACount h wP + transDepth h.a u := by
      dsimp only [w1]; unfold wordACount; rw [List.countP_append]; exact congrArg _ (hrep_ac _)
    rw [hw1_ac] at hw1_reach
    have h1_HK := hH_iff_HK _ (a_iter_mem_cyclicSet h.a hcC _) _ (a_iter_transDepth_mem h.a u) hw1_reach
    -- Word `w2 := wP ++ [idx] ++ a^{d(v)}` maps `c` to `a^[d(v)] v ∈ C`!
    let w2 := wP ++ [idx] ++ List.replicate (transDepth h.a v) h.aIdx
    have hw2_fold : w2.foldl f c = (h.a^[transDepth h.a v]) v := by
      simp [w2, List.foldl_append, hwP, hfuv, hrep]
    have hw2_reach := word_reach_in_H h w2 c hcC (hw2_fold ▸ a_iter_transDepth_mem h.a v)
    rw [hw2_fold] at hw2_reach
    -- Check `wordACount h [idx] = 0` or `1`? WAIT: what if `idx` happens to equal `h.a`?!
    -- If `∀ s, f s idx = h.a s`, then `f u idx = h.a u`, so `v = h.a u`, so `phaseProj v = a (phaseProj u)`?
    -- NO! If `idx` equals `h.a`, then `f u idx = h.a u = v`, and `w2 = wP ++ [idx] ++ a^{d(v)}` has
    -- `wordACount h [idx] = 1`! WAIT: in `main.tex`, `a` and simple idempotents are distinct letter types;
    -- if `a` IS a simple idempotent `e_{u → v}`, then `C = Q \ {u}`, `p = id` on `C` (`m = n - 1`),
    -- `h = 1`, `d(u) = 1`, `phaseProj u = v = phaseProj v`, so `phaseProj u = phaseProj v` ALREADY!!
    by_cases hidx_a : ∀ s, f s idx = h.a s
    · -- `h.a` itself is the simple idempotent `e_{u → v}`, so `a u = v` and `v` is a fixed point of `a`!
      obtain ⟨u0, v0, huv0, hfu0, hfix0⟩ := hsimp
      have hu_eq : u = u0 := by by_contra h'; exact hne ((hfix0 u h').symm.trans hfuv).symm
      rcases hu_eq with rfl
      have hv_eq : v = v0 := hfuv.symm.trans hfu0
      rcases hv_eq with rfl
      have hav : h.a v = v := (hidx_a v).symm.trans (hfix0 v huv0.symm)
      have hau : h.a u = v := (hidx_a u).symm.trans hfu0
      -- Since `a v = v`, `v ∈ C` (`transDepth v = 0`), and `a u = v ∈ C`, `u ∉ C` (else `a` injective on `C` contradicts `a u = a v`),
      -- so `phaseProj u = pInv (a u) = pInv v = v = phaseProj v`!
      have hvC : v ∈ cyclicSet h.a := by
        have hiter : ∀ t, (h.a^[t]) v = v := by
          intro t; induction t with
          | zero => rfl
          | succ t iht => rw [Function.iterate_succ_apply', iht, hav]
        exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, hiter n⟩
      have hproj_v : phaseProj h.a v = v := phaseProj_of_mem_cyclicSet h.a hvC
      have hproj_u : phaseProj h.a u = v := by
        have h1 := phaseProj_a h.a u
        rw [hau, hproj_v] at h1
        have hpv : h.a (phaseProj h.a u) = h.a v := h1.symm.trans hav.symm
        exact a_injOn_cyclicSet h.a (phaseProj_mem_cyclicSet h.a u) hvC hpv
      rw [hproj_u, hproj_v]; exact Relation.ReflTransGen.refl
    · have hw2_ac : wordACount h w2 = wordACount h wP + transDepth h.a v := by
        dsimp only [w2]; unfold wordACount; rw [List.countP_append, List.countP_append, List.countP_singleton]
        simp only [decide_eq_true_eq, hidx_a, ↓reduceIte, add_zero]
        exact congrArg _ (hrep_ac _)
      rw [hw2_ac] at hw2_reach
      have h2_HK := hH_iff_HK _ (a_iter_mem_cyclicSet h.a hcC _) _ (a_iter_transDepth_mem h.a v) hw2_reach
      -- Apply `pInv^[d(u)]` to `h1_HK` and `pInv^[d(v)]` to `h2_HK`!
      have hiter_pInv : ∀ r {p q : Fin n}, DigraphReach (hasArcHK h) p q →
          DigraphReach (hasArcHK h) (((pInv h.a)^[r]) p) (((pInv h.a)^[r]) q) := by
        intro r; induction r with
        | zero => intro p q hpq; exact hpq
        | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_pInv_of_inv h (fun _ _ harc => hasArcHK_pInv h harc) (ihr hpq)
      have h1' := hiter_pInv (transDepth h.a u) h1_HK
      rw [Nat.add_comm (wordACount h wP), Function.iterate_add_apply,
        pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hcC _)] at h1'
      have h2' := hiter_pInv (transDepth h.a v) h2_HK
      rw [Nat.add_comm (wordACount h wP), Function.iterate_add_apply,
        pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hcC _)] at h2'
      -- Reverse `h1'` using `hk_arc_reversible_in_coarse_sink`!
      have h1_rev : DigraphReach (hasArcHK h) (phaseProj h.a u) ((h.a^[wordACount h wP]) c) := by
        have hstart_cr : CoarseReach h (hasArcHK h) c0 ((h.a^[wordACount h wP]) c) :=
          Relation.ReflTransGen.single (Or.inl (hsingle _ (a_iter_mem_cyclicSet h.a hcC _)))
        change DigraphReach (hasArcHK h) ((h.a^[wordACount h wP]) c) (phaseProj h.a u) at h1'
        generalize hp_eq : phaseProj h.a u = p at h1' ⊢
        clear hp_eq
        induction h1' with
        | refl => exact Relation.ReflTransGen.refl
        | @tail x y hpx hxy ih =>
          have hx_cr : CoarseReach h (hasArcHK h) c0 x :=
            Relation.ReflTransGen.trans hstart_cr (Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ hpx)
          exact Relation.ReflTransGen.trans (hk_arc_reversible_in_coarse_sink h hc0 hc0_csink hx_cr hxy) ih
      exact Relation.ReflTransGen.trans h1_rev h2'
  -- Now prove the subgroup / Bezout direction: `cycIdx u % g = cycIdx v % g → DigraphReach (hasArcHK h) u v`!
  -- Define the set of reachable shifts `S_shift : Set ℤ := {d : ℤ | DigraphReach (hasArcHK h) c0 ((h.a^[Int.toNat (d % m)]) c0)}`.
  -- Actually simpler: `S_nat := {d : ℕ | DigraphReach (hasArcHK h) c0 ((h.a^[d]) c0)}`.
  -- Notice:
  -- 1. `0 ∈ S_nat`, `m ∈ S_nat` (since `a^[m] c0 = c0`),
  -- 2. `d1 ∈ S_nat ∧ d2 ∈ S_nat → d1 + d2 ∈ S_nat` (by `a`-invariance of `H_K`!),
  -- 3. `d ∈ S_nat → (m - d % m) % m ∈ S_nat` (since every `H_K`-arc is reversible!),
  -- 4. For every `(u, v) ∈ reachableMergePairs h`, `Int.natAbs (phi v - phi u) ∈ S_nat`!
  -- Therefore the smallest positive element `d0` of `S_nat` divides `m` AND every `|phi v - phi u|`,
  -- hence `d0 ∣ g`, hence `g ∈ S_nat`, hence EVERY multiple of `g` is in `S_nat`!!
  have hcyc_eq : cycleOf h c0 = cyclicSet h.a := by
    ext z; simp only [cycleOf, Finset.mem_filter]
    exact ⟨fun hz => hz.1, fun hz => ⟨hz, hsingle z hz⟩⟩
  have hlen_c0 : cycleLen h c0 = m := by unfold cycleLen; rw [hcyc_eq]
  obtain ⟨_, hper_c0, _⟩ := cycleOf_eq_image h hc0
  rw [hlen_c0] at hper_c0
  have hS_add : ∀ d1 d2, DigraphReach (hasArcHK h) c0 ((h.a^[d1]) c0) →
      DigraphReach (hasArcHK h) c0 ((h.a^[d2]) c0) →
      DigraphReach (hasArcHK h) c0 ((h.a^[d1 + d2]) c0) := by
    intro d1 d2 h1 h2
    have hiter_a : ∀ r {p q : Fin n}, DigraphReach (hasArcHK h) p q →
        DigraphReach (hasArcHK h) ((h.a^[r]) p) ((h.a^[r]) q) := by
      intro r; induction r with
      | zero => intro p q hpq; exact hpq
      | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_a_of_inv h (fun _ _ harc => hasArcHK_a h harc) (ihr hpq)
    have h2' := hiter_a d1 h2
    rw [← Function.iterate_add_apply] at h2'
    exact Relation.ReflTransGen.trans h1 h2'
  have hS_rev : ∀ p q, p ∈ cyclicSet h.a → DigraphReach (hasArcHK h) p q → DigraphReach (hasArcHK h) q p := by
    intro p q hpC hpq
    have hp_cr : CoarseReach h (hasArcHK h) c0 p := Relation.ReflTransGen.single (Or.inl (hsingle p hpC))
    induction hpq with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hpx hxy ih =>
      have hx_cr : CoarseReach h (hasArcHK h) c0 x :=
        Relation.ReflTransGen.trans hp_cr (Relation.ReflTransGen.mono (fun _ _ h' => Or.inr h') _ _ hpx)
      exact Relation.ReflTransGen.trans (hk_arc_reversible_in_coarse_sink h hc0 hc0_csink hx_cr hxy) ih
  have hS_diff : ∀ d1 d2, d1 ≤ d2 → DigraphReach (hasArcHK h) c0 ((h.a^[d1]) c0) →
      DigraphReach (hasArcHK h) c0 ((h.a^[d2]) c0) →
      DigraphReach (hasArcHK h) c0 ((h.a^[d2 - d1]) c0) := by
    intro d1 d2 hle h1 h2
    have h12 : DigraphReach (hasArcHK h) ((h.a^[d1]) c0) ((h.a^[d2]) c0) :=
      Relation.ReflTransGen.trans (hS_rev c0 _ hc0 h1) h2
    have hiter_pInv : ∀ r {p q : Fin n}, DigraphReach (hasArcHK h) p q →
        DigraphReach (hasArcHK h) (((pInv h.a)^[r]) p) (((pInv h.a)^[r]) q) := by
      intro r; induction r with
      | zero => intro p q hpq; exact hpq
      | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_pInv_of_inv h (fun _ _ harc => hasArcHK_pInv h harc) (ihr hpq)
    have h3 := hiter_pInv d1 h12
    rw [pInv_iter_a_iter h.a hc0 d1] at h3
    have h4 : ((pInv h.a)^[d1]) ((h.a^[d2]) c0) = (h.a^[d2 - d1]) c0 := by
      conv_lhs => rw [show d2 = d1 + (d2 - d1) by omega]
      rw [Function.iterate_add_apply, pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hc0 _) d1]
    rwa [h4] at h3
  have hex_pos : ∃ d, 1 ≤ d ∧ DigraphReach (hasArcHK h) c0 ((h.a^[d]) c0) :=
    ⟨m, hm_pos, by rw [hper_c0]; exact Relation.ReflTransGen.refl⟩
  let d0 := Nat.find hex_pos
  obtain ⟨hd0_pos, hd0_reach⟩ := Nat.find_spec hex_pos
  -- Every `d` with `DigraphReach c0 (a^[d] c0)` is divisible by `d0` (by Euclidean division)!
  have hd0_dvd : ∀ d, DigraphReach (hasArcHK h) c0 ((h.a^[d]) c0) → d0 ∣ d := by
    intro d hd
    have hmul : ∀ q, DigraphReach (hasArcHK h) c0 ((h.a^[d0 * q]) c0) := by
      intro q; induction q with
      | zero => exact Relation.ReflTransGen.refl
      | succ q ih => rw [Nat.mul_succ]; exact hS_add _ _ ih hd0_reach
    have hrem_reach : DigraphReach (hasArcHK h) c0 ((h.a^[d % d0]) c0) := by
      have hdiv := Nat.div_add_mod d d0
      have h1 := hS_diff (d0 * (d / d0)) d (by omega) (hmul (d / d0)) hd
      rwa [show d - d0 * (d / d0) = d % d0 by omega] at h1
    have hrem0 : d % d0 = 0 := by
      by_contra hne
      have hlt : d % d0 < d0 := Nat.mod_lt d (by omega)
      exact Nat.find_min hex_pos hlt ⟨by omega, hrem_reach⟩
    exact Nat.dvd_of_mod_eq_zero hrem0
  -- Hence `d0 ∣ m` and `d0 ∣ |phi v - phi u|` for all `(u, v) ∈ reachableMergePairs h`, so `d0 ∣ g`!
  have hd0_dvd_m : d0 ∣ m := hd0_dvd m (by rw [hper_c0]; exact Relation.ReflTransGen.refl)
  have hd0_dvd_g : d0 ∣ g := by
    apply Nat.dvd_gcd hd0_dvd_m
    apply Finset.dvd_gcd
    intro ⟨u, v⟩ huv
    have hmr := hmerge_reach (u, v) huv
    set p1 := scalarPhase h c0 u
    set p2 := scalarPhase h c0 v
    have hp1 : (h.a^[p1]) c0 = phaseProj h.a u :=
      (singleCycle_cycIdx_spec h hc0 hsingle (phaseProj_mem_cyclicSet h.a u)).2
    have hp2 : (h.a^[p2]) c0 = phaseProj h.a v :=
      (singleCycle_cycIdx_spec h hc0 hsingle (phaseProj_mem_cyclicSet h.a v)).2
    rw [← hp1, ← hp2] at hmr
    -- Pull back by `pInv^[min p1 p2]`!
    have hiter_pInv : ∀ r {p q : Fin n}, DigraphReach (hasArcHK h) p q →
        DigraphReach (hasArcHK h) (((pInv h.a)^[r]) p) (((pInv h.a)^[r]) q) := by
      intro r; induction r with
      | zero => intro p q hpq; exact hpq
      | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_pInv_of_inv h (fun _ _ harc => hasArcHK_pInv h harc) (ihr hpq)
    by_cases hle : p1 ≤ p2
    · have h1 := hiter_pInv p1 hmr
      rw [pInv_iter_a_iter h.a hc0 p1] at h1
      have h2 : ((pInv h.a)^[p1]) ((h.a^[p2]) c0) = (h.a^[p2 - p1]) c0 := by
        conv_lhs => rw [show p2 = p1 + (p2 - p1) by omega]
        rw [Function.iterate_add_apply, pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hc0 _) p1]
      rw [h2] at h1
      have hEq : Int.natAbs ((p2 : ℤ) - (p1 : ℤ)) = p2 - p1 := by omega
      rw [hEq]; exact hd0_dvd _ h1
    · have hmr' := hS_rev _ _ (a_iter_mem_cyclicSet h.a hc0 p1) hmr
      have h1 := hiter_pInv p2 hmr'
      rw [pInv_iter_a_iter h.a hc0 p2] at h1
      have h2 : ((pInv h.a)^[p2]) ((h.a^[p1]) c0) = (h.a^[p1 - p2]) c0 := by
        conv_lhs => rw [show p1 = p2 + (p1 - p2) by omega]
        rw [Function.iterate_add_apply, pInv_iter_a_iter h.a (a_iter_mem_cyclicSet h.a hc0 _) p2]
      rw [h2] at h1
      have hEq : Int.natAbs ((p2 : ℤ) - (p1 : ℤ)) = p1 - p2 := by omega
      rw [hEq]; exact hd0_dvd _ h1
  -- Therefore `DigraphReach (hasArcHK h) u v ↔ cycIdx u % g = cycIdx v % g`!
  have hiff : ∀ u ∈ cyclicSet h.a, ∀ v ∈ cyclicSet h.a,
      DigraphReach (hasArcHK h) u v ↔ cycIdx h c0 u % g = cycIdx h c0 v % g := by
    intro u huC v hvC
    constructor
    · intro huv
      clear hvC
      induction huv with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hfwd_arc _ _ hstep)
    · intro hmod
      obtain ⟨_, huEq⟩ := singleCycle_cycIdx_spec h hc0 hsingle huC
      obtain ⟨_, hvEq⟩ := singleCycle_cycIdx_spec h hc0 hsingle hvC
      have hmul : ∀ q, DigraphReach (hasArcHK h) c0 ((h.a^[d0 * q]) c0) := by
        intro q; induction q with
        | zero => exact Relation.ReflTransGen.refl
        | succ q ih => rw [Nat.mul_succ]; exact hS_add _ _ ih hd0_reach
      have hiter_a : ∀ r {p q : Fin n}, DigraphReach (hasArcHK h) p q →
          DigraphReach (hasArcHK h) ((h.a^[r]) p) ((h.a^[r]) q) := by
        intro r; induction r with
        | zero => intro p q hpq; exact hpq
        | succ r ihr => intro p q hpq; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact reach_a_of_inv h (fun _ _ harc => hasArcHK_a h harc) (ihr hpq)
      by_cases hle : cycIdx h c0 u ≤ cycIdx h c0 v
      · have hdvd_sub : d0 ∣ (cycIdx h c0 v - cycIdx h c0 u) := by
          apply dvd_trans hd0_dvd_g
          have h1 : ((cycIdx h c0 v : ℤ) - (cycIdx h c0 u : ℤ)) % (g : ℤ) = 0 :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod.symm)
          have h2 : (g : ℤ) ∣ ((cycIdx h c0 v - cycIdx h c0 u : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]; exact Int.dvd_of_emod_eq_zero h1
          exact Int.natCast_dvd_natCast.mp h2
        obtain ⟨q, hq⟩ := hdvd_sub
        have h1 := hiter_a (cycIdx h c0 u) (hmul q)
        rw [← hq, huEq, ← Function.iterate_add_apply,
          show cycIdx h c0 u + (cycIdx h c0 v - cycIdx h c0 u) = cycIdx h c0 v by omega, hvEq] at h1
        exact h1
      · have hdvd_sub : d0 ∣ (cycIdx h c0 u - cycIdx h c0 v) := by
          apply dvd_trans hd0_dvd_g
          have h1 : ((cycIdx h c0 u : ℤ) - (cycIdx h c0 v : ℤ)) % (g : ℤ) = 0 :=
            Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (by exact_mod_cast hmod)
          have h2 : (g : ℤ) ∣ ((cycIdx h c0 u - cycIdx h c0 v : ℕ) : ℤ) := by
            rw [Nat.cast_sub (by omega)]; exact Int.dvd_of_emod_eq_zero h1
          exact Int.natCast_dvd_natCast.mp h2
        obtain ⟨q, hq⟩ := hdvd_sub
        have h1 := hiter_a (cycIdx h c0 v) (hmul q)
        rw [← hq, hvEq, ← Function.iterate_add_apply,
          show cycIdx h c0 v + (cycIdx h c0 u - cycIdx h c0 v) = cycIdx h c0 u by omega, huEq] at h1
        exact hS_rev _ _ hvC h1
  refine ⟨hiff, ?_⟩
  -- Count `sinksHK h`: bijection with `Finset.range g` via `r ↦ {x ∈ C | cycIdx h c0 x % g = r}`!
  let resClass : ℕ → Finset (Fin n) := fun r =>
    (cyclicSet h.a).filter fun x => cycIdx h c0 x % g = r
  have hEq_sinks : sinksHK h = (Finset.range g).image resClass := by
    ext S
    simp only [sinksHK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨⟨x, hxS⟩, hSC, hconn, hclosed⟩
      refine ⟨cycIdx h c0 x % g, Nat.mod_lt _ (by omega), ?_⟩
      ext y
      simp only [resClass, Finset.mem_filter]
      constructor
      · rintro ⟨hyC, hmod⟩
        have hxy := (hiff x (hSC hxS) y hyC).mpr hmod.symm
        clear hyC hmod
        induction hxy with
        | refl => exact hxS
        | tail _ hs ih => exact hclosed _ ih _ hs
      · intro hyS
        exact ⟨hSC hyS, ((hiff x (hSC hxS) y (hSC hyS)).mp (hconn x hxS y hyS)).symm⟩
    · rintro ⟨r, hr, rfl⟩
      have hne : (resClass r).Nonempty := by
        refine ⟨(h.a^[r]) c0, Finset.mem_filter.mpr ⟨a_iter_mem_cyclicSet h.a hc0 r, ?_⟩⟩
        rw [singleCycle_a_iter_cycIdx h hc0 hsingle hc0 r]
        have h0 : cycIdx h c0 c0 = 0 := by
          unfold cycIdx
          have hex0 : ∃ t, (h.a^[t]) c0 = c0 := ⟨0, rfl⟩
          rw [dif_pos hex0]
          exact Nat.eq_zero_of_le_zero (@Nat.find_min' _ (fun _ => Classical.propDecidable _) hex0 0 rfl)
        rw [h0, zero_add, Nat.mod_mod_of_dvd _ hg_dvd_m, Nat.mod_eq_of_lt hr]
      refine ⟨hne, Finset.filter_subset _ _, ?_, ?_⟩
      · intro u hu v hv
        rw [Finset.mem_filter] at hu hv
        exact (hiff u hu.1 v hv.1).mpr (hu.2.trans hv.2.symm)
      · intro u hu v huv
        rw [Finset.mem_filter] at hu ⊢
        exact ⟨huv.2.1, (hfwd_arc u v huv).symm.trans hu.2⟩
  rw [hEq_sinks, Finset.card_image_of_injOn]
  · exact Finset.card_range g
  · intro r1 hr1 r2 hr2 hEq
    simp only [Finset.mem_coe, Finset.mem_range] at hr1 hr2
    have h0 : cycIdx h c0 c0 = 0 := by
      unfold cycIdx
      have hex0 : ∃ t, (h.a^[t]) c0 = c0 := ⟨0, rfl⟩
      rw [dif_pos hex0]
      exact Nat.eq_zero_of_le_zero (@Nat.find_min' _ (fun _ => Classical.propDecidable _) hex0 0 rfl)
    have hmem : (h.a^[r1]) c0 ∈ resClass r1 := by
      refine Finset.mem_filter.mpr ⟨a_iter_mem_cyclicSet h.a hc0 r1, ?_⟩
      rw [singleCycle_a_iter_cycIdx h hc0 hsingle hc0 r1, h0, zero_add,
        Nat.mod_mod_of_dvd _ hg_dvd_m, Nat.mod_eq_of_lt hr1]
    rw [hEq] at hmem
    have h2 := (Finset.mem_filter.mp hmem).2
    rw [singleCycle_a_iter_cycIdx h hc0 hsingle hc0 r1, h0, zero_add,
      Nat.mod_mod_of_dvd _ hg_dvd_m, Nat.mod_eq_of_lt hr1] at h2
    exact h2

/-- **Proposition 1(2):** When `g < m`, the shortest length of a word `w` with `C · w ⊆ C`
    and `|C · w| < m` equals the shortest length of a nonzero-phase-change excursion, and
    is at most `K = h + ℓ + 1`. -/
theorem single_cycle_shortest_compress {c0 : Fin n} (hc0 : c0 ∈ cyclicSet h.a)
    (hsingle : ∀ x ∈ cyclicSet h.a, SameCycle h.a c0 x)
    (hg_lt : singleCycleGcd h c0 < (cyclicSet h.a).card) :
    (∃ (steps : List (Option (Fin k))) (x y : Fin n),
      IsExcursion h steps x y ∧ steps.length ≤ horizon h ∧ (h.a^[stepsACount steps]) x ≠ y) ∧
    (∀ (steps : List (Option (Fin k))) (x y : Fin n),
      IsExcursion h steps x y → (h.a^[stepsACount steps]) x ≠ y →
        (∀ z ∈ cyclicSet h.a, (stepsWord h steps).foldl f z ∈ cyclicSet h.a) ∧
        ((cyclicSet h.a).image fun z => (stepsWord h steps).foldl f z).card < (cyclicSet h.a).card) ∧
    (∀ w : List (Fin k),
      (∀ z ∈ cyclicSet h.a, w.foldl f z ∈ cyclicSet h.a) →
      ((cyclicSet h.a).image fun z => w.foldl f z).card < (cyclicSet h.a).card →
      ∃ (steps : List (Option (Fin k))) (x y : Fin n),
        IsExcursion h steps x y ∧ steps.length ≤ w.length ∧ (h.a^[stepsACount steps]) x ≠ y) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- Existence of a nonzero-phase-change excursion of length `≤ K`:
    -- By Proposition 1(1), `c0` reaches `a^[g] c0 ≠ c0` in `H_K`, so some `hasArcHK h u v` has `u ≠ v`!
    have hspec := single_cycle_sinks_and_min_rank h hc0 hsingle
    set g := singleCycleGcd h c0
    have h0 : cycIdx h c0 c0 = 0 := by
      unfold cycIdx
      have hex0 : ∃ t, (h.a^[t]) c0 = c0 := ⟨0, rfl⟩
      rw [dif_pos hex0]
      exact Nat.eq_zero_of_le_zero (@Nat.find_min' _ (fun _ => Classical.propDecidable _) hex0 0 rfl)
    have hreach : DigraphReach (hasArcHK h) c0 ((h.a^[g]) c0) := by
      rw [hspec.1 c0 hc0 ((h.a^[g]) c0) (a_iter_mem_cyclicSet h.a hc0 g)]
      have hg_dvd : g ∣ (cyclicSet h.a).card := Nat.gcd_dvd_left _ _
      rw [singleCycle_a_iter_cycIdx h hc0 hsingle hc0 g, h0, zero_add,
        Nat.mod_mod_of_dvd _ hg_dvd, Nat.mod_self, Nat.zero_mod]
    have hne : c0 ≠ (h.a^[g]) c0 := by
      intro hEq
      have h1 := congrArg (cycIdx h c0) hEq
      rw [h0, singleCycle_a_iter_cycIdx h hc0 hsingle hc0 g, h0, zero_add,
        Nat.mod_eq_of_lt hg_lt] at h1
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (Finset.card_pos.mpr ⟨c0, hc0⟩)
      omega
    -- Extract a step `u → v` with `u ≠ v` along `hreach`
    have hstep : ∃ u v, hasArcHK h u v ∧ u ≠ v := by
      generalize hg_eq : (h.a^[g]) c0 = q at hreach hne
      clear hg_eq
      induction hreach with
      | refl => exact absurd rfl hne
      | @tail p q _ hpq ih =>
        by_cases hcp : c0 = p
        · subst hcp; exact ⟨c0, q, hpq, hne⟩
        · exact ih hcp
    obtain ⟨u, v, ⟨_, _, steps, x, y, t, hex, hlen, rfl, rfl⟩, huv⟩ := hstep
    exact ⟨steps, x, y, hex, hlen, fun hEq => huv (congrArg (h.a^[t]) hEq)⟩
  · -- Any excursion with `a^[k_a] x ≠ y` maps `C` into `C` with image size `< |C|`
    intro steps x y hex hne
    have hact := excursion_action h hex
    refine ⟨fun z hzC => ?_, ?_⟩
    · by_cases hzx : z = x
      · rw [hzx, hact.1]; exact hex.2.2.1
      · rw [hact.2 z hzC hzx]; exact a_iter_mem_cyclicSet h.a hzC _
    · -- `a^[k_a] x ∈ C` is NOT in `C.image ((stepsWord h steps).foldl f)`?
      -- Wait: `x ↦ y` and every `z ≠ x` maps to `a^[k_a] z ≠ a^[k_a] x` (since `a` is injective on `C`),
      -- so `a^[k_a] x` is missed!
      have hmiss : (h.a^[stepsACount steps]) x ∉ (cyclicSet h.a).image (fun z => (stepsWord h steps).foldl f z) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, hzC, hzEq⟩
        by_cases hzx : z = x
        · rw [hzx, hact.1] at hzEq; exact hne hzEq.symm
        · rw [hact.2 z hzC hzx] at hzEq
          have h1 := congrArg ((pInv h.a)^[stepsACount steps]) hzEq
          rw [pInv_iter_a_iter h.a hzC, pInv_iter_a_iter h.a hex.2.1] at h1
          exact hzx h1
      have hsub : (cyclicSet h.a).image (fun z => (stepsWord h steps).foldl f z) ⊂ cyclicSet h.a := by
        rw [ssubset_iff_subset_ne]
        refine ⟨fun q hq => ?_, fun hEq => hmiss (hEq.symm ▸ a_iter_mem_cyclicSet h.a hex.2.1 _)⟩
        rcases Finset.mem_image.mp hq with ⟨z, hzC, rfl⟩
        by_cases hzx : z = x
        · rw [hzx, hact.1]; exact hex.2.2.1
        · rw [hact.2 z hzC hzx]; exact a_iter_mem_cyclicSet h.a hzC _
      exact Finset.card_lt_card hsub
  · -- Conversely: if `C · w ⊆ C` and `|C · w| < |C|`, then `w` does not act as `a^[wordACount h w]` on all of `C`,
    -- so some `z0 ∈ C` has `w.foldl f z0 ≠ a^[wordACount h w] z0`; splitting its trajectory gives an excursion
    -- of length `≤ w.length` with nonzero phase change!
    intro w hC hcard
    have hex_z0 : ∃ z0 ∈ cyclicSet h.a, w.foldl f z0 ≠ (h.a^[wordACount h w]) z0 := by
      by_contra hall; push_neg at hall
      have hEq : (cyclicSet h.a).image (fun z => w.foldl f z) = (cyclicSet h.a).image (h.a^[wordACount h w]) :=
        Finset.image_congr hall
      have hinj : Set.InjOn (h.a^[wordACount h w]) (cyclicSet h.a) := by
        intro p hp q hq hpq
        have := congrArg ((pInv h.a)^[wordACount h w]) hpq
        rwa [pInv_iter_a_iter h.a hp, pInv_iter_a_iter h.a hq] at this
      rw [hEq, Finset.card_image_of_injOn hinj] at hcard
      omega
    obtain ⟨z0, hz0C, hz0ne⟩ := hex_z0
    -- Strong induction on `w.length`!
    suffices ∀ L, ∀ u : List (Fin k), u.length = L →
        ∀ z ∈ cyclicSet h.a, u.foldl f z ∈ cyclicSet h.a →
        u.foldl f z ≠ (h.a^[wordACount h u]) z →
        ∃ (steps : List (Option (Fin k))) (x y : Fin n),
          IsExcursion h steps x y ∧ steps.length ≤ u.length ∧ (h.a^[stepsACount steps]) x ≠ y from
      this w.length w rfl z0 hz0C (hC z0 hz0C) hz0ne
    intro L
    induction L using Nat.strong_induction_on with
    | ind L ih =>
      intro u hlen z hzC huC hune
      have hL_pos : 1 ≤ L := by
        by_contra h0; have hnil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; exact hune rfl
      have hex_ret : ∃ i, 1 ≤ i ∧ i ≤ L ∧ (u.take i).foldl f z ∈ cyclicSet h.a :=
        ⟨L, hL_pos, le_rfl, by rw [List.take_of_length_le (by omega)]; exact huC⟩
      let i0 := Nat.find hex_ret
      obtain ⟨hi0_1, hi0_le, hi0_C⟩ := Nat.find_spec hex_ret
      let u1 := u.take i0
      let u2 := u.drop i0
      let z1 := u1.foldl f z
      by_cases h1eq : z1 = (h.a^[wordACount h u1]) z
      · -- The phase deviation happens in `u2`!
        have hu_split : u = u1 ++ u2 := (List.take_append_drop i0 u).symm
        have hac_split : wordACount h u = wordACount h u1 + wordACount h u2 := by
          conv_lhs => rw [hu_split]
          unfold wordACount; rw [List.countP_append]
        have hfold_split : u.foldl f z = u2.foldl f z1 := by
          conv_lhs => rw [hu_split]; rw [List.foldl_append]
        have h2ne : u2.foldl f z1 ≠ (h.a^[wordACount h u2]) z1 := by
          rw [← hfold_split, h1eq, ← Function.iterate_add_apply, Nat.add_comm, ← hac_split]
          exact hune
        obtain ⟨steps, x, y, hex, hslen, hne⟩ :=
          ih u2.length (by simp [u2]; omega) u2 rfl z1 hi0_C (hfold_split ▸ huC) h2ne
        exact ⟨steps, x, y, hex, hslen.trans (by simp [u2]), hne⟩
      · -- The phase deviation happens in `u1`: filter ineffective merge letters from `u1` to get an excursion!
        have hfilter : ∀ (v : List (Fin k)) (q : Fin n),
            ∃ steps : List (Option (Fin k)),
              steps.length ≤ v.length ∧
              stepsACount steps = wordACount h v ∧
              (stepsWord h steps).foldl f q = v.foldl f q ∧
              (∀ j, 1 ≤ j → j < steps.length →
                ∃ t, 1 ≤ t ∧ t < v.length ∧ ((stepsWord h steps).take j).foldl f q = (v.take t).foldl f q) ∧
              (∀ j (hj : j < steps.length),
                match steps[j] with
                | none => True
                | some idx => IsSimpleIdempotent (fun s => f s idx) ∧
                    f (((stepsWord h steps).take j).foldl f q) idx ≠ ((stepsWord h steps).take j).foldl f q) := by
          intro v; induction v using List.reverseRecOn with
          | nil => intro q; exact ⟨[], le_rfl, by simp [stepsACount, wordACount], rfl, fun _ _ h2 => by simp at h2, fun _ hj => by simp at hj⟩
          | append_singleton v x ihv =>
            intro q; obtain ⟨steps, hslen, hac, hfold, hinter, heff⟩ := ihv q
            by_cases hxa : ∀ s, f s x = h.a s
            · refine ⟨steps ++ [none], by simp; omega,
                by unfold stepsACount wordACount at hac ⊢; rw [List.countP_append, List.countP_append]; simp [hxa, hac],
                by simp [List.foldl_append, hfold, stepToLetter, h.ha, hxa], ?_, ?_⟩
              · intro j hj1 hjlt
                by_cases hlt : j < steps.length
                · have htake : (stepsWord h (steps ++ [none])).take j = (stepsWord h steps).take j := by
                    rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                  rw [htake]; obtain ⟨t, ht1, htlt, htEq⟩ := hinter j hj1 hlt
                  exact ⟨t, ht1, by simp; omega, by rw [List.take_append_of_le_length (by omega)]; exact htEq⟩
                · have hjEq : j = steps.length := by simp at hjlt; omega
                  subst hjEq; have htake : (stepsWord h (steps ++ [none])).take steps.length = stepsWord h steps := by simp
                  rw [htake, hfold]
                  exact ⟨v.length, by omega, by simp, by simp⟩
              · intro j hj
                by_cases hlt : j < steps.length
                · rw [List.getElem_append_left hlt]
                  have htake : (stepsWord h (steps ++ [none])).take j = (stepsWord h steps).take j := by
                    rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                  rw [htake]; exact heff j hlt
                · have hjEq : j = steps.length := by simp at hj; omega
                  subst hjEq; simp
            · have hsimp := (h.hletters x).resolve_left hxa
              by_cases heffx : f (v.foldl f q) x = v.foldl f q
              · refine ⟨steps, by simp; omega,
                  by unfold wordACount at hac ⊢; rw [List.countP_append]; simp [hxa, hac],
                  by simp [List.foldl_append, heffx, hfold], ?_, heff⟩
                intro j hj1 hjlt; obtain ⟨t, ht1, htlt, htEq⟩ := hinter j hj1 hjlt
                exact ⟨t, ht1, by simp; omega, by rw [List.take_append_of_le_length (by omega)]; exact htEq⟩
              · refine ⟨steps ++ [some x], by simp; omega,
                  by unfold stepsACount wordACount at hac ⊢; rw [List.countP_append, List.countP_append]; simp [hxa, hac],
                  by simp [List.foldl_append, hfold, stepToLetter], ?_, ?_⟩
                · intro j hj1 hjlt
                  by_cases hlt : j < steps.length
                  · have htake : (stepsWord h (steps ++ [some x])).take j = (stepsWord h steps).take j := by
                      rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                    rw [htake]; obtain ⟨t, ht1, htlt, htEq⟩ := hinter j hj1 hlt
                    exact ⟨t, ht1, by simp; omega, by rw [List.take_append_of_le_length (by omega)]; exact htEq⟩
                  · have hjEq : j = steps.length := by simp at hjlt; omega
                    subst hjEq; have htake : (stepsWord h (steps ++ [some x])).take steps.length = stepsWord h steps := by simp
                    rw [htake, hfold]
                    exact ⟨v.length, by omega, by simp, by simp⟩
                · intro j hj
                  by_cases hlt : j < steps.length
                  · rw [List.getElem_append_left hlt]
                    have htake : (stepsWord h (steps ++ [some x])).take j = (stepsWord h steps).take j := by
                      rw [stepsWord_append, List.take_append_of_le_length (by simp; omega)]
                    rw [htake]; exact heff j hlt
                  · have hjEq : j = steps.length := by simp at hj; omega
                    subst hjEq
                    have hget : (steps ++ [some x])[steps.length]'(by simp) = some x := by simp
                    have htake : (stepsWord h (steps ++ [some x])).take steps.length = stepsWord h steps := by
                      simp
                    rw [hget, htake, hfold]; exact ⟨hsimp, heffx⟩
        obtain ⟨steps1, hslen1, hac1, hfold1, hinter1, heff1⟩ := hfilter u1 z
        have hne_nil : steps1 ≠ [] := by
          intro hnil; subst hnil
          simp only [stepsACount, List.countP_nil] at hac1
          simp only [stepsWord, List.map_nil, List.foldl_nil] at hfold1
          exact h1eq (by rw [← hac1, Function.iterate_zero, id_eq]; exact hfold1.symm)
        have hex1 : IsExcursion h steps1 z z1 := by
          refine ⟨hne_nil, hzC, hi0_C, hfold1, ?_, heff1⟩
          intro j hj1 hjlt
          obtain ⟨t, ht1, htlt, htEq⟩ := hinter1 j hj1 hjlt
          rw [htEq]
          have htlt' : t < i0 := by simp [u1] at htlt; omega
          have htake : u1.take t = u.take t := by
            simp [u1, List.take_take, Nat.min_eq_left (by omega : t ≤ i0)]
          rw [htake]
          have hnot := Nat.find_min hex_ret htlt'
          push_neg at hnot
          exact hnot ht1 (by omega)
        refine ⟨steps1, z, z1, hex1, hslen1.trans (by simp [u1]), ?_⟩
        rw [hac1]; exact Ne.symm h1eq

end SingleCycleGcd

/-! ### Part 3: Sharp Chain Family Proving Tightness of `K = h + ℓ + 1` (Proposition 1(3)) -/

section SharpChain

variable (m h : ℕ)

/-- Distinguished transformation `a` of the sharp chain family on `m + h` states:
    - `0 .. m - 1`: `m`-cycle `i ↦ (i + 1) % m`
    - `m`: `z_1 ↦ 0`
    - `m + j` (`1 ≤ j < h`): `z_{j+1} ↦ z_j` (i.e. `x ↦ x - 1`). -/
def sharpA (hm : 2 ≤ m) (hh : 2 ≤ h) : Fin (m + h) → Fin (m + h) := fun x =>
  if hx : x.1 < m then ⟨(x.1 + 1) % m, by have := Nat.mod_lt (x.1 + 1) (by omega : 0 < m); omega⟩
  else if x.1 = m then ⟨0, by omega⟩
  else ⟨x.1 - 1, by omega⟩

/-- The entry state on the cycle `(-h) mod m`. -/
def sharpEntry (hm : 2 ≤ m) (hh : 2 ≤ h) : Fin (m + h) :=
  ⟨(m - h % m) % m, by have := Nat.mod_lt (m - h % m) (by omega : 0 < m); omega⟩

/-- The bottom of the transient chain `z_1` (index `m`). -/
def sharpZ1 (hm : 2 ≤ m) (hh : 2 ≤ h) : Fin (m + h) := ⟨m, by omega⟩

/-- The top of the transient chain `z_h` (index `m + h - 1`). -/
def sharpZh (hm : 2 ≤ m) (hh : 2 ≤ h) : Fin (m + h) := ⟨m + h - 1, by omega⟩

/-- Three-letter automaton `sharpChain m h`:
    - letter `0`: `sharpA m h`
    - letter `1`: `b = e_{((-h) mod m) → z_h}`
    - letter `2`: `c = e_{z_1 → z_h}`. -/
def sharpChain (hm : 2 ≤ m) (hh : 2 ≤ h) : Fin (m + h) → Fin 3 → Fin (m + h) := fun s x =>
  match x with
  | 0 => sharpA m h hm hh s
  | 1 => simpleIdemp (sharpEntry m h hm hh) (sharpZh m h hm hh) s
  | 2 => simpleIdemp (sharpZ1 m h hm hh) (sharpZh m h hm hh) s

def sharpChain_genMap (hm : 2 ≤ m) (hh : 2 ≤ h) :
    GenMapSimpleIdemp (sharpChain m h hm hh) where
  a := sharpA m h hm hh
  aIdx := 0
  ha _ := rfl
  hletters x := by
    fin_cases x
    · left; intro s; rfl
    · right
      refine ⟨sharpEntry m h hm hh, sharpZh m h hm hh, ?_, by simp [sharpChain, simpleIdemp],
        fun z hz => by simp [sharpChain, simpleIdemp, hz]⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only [sharpEntry, sharpZh] at hv
      have := Nat.mod_lt (m - h % m) (by omega : 0 < m)
      omega
    · right
      refine ⟨sharpZ1 m h hm hh, sharpZh m h hm hh, ?_, by simp [sharpChain, simpleIdemp],
        fun z hz => by simp [sharpChain, simpleIdemp, hz]⟩
      intro heq
      have hv := congrArg Fin.val heq
      simp only [sharpZ1, sharpZh] at hv
      omega

/-- Exact characterization of `cyclicSet (sharpA m h)`: `{x | x.1 < m}`. -/
lemma sharpA_cyclicSet (hm : 2 ≤ m) (hh : 2 ≤ h) :
    cyclicSet (sharpA m h hm hh) = Finset.univ.filter (fun x : Fin (m + h) => x.1 < m) := by
  have hcyc_step : ∀ (x : Fin (m + h)), x.1 < m → ((sharpA m h hm hh) x).1 = (x.1 + 1) % m := by
    intro x hx; simp [sharpA, hx]
  have hcyc_iter : ∀ (t : ℕ) (x : Fin (m + h)), x.1 < m →
      (((sharpA m h hm hh)^[t]) x).1 = (x.1 + t) % m := by
    intro t; induction t with
    | zero => intro x hx; simp [Nat.mod_eq_of_lt hx]
    | succ t ih =>
      intro x hx
      rw [Function.iterate_succ_apply']
      have hlt : (((sharpA m h hm hh)^[t]) x).1 < m := by
        rw [ih x hx]; exact Nat.mod_lt _ (by omega)
      rw [hcyc_step _ hlt, ih x hx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have htrans_iter : ∀ (t : ℕ) (x : Fin (m + h)), m ≤ x.1 → t ≤ x.1 - m →
      (((sharpA m h hm hh)^[t]) x).1 = x.1 - t := by
    intro t; induction t with
    | zero => intro x _ _; simp
    | succ t ih =>
      intro x hx ht
      rw [Function.iterate_succ_apply']
      have hcur : (((sharpA m h hm hh)^[t]) x).1 = x.1 - t := ih x hx (by omega)
      have hgt : m < (((sharpA m h hm hh)^[t]) x).1 := by omega
      dsimp only [sharpA]
      rw [dif_neg (by omega), if_neg (by omega)]
      dsimp only; omega
  have hto_cyc : ∀ (x : Fin (m + h)), (((sharpA m h hm hh)^[h]) x).1 < m := by
    intro x
    by_cases hx : x.1 < m
    · rw [hcyc_iter h x hx]; exact Nat.mod_lt _ (by omega)
    · have hle : x.1 - m + 1 ≤ h := by omega
      have h1 : (((sharpA m h hm hh)^[x.1 - m]) x).1 = m := by
        rw [htrans_iter (x.1 - m) x (by omega) le_rfl]; omega
      have h2 : (((sharpA m h hm hh)^[x.1 - m + 1]) x).1 = 0 := by
        rw [Function.iterate_succ_apply']
        dsimp only [sharpA]; rw [dif_neg (by omega), if_pos h1]
      have hEq : (h - (x.1 - m + 1)) + (x.1 - m + 1) = h := by omega
      have hiter : ((sharpA m h hm hh)^[h]) x =
          ((sharpA m h hm hh)^[(h - (x.1 - m + 1)) + (x.1 - m + 1)]) x :=
        congrArg (fun k => ((sharpA m h hm hh)^[k]) x) hEq.symm
      rw [hiter, Function.iterate_add_apply, hcyc_iter _ _ (by omega)]
      exact Nat.mod_lt _ (by omega)
  ext y
  simp only [cyclicSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  constructor
  · rintro ⟨x, rfl⟩
    rw [Function.iterate_add_apply, hcyc_iter m _ (hto_cyc x)]
    exact Nat.mod_lt _ (by omega)
  · intro hy
    -- Preimage of `y` under `a^[m + h]` on the `m`-cycle
    let x : Fin (m + h) := ⟨(y.1 + m * (m + h) - (m + h)) % m, by
      have := Nat.mod_lt (y.1 + m * (m + h) - (m + h)) (by omega : 0 < m); omega⟩
    refine ⟨x, Fin.ext ?_⟩
    rw [hcyc_iter (m + h) x (Nat.mod_lt _ (by omega))]
    have hsub : m + h ≤ y.1 + m * (m + h) := by nlinarith
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show y.1 + m * (m + h) - (m + h) + (m + h) = y.1 + m * (m + h) by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

/-- Exact transient depth of every state in `sharpChain m h`: `0` on `C` and `x.1 - m + 1` on the chain. -/
lemma sharpA_transDepth (hm : 2 ≤ m) (hh : 2 ≤ h) (x : Fin (m + h)) :
    transDepth (sharpA m h hm hh) x = if x.1 < m then 0 else x.1 - m + 1 := by
  have hC := sharpA_cyclicSet m h hm hh
  have htrans_iter : ∀ (t : ℕ) (z : Fin (m + h)), m ≤ z.1 → t ≤ z.1 - m →
      (((sharpA m h hm hh)^[t]) z).1 = z.1 - t := by
    intro t; induction t with
    | zero => intro z _ _; simp
    | succ t ih =>
      intro z hz ht
      rw [Function.iterate_succ_apply']
      have hcur := ih z hz (by omega)
      dsimp only [sharpA]
      rw [dif_neg (by omega), if_neg (by omega)]
      dsimp only; omega
  split_ifs with hx
  · exact (transDepth_eq_zero_iff _ x).mpr (by rw [hC]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  · apply le_antisymm
    · apply Nat.find_min'
      rw [hC, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : (((sharpA m h hm hh)^[x.1 - m]) x).1 = m := by
        rw [htrans_iter (x.1 - m) x (by omega) le_rfl]; omega
      rw [Function.iterate_succ_apply']
      simp [sharpA, h1]; omega
    · by_contra hlt
      have hmem := a_iter_transDepth_mem (sharpA m h hm hh) x
      rw [hC, Finset.mem_filter] at hmem
      have h1 := htrans_iter (transDepth (sharpA m h hm hh) x) x (by omega) (by omega)
      omega

/-- **Proposition 1(3) (Tightness of `K = h + ℓ + 1`):**
    For every `m ≥ 2`, `h ≥ 2` with `¬ (m ∣ h - 1)`:
    - `transHeight = h` and `horizon = 2 * h + 1`;
    - the explicit word `[1] ++ a^{h-1} ++ [2] ++ a^h` of length `2 * h + 1` maps `C` into `C`
      with image size `< m`;
    - every word `w` with `C · w ⊆ C` and `|C · w| < m` has length at least `2 * h + 1`. -/
theorem sharpChain_tight (hm : 2 ≤ m) (hh : 2 ≤ h) (hndvd : ¬ (m ∣ h - 1)) :
    let aut := sharpChain m h hm hh
    let gmap := sharpChain_genMap m h hm hh
    transHeight gmap.a = h ∧
    horizon gmap = 2 * h + 1 ∧
    (∃ w : List (Fin 3), w.length = 2 * h + 1 ∧
      (∀ z ∈ cyclicSet gmap.a, w.foldl aut z ∈ cyclicSet gmap.a) ∧
      ((cyclicSet gmap.a).image fun z => w.foldl aut z).card < m) ∧
    (∀ w : List (Fin 3),
      (∀ z ∈ cyclicSet gmap.a, w.foldl aut z ∈ cyclicSet gmap.a) →
      ((cyclicSet gmap.a).image fun z => w.foldl aut z).card < m →
      2 * h + 1 ≤ w.length) := by
  classical
  set aut := sharpChain m h hm hh
  set gmap := sharpChain_genMap m h hm hh
  have hC := sharpA_cyclicSet m h hm hh
  have hC_card : (cyclicSet gmap.a).card = m := by
    change (cyclicSet (sharpA m h hm hh)).card = m
    rw [hC]
    let emb : Fin m → Fin (m + h) := fun i => ⟨i.1, by omega⟩
    have hbij : (Finset.univ.filter fun x : Fin (m + h) => x.1 < m) =
        (Finset.univ : Finset (Fin m)).image emb := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, emb]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨i, hi⟩ => by rw [← hi]; exact i.2⟩
    have hinj : Function.Injective emb := fun a b hab => Fin.ext (Fin.mk.inj hab)
    rw [hbij, Finset.card_image_of_injective _ hinj]
    simp
  have hht : transHeight gmap.a = h := by
    apply le_antisymm
    · exact (transHeight_le_transient gmap.a).trans (by rw [hC_card]; omega)
    · have hle := transDepth_le_transHeight (sharpA m h hm hh) (sharpZh m h hm hh)
      rw [sharpA_transDepth m h hm hh] at hle
      have hval : (sharpZh m h hm hh).1 = m + h - 1 := rfl
      have hcond : ¬ (sharpZh m h hm hh).1 < m := by rw [hval]; omega
      rw [if_neg hcond, hval] at hle
      change transHeight (sharpA m h hm hh) ≥ h
      omega
  have hhor : horizon gmap = 2 * h + 1 := by
    unfold horizon; rw [hC_card, hht]; omega
  -- Helper: action of `a^t` on the cycle and on the chain
  have hcyc_iter : ∀ (t : ℕ) (x : Fin (m + h)), x.1 < m →
      (((sharpA m h hm hh)^[t]) x).1 = (x.1 + t) % m := by
    intro t; induction t with
    | zero => intro x hx; simp [Nat.mod_eq_of_lt hx]
    | succ t ih =>
      intro x hx; rw [Function.iterate_succ_apply']
      have hlt : (((sharpA m h hm hh)^[t]) x).1 < m := by rw [ih x hx]; exact Nat.mod_lt _ (by omega)
      dsimp only [sharpA]; rw [dif_pos hlt]; dsimp only
      rw [ih x hx, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have htrans_iter : ∀ (t : ℕ) (x : Fin (m + h)), m ≤ x.1 → t ≤ x.1 - m →
      (((sharpA m h hm hh)^[t]) x).1 = x.1 - t := by
    intro t; induction t with
    | zero => intro x _ _; simp
    | succ t ih =>
      intro x hx ht; rw [Function.iterate_succ_apply']
      have hcur := ih x hx (by omega)
      dsimp only [sharpA]; rw [dif_neg (by omega), if_neg (by omega)]; dsimp only; omega
  have hrep0 : ∀ (r : ℕ) (s : Fin (m + h)),
      (List.replicate r (0 : Fin 3)).foldl aut s = ((sharpA m h hm hh)^[r]) s := by
    intro r; induction r with
    | zero => intro s; rfl
    | succ r ihr => intro s; rw [List.replicate_succ, List.foldl_cons, ihr, Function.iterate_succ_apply]; rfl
  refine ⟨hht, hhor, ?_, ?_⟩
  · -- Witness word `w := [1] ++ a^{h-1} ++ [2] ++ a^h` of length `2 * h + 1`
    let w : List (Fin 3) := [1] ++ List.replicate (h - 1) 0 ++ [2] ++ List.replicate h 0
    have hw_len : w.length = 2 * h + 1 := by simp [w]; omega
    -- Action of `w` on `sharpEntry`: `entry --1--> z_h --a^{h-1}--> z_1 --2--> z_h --a^h--> 0`!
    have hzh_to_z1 : ((sharpA m h hm hh)^[h - 1]) (sharpZh m h hm hh) = sharpZ1 m h hm hh := by
      ext; rw [htrans_iter (h - 1) (sharpZh m h hm hh) (by simp [sharpZh]; omega) (by simp [sharpZh]; omega)]
      simp [sharpZh, sharpZ1]; omega
    have hzh_to_0 : ((sharpA m h hm hh)^[h]) (sharpZh m h hm hh) = ⟨0, by omega⟩ := by
      have hEq : (h - 1) + 1 = h := by omega
      have hiter : ((sharpA m h hm hh)^[h]) (sharpZh m h hm hh) =
          ((sharpA m h hm hh)^[(h - 1) + 1]) (sharpZh m h hm hh) :=
        congrArg (fun k => ((sharpA m h hm hh)^[k]) (sharpZh m h hm hh)) hEq.symm
      rw [hiter, Function.iterate_succ_apply', hzh_to_z1]
      ext; simp [sharpA, sharpZ1]
    have hw_entry : w.foldl aut (sharpEntry m h hm hh) = ⟨0, by omega⟩ := by
      simp only [w, List.foldl_append, List.foldl_cons, List.foldl_nil, hrep0]
      change ((sharpA m h hm hh)^[h]) (simpleIdemp (sharpZ1 m h hm hh) (sharpZh m h hm hh)
        (((sharpA m h hm hh)^[h - 1]) (simpleIdemp (sharpEntry m h hm hh) (sharpZh m h hm hh)
          (sharpEntry m h hm hh)))) = _
      simp only [simpleIdemp, ↓reduceIte, hzh_to_z1, hzh_to_0]
    -- Action of `w` on any `z ∈ C`, `z ≠ sharpEntry`: `z` stays in `C` and follows `a^{2h - 1}`!
    have hC_gmap : cyclicSet gmap.a = Finset.univ.filter (fun x : Fin (m + h) => x.1 < m) := hC
    have hw_other : ∀ z ∈ cyclicSet gmap.a, z ≠ sharpEntry m h hm hh →
        w.foldl aut z = ((sharpA m h hm hh)^[2 * h - 1]) z := by
      intro z hzC hzne
      rw [hC_gmap, Finset.mem_filter] at hzC
      simp only [w, List.foldl_append, List.foldl_cons, List.foldl_nil, hrep0]
      change ((sharpA m h hm hh)^[h]) (simpleIdemp (sharpZ1 m h hm hh) (sharpZh m h hm hh)
        (((sharpA m h hm hh)^[h - 1]) (simpleIdemp (sharpEntry m h hm hh) (sharpZh m h hm hh) z))) = _
      simp only [simpleIdemp, hzne, ↓reduceIte]
      have hz1 : (((sharpA m h hm hh)^[h - 1]) z).1 < m := by
        rw [hcyc_iter (h - 1) z hzC.2]; exact Nat.mod_lt _ (by omega)
      have hne_z1 : ((sharpA m h hm hh)^[h - 1]) z ≠ sharpZ1 m h hm hh := by
        intro hEq; have := congrArg Fin.val hEq; simp [sharpZ1] at this; omega
      simp only [hne_z1, ↓reduceIte]
      rw [← Function.iterate_add_apply, show h + (h - 1) = 2 * h - 1 by omega]
    -- Check `((sharpA m h hm hh)^[2 * h - 1]) sharpEntry ≠ 0` (since `¬ m ∣ h - 1`!), so it is missed!
    have hmiss_val : (((sharpA m h hm hh)^[2 * h - 1]) (sharpEntry m h hm hh)).1 ≠ 0 := by
      rw [hcyc_iter (2 * h - 1) (sharpEntry m h hm hh) (Nat.mod_lt _ (by omega))]
      intro h0
      apply hndvd
      -- `((m - h % m) % m + (2 * h - 1)) % m = 0` implies `m ∣ (h - 1)`!
      have hmod : ((m - h % m) % m + (2 * h - 1)) % m = (h - 1) % m := by
        have hlt := Nat.mod_lt h (by omega : 0 < m)
        have hdiv := Nat.div_add_mod h m
        have h1 : (m - h % m) + (2 * h - 1) = m * (1 + h / m) + (h - 1) := by
          have : m * (1 + h / m) = m + m * (h / m) := by ring
          omega
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, Nat.mul_add_mod]
      change ((m - h % m) % m + (2 * h - 1)) % m = 0 at h0
      rw [hmod] at h0
      exact Nat.dvd_of_mod_eq_zero h0
    refine ⟨w, hw_len, fun z hzC => ?_, ?_⟩
    · by_cases hze : z = sharpEntry m h hm hh
      · rw [hze, hw_entry, hC_gmap, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
      · rw [hw_other z hzC hze]; exact a_iter_mem_cyclicSet gmap.a hzC _
    · -- `((sharpA)^[2h-1]) sharpEntry` is in `C` but NOT in `C.image (w.foldl aut)`!
      have he_lt : (sharpEntry m h hm hh).1 < m := Nat.mod_lt _ (by omega)
      have hmiss : ((sharpA m h hm hh)^[2 * h - 1]) (sharpEntry m h hm hh) ∉
          (cyclicSet gmap.a).image (fun z => w.foldl aut z) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨z, hzC, hzEq⟩
        by_cases hze : z = sharpEntry m h hm hh
        · rw [hze, hw_entry] at hzEq
          exact hmiss_val (congrArg Fin.val hzEq.symm)
        · rw [hw_other z hzC hze] at hzEq
          have h1 := congrArg ((pInv gmap.a)^[2 * h - 1]) hzEq
          have heC : sharpEntry m h hm hh ∈ cyclicSet gmap.a := by
            rw [hC_gmap, Finset.mem_filter]; exact ⟨Finset.mem_univ _, he_lt⟩
          change ((pInv gmap.a)^[2 * h - 1]) ((gmap.a^[2 * h - 1]) z) =
              ((pInv gmap.a)^[2 * h - 1]) ((gmap.a^[2 * h - 1]) (sharpEntry m h hm hh)) at h1
          rw [pInv_iter_a_iter gmap.a hzC, pInv_iter_a_iter gmap.a heC] at h1
          exact hze h1
      have hsub : (cyclicSet gmap.a).image (fun z => w.foldl aut z) ⊂ cyclicSet gmap.a := by
        rw [ssubset_iff_subset_ne]
        refine ⟨fun q hq => ?_, fun hEq => hmiss (hEq.symm ▸ a_iter_mem_cyclicSet gmap.a
          (by rw [hC_gmap, Finset.mem_filter]; exact ⟨Finset.mem_univ _, he_lt⟩) _)⟩
        rcases Finset.mem_image.mp hq with ⟨z, hzC, rfl⟩
        by_cases hze : z = sharpEntry m h hm hh
        · rw [hze, hw_entry, hC_gmap, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp only; omega⟩
        · rw [hw_other z hzC hze]; exact a_iter_mem_cyclicSet gmap.a hzC _
      have := Finset.card_lt_card hsub
      rw [hC_card] at this
      exact this
  · -- Lower bound: ANY word `w` with `C · w ⊆ C` and `|C · w| < m` has `w.length ≥ 2 * h + 1`!
    intro w hC_in hcard
    have hC_gmap : cyclicSet gmap.a = Finset.univ.filter (fun x : Fin (m + h) => x.1 < m) := hC
    -- Define scalar phase `phi(s) : ℕ`: `s.1` if `s.1 < m`, else `(m - (s.1 - m + 1) % m) % m`!
    let phi : Fin (m + h) → ℕ := fun s =>
      if s.1 < m then s.1 else (m - (s.1 - m + 1) % m) % m
    -- Check: `a` shifts `phi` by `+1 mod m`, and `b` (letter `1`) PRESERVES `phi`!
    have hphi_a : ∀ s : Fin (m + h), phi (aut s 0) = (phi s + 1) % m := by
      intro s
      simp only [aut, sharpChain, sharpA, phi]
      by_cases hs : s.1 < m
      · simp only [hs, ↓reduceDIte, ↓reduceIte, Nat.mod_lt _ (by omega : 0 < m)]
      · by_cases hsm : s.1 = m
        · simp only [hsm, lt_self_iff_false, ↓reduceDIte, ↓reduceIte, Nat.sub_self, zero_add]
          rw [if_pos (by omega : 0 < m), Nat.mod_eq_of_lt (by omega : 1 < m),
            Nat.mod_eq_of_lt (by omega : m - 1 < m), show m - 1 + 1 = m by omega, Nat.mod_self]
        · have hs_gt : m < s.1 := by omega
          simp only [hs, ↓reduceDIte, hsm, ↓reduceIte, show ¬ (s.1 - 1 < m) by omega]
          -- `((m - (s.1 - m + 1) % m) % m + 1) % m = (m - (s.1 - 1 - m + 1) % m) % m`
          set d := s.1 - m
          have hd : 1 ≤ d := by omega
          have hEq1 : s.1 - 1 - m + 1 = d := by omega
          have hEq2 : s.1 - m + 1 = d + 1 := by omega
          rw [hEq1, hEq2]
          by_cases hd0 : (d + 1) % m = 0
          · have hdm : d % m = m - 1 := by
              have := Nat.mod_lt d (by omega : 0 < m)
              by_contra hne
              have : (d + 1) % m = d % m + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega)]
              omega
            rw [hd0, hdm, Nat.sub_zero, Nat.mod_self, zero_add,
              Nat.mod_eq_of_lt (by omega : 1 < m),
              show m - (m - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega : 1 < m)]
          · have hd_lt : d % m + 1 < m := by
              have h1 := Nat.mod_lt d (by omega : 0 < m)
              by_contra hge
              have hEq : d % m + 1 = m := by omega
              have : (d + 1) % m = 0 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), hEq, Nat.mod_self]
              exact hd0 this
            have hd1 : (d + 1) % m = d % m + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt hd_lt]
            rw [hd1]
            rw [Nat.mod_eq_of_lt (by omega : m - (d % m + 1) < m)]
            by_cases hdm0 : d % m = 0
            · rw [hdm0, zero_add, show m - 1 + 1 = m by omega, Nat.sub_zero, Nat.mod_self]
            · rw [show m - (d % m + 1) + 1 = m - d % m by omega]
    have hphi_b : ∀ s : Fin (m + h), phi (aut s 1) = phi s := by
      intro s
      simp only [aut, sharpChain, simpleIdemp]
      split_ifs with hs
      · subst hs
        simp only [phi, sharpEntry, sharpZh, Nat.mod_lt _ (by omega : 0 < m), ↓reduceIte,
          show ¬ (m + h - 1 < m) by omega]
        rw [show m + h - 1 - m + 1 = h by omega]
      · rfl
    -- Step 1: some `x0 ∈ C` must undergo an effective `c`-step (at some index `t < w.length`,
    -- `w[t] = 2` and `(w.take t).foldl aut x0 = sharpZ1`)!
    have hex_c : ∃ x0 ∈ cyclicSet gmap.a, ∃ t : Fin w.length,
        w[t.1] = 2 ∧ (w.take t.1).foldl aut x0 = sharpZ1 m h hm hh := by
      by_contra hno_c
      push_neg at hno_c
      -- If no `x ∈ C` ever hits `sharpZ1` on a `2`-step, then `phi ((w.take j).foldl aut x) = (x.1 + aCount) % m` for all `j`!
      have hphi_pres : ∀ x ∈ cyclicSet gmap.a, ∀ j ≤ w.length,
          phi ((w.take j).foldl aut x) = (x.1 + (w.take j).countP (· == 0)) % m := by
        intro x hxC j
        induction j with
        | zero =>
          intro _; rw [hC_gmap, Finset.mem_filter] at hxC
          simp [phi, hxC.2, Nat.mod_eq_of_lt hxC.2]
        | succ j ih =>
          intro hj
          have hj_lt : j < w.length := by omega
          rw [List.take_succ_eq_append_getElem hj_lt, List.foldl_append, List.foldl_cons,
            List.foldl_nil, List.countP_append, List.countP_singleton]
          have hih := ih (by omega)
          have hwj_cases : w[j] = 0 ∨ w[j] = 1 ∨ w[j] = 2 := by
            have := w[j].2; rcases w[j] with ⟨v, hv⟩; interval_cases v <;> simp
          rcases hwj_cases with hwj | hwj | hwj
          · rw [hwj]; simp only [beq_self_eq_true, ↓reduceIte, hphi_a, hih]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          · rw [hwj]; simp only [show ((1 : Fin 3) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
              add_zero, hphi_b, hih]
          · rw [hwj]; simp only [show ((2 : Fin 3) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
              add_zero]
            have hne_z1 : (w.take j).foldl aut x ≠ sharpZ1 m h hm hh :=
              hno_c x hxC ⟨j, hj_lt⟩ hwj
            have hfix : aut ((w.take j).foldl aut x) 2 = (w.take j).foldl aut x := by
              simp [aut, sharpChain, simpleIdemp, hne_z1]
            rw [hfix, hih]
      -- Hence `w.foldl aut` is injective on `C` (since `phi s = s.1` on `C`!), contradicting `|C · w| < m`!
      have hinj : Set.InjOn (fun x => w.foldl aut x) (cyclicSet gmap.a) := by
        intro x hx y hy hxy
        have hpx := hphi_pres x hx w.length le_rfl
        have hpy := hphi_pres y hy w.length le_rfl
        simp only [List.take_length] at hpx hpy
        dsimp only at hxy
        rw [hxy] at hpx
        have hmod : (x.1 + w.countP (· == 0)) % m = (y.1 + w.countP (· == 0)) % m := hpx.symm.trans hpy
        rw [Finset.mem_coe, hC_gmap, Finset.mem_filter] at hx hy
        have hZ : ((x.1 : ℤ) - (y.1 : ℤ)) % (m : ℤ) = 0 := by
          have h1 : ((x.1 + w.countP (· == 0) : ℕ) : ℤ) % (m : ℤ) =
              ((y.1 + w.countP (· == 0) : ℕ) : ℤ) % (m : ℤ) := by exact_mod_cast hmod
          have h2 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h1
          have h3 : ((x.1 + w.countP (· == 0) : ℕ) : ℤ) - ((y.1 + w.countP (· == 0) : ℕ) : ℤ) =
              (x.1 : ℤ) - (y.1 : ℤ) := by push_cast; ring
          rwa [h3] at h2
        obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hZ
        have hc0 : c = 0 := by nlinarith [hx.2, hy.2]
        have hEq : x.1 = y.1 := by rw [hc0, mul_zero] at hc; omega
        exact Fin.ext hEq
      rw [Finset.card_image_of_injOn hinj, hC_card] at hcard
      omega
    obtain ⟨x0, hx0C, ⟨t, ht_lt⟩, hwt, hzt⟩ := hex_c
    -- Step 2: `t ≥ h`! (Track `d_i := transDepth ((w.take i).foldl aut x0)`:
    -- at `i = 0`, `d_0 = 0`; at `i = t`, `d_t = 1`; whenever `d_i = 0`, `d_{i+1}` can only become `0` or `h`!
    -- Specifically, find the LAST `i0 < t` with `d_{i0} = 0`: then `d_{i0 + 1} = h`, and each step `i → i + 1`
    -- decreases `transDepth` by at most `1`, so `t - (i0 + 1) ≥ h - 1`, hence `t ≥ h`!)
    have htd_gmap : ∀ s, transDepth gmap.a s = if s.1 < m then 0 else s.1 - m + 1 :=
      sharpA_transDepth m h hm hh
    have hdepth_step : ∀ (s : Fin (m + h)) (a : Fin 3),
        transDepth gmap.a s ≤ transDepth gmap.a (aut s a) + 1 ∧
        (transDepth gmap.a s = 0 → transDepth gmap.a (aut s a) = 0 ∨ transDepth gmap.a (aut s a) = h) := by
      intro s a
      rw [htd_gmap s, htd_gmap (aut s a)]
      have ha_cases : a = 0 ∨ a = 1 ∨ a = 2 := by
        rcases a with ⟨v, hv⟩; interval_cases v <;> simp
      rcases ha_cases with rfl | rfl | rfl
      · -- `a = 0` (`sharpA`)
        simp only [aut, sharpChain, sharpA]
        by_cases hs : s.1 < m
        · simp [hs, Nat.mod_lt _ (by omega : 0 < m)]
        · by_cases hsm : s.1 = m
          · simp [hs, hsm, show 0 < m by omega]
          · simp [hs, hsm, show ¬ (s.1 - 1 < m) by omega]; omega
      · -- `a = 1` (`b`)
        by_cases h1 : s = sharpEntry m h hm hh
        · subst h1
          have hb : aut (sharpEntry m h hm hh) 1 = sharpZh m h hm hh := by
            simp [aut, sharpChain, simpleIdemp]
          rw [hb]
          have he_lt : (sharpEntry m h hm hh).1 < m := Nat.mod_lt _ (by omega)
          have hzh_val : (sharpZh m h hm hh).1 = m + h - 1 := rfl
          rw [if_pos he_lt, hzh_val, if_neg (by omega)]
          omega
        · have hb : aut s 1 = s := by simp [aut, sharpChain, simpleIdemp, h1]
          rw [hb]; omega
      · -- `a = 2` (`c`)
        by_cases h1 : s = sharpZ1 m h hm hh
        · subst h1
          have hc : aut (sharpZ1 m h hm hh) 2 = sharpZh m h hm hh := by
            simp [aut, sharpChain, simpleIdemp]
          rw [hc]
          have hz1_val : (sharpZ1 m h hm hh).1 = m := rfl
          have hzh_val : (sharpZh m h hm hh).1 = m + h - 1 := rfl
          rw [hz1_val, hzh_val, if_neg (by omega), if_neg (by omega)]
          omega
        · have hc : aut s 2 = s := by simp [aut, sharpChain, simpleIdemp, h1]
          rw [hc]; omega
    -- General depth-drop lemma: for any `q`, `u`, `transDepth q ≤ transDepth (u.foldl aut q) + u.length`
    have hdepth_fold : ∀ (u : List (Fin 3)) (q : Fin (m + h)),
        transDepth gmap.a q ≤ transDepth gmap.a (u.foldl aut q) + u.length := by
      intro u; induction u with
      | nil => intro q; simp
      | cons a u ih =>
        intro q
        rw [List.foldl_cons, List.length_cons]
        have h1 := (hdepth_step q a).1
        have h2 := ih (aut q a)
        omega
    -- After position `t`: `aut sharpZ1 2 = sharpZh` (depth `h`), and at the end depth is `0`, so `w.length - (t + 1) ≥ h`!
    have hafter : h ≤ w.length - (t + 1) := by
      have hsplit : w = w.take (t + 1) ++ w.drop (t + 1) := (List.take_append_drop (t + 1) w).symm
      have hmid : (w.take (t + 1)).foldl aut x0 = sharpZh m h hm hh := by
        rw [List.take_succ_eq_append_getElem ht_lt, List.foldl_append, List.foldl_cons,
          List.foldl_nil, hzt, hwt]
        simp [aut, sharpChain, simpleIdemp]
      have hend : (w.drop (t + 1)).foldl aut (sharpZh m h hm hh) = w.foldl aut x0 := by
        rw [← hmid, ← List.foldl_append, ← hsplit]
      have hd_end : transDepth gmap.a (w.foldl aut x0) = 0 :=
        (transDepth_eq_zero_iff _ _).mpr (hC_in x0 hx0C)
      have hd_zh : transDepth gmap.a (sharpZh m h hm hh) = h := by
        rw [htd_gmap]; simp [sharpZh, show ¬ (m + h - 1 < m) by omega]; omega
      have hdrop := hdepth_fold (w.drop (t + 1)) (sharpZh m h hm hh)
      rw [hend, hd_end, hd_zh, List.length_drop] at hdrop
      omega
    -- Before position `t`: find the largest `i0 ≤ t` with `transDepth ((w.take i0).foldl aut x0) = 0`!
    have hbefore : h ≤ t := by
      let zeroIdxs : Finset (Fin (t + 1)) :=
        Finset.univ.filter fun i => transDepth gmap.a ((w.take i.1).foldl aut x0) = 0
      have h0_mem : (⟨0, Nat.zero_lt_succ t⟩ : Fin (t + 1)) ∈ zeroIdxs := by
        simp [zeroIdxs, (transDepth_eq_zero_iff _ _).mpr hx0C]
      let i0 := zeroIdxs.max' ⟨⟨0, Nat.zero_lt_succ t⟩, h0_mem⟩
      have hi0_zero : transDepth gmap.a ((w.take i0.1).foldl aut x0) = 0 :=
        (Finset.mem_filter.mp (Finset.max'_mem zeroIdxs _)).2
      have hzt_depth : transDepth gmap.a ((w.take t).foldl aut x0) = 1 := by
        rw [hzt, htd_gmap]; simp [sharpZ1]
      have hi0_lt : i0.1 < t := by
        have hle : i0.1 ≤ t := by omega
        by_contra hge
        have hEq : i0.1 = t := by omega
        rw [hEq, hzt_depth] at hi0_zero
        omega
      -- At `i0.1 + 1`, depth is nonzero (by maximality of `i0`), so it MUST be `h`!
      have hi1_ne0 : transDepth gmap.a ((w.take (i0.1 + 1)).foldl aut x0) ≠ 0 := by
        intro hz
        have hmem : (⟨i0.1 + 1, by omega⟩ : Fin (t + 1)) ∈ zeroIdxs :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
        have hle := Finset.le_max' zeroIdxs _ hmem
        change i0.1 + 1 ≤ i0.1 at hle
        omega
      have hi1_h : transDepth gmap.a ((w.take (i0.1 + 1)).foldl aut x0) = h := by
        rw [List.take_succ_eq_append_getElem (by omega : i0.1 < w.length),
          List.foldl_append, List.foldl_cons, List.foldl_nil] at hi1_ne0 ⊢
        exact ((hdepth_step _ _).2 hi0_zero).resolve_left hi1_ne0
      -- Apply `hdepth_fold` to the segment `(w.take t).drop (i0.1 + 1)` of length `t - (i0.1 + 1)`!
      let seg := (w.take t).drop (i0.1 + 1)
      have hseg_fold : seg.foldl aut ((w.take (i0.1 + 1)).foldl aut x0) = (w.take t).foldl aut x0 := by
        rw [← List.foldl_append]
        congr 1
        have h1 : w.take (i0.1 + 1) = (w.take t).take (i0.1 + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [h1, List.take_append_drop]
      have hdrop := hdepth_fold seg ((w.take (i0.1 + 1)).foldl aut x0)
      rw [hseg_fold, hi1_h, hzt_depth] at hdrop
      simp only [seg, List.length_drop, List.length_take] at hdrop
      omega
    omega

end SharpChain

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.SingleCycle
