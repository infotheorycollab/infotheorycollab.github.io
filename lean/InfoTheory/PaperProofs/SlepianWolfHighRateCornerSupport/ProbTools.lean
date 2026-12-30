import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.CornerBase
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Combinatorial and Probabilistic Primitives

Reusable finite lemmas supporting Theorems 1–6:
- `exists_proper_coloring_of_maxDeg`: greedy `(Δ + 1)`-coloring of finite graphs.
- `exists_balanced_refinement`: splitting color classes into balanced sub-bins.
- `exists_expurgated_subcode`: worst-half expurgation (average to maximal error).
- `exists_large_good_bin`: extracting a large bin with bounded conditional error from a type class.
- `exists_pair_le_plotkin`: Plotkin pairwise-distance averaging over a code.
- `hoeffding_bernoulli_prod`: finite Hoeffding tail bound for independent `{0, 1}` variables.
- `hypergeom_l1_tail_le`: Chebyshev `L¹`-concentration for sampling without replacement.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

/-! ### 1. Greedy graph coloring -/

/-- Any finite graph on `S` with maximum degree `< C` (`0 < C`) admits a proper `C`-coloring. -/
theorem exists_proper_coloring_of_maxDeg {V : Type*} [DecidableEq V]
    (S : Finset V) (adj : V → V → Prop) [DecidableRel adj] (C : ℕ) (hC : 0 < C)
    (hdeg : ∀ v ∈ S, (S.filter (fun u => adj v u)).card < C)
    (hsym : ∀ u v, adj u v → adj v u) (hirr : ∀ v, ¬ adj v v) :
    ∃ col : V → Fin C, ∀ u ∈ S, ∀ v ∈ S, adj u v → col u ≠ col v := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hC⟩, fun u hu => absurd hu (Finset.notMem_empty u)⟩
  | @insert a T ha ih =>
    have hdegT : ∀ v ∈ T, (T.filter (fun u => adj v u)).card < C := fun v hv =>
      lt_of_le_of_lt
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a T)))
        (hdeg v (Finset.mem_insert_of_mem hv))
    obtain ⟨colT, hcolT⟩ := ih hdegT
    let used : Finset (Fin C) := (T.filter (fun u => adj a u)).image colT
    have hcard : used.card < Fintype.card (Fin C) := by
      calc used.card ≤ (T.filter (fun u => adj a u)).card := Finset.card_image_le
        _ ≤ ((insert a T).filter (fun u => adj a u)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a T))
        _ < C := hdeg a (Finset.mem_insert_self a T)
        _ = Fintype.card (Fin C) := by simp
    have hex : ∃ c : Fin C, c ∉ used := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ ⊆ used := fun c _ => hall c
      have := Finset.card_le_card hsub
      rw [Finset.card_univ] at this
      omega
    obtain ⟨c, hc⟩ := hex
    refine ⟨fun v => if v = a then c else colT v, ?_⟩
    intro u hu v hv hadj
    rcases Finset.mem_insert.mp hu with rfl | huT <;> rcases Finset.mem_insert.mp hv with rfl | hvT
    · exact absurd hadj (hirr _)
    · simp only [↓reduceIte, show v ≠ u from fun h => ha (h ▸ hvT)]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvT, hadj⟩, heq.symm⟩)
    · simp only [↓reduceIte, show u ≠ v from fun h => ha (h ▸ huT)]
      intro heq
      exact hc (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨huT, hsym u v hadj⟩, heq⟩)
    · simp only [show u ≠ a from fun h => ha (h ▸ huT),
        show v ≠ a from fun h => ha (h ▸ hvT), ↓reduceIte]
      exact hcolT u huT v hvT hadj

/-! ### 2. Bin balancing -/

/-- Splitting `C₁` color classes on `S` into sub-bins of size `≤ 2 * |S| / B + 1`
    using at most `B` bins whenever `2 * C₁ ≤ B`. -/
theorem exists_balanced_refinement {V : Type*} [DecidableEq V]
    (S : Finset V) {C₁ B : ℕ} (hC₁ : 0 < C₁) (hB : 2 * C₁ ≤ B)
    (col : V → Fin C₁) :
    let Smax := 2 * S.card / B + 1
    ∃ bin : V → Fin B,
      (∀ u ∈ S, ∀ v ∈ S, bin u = bin v → col u = col v) ∧
      (∀ b : Fin B, (S.filter (fun u => bin u = b)).card ≤ Smax) := by
  intro Smax
  have hSmax_pos : 0 < Smax := Nat.succ_pos _
  have hB_pos : 0 < B := by omega
  -- For each color `c : Fin C₁`, partition `class_c = S.filter (col · = c)` into chunks of size `Smax`.
  let cls : Fin C₁ → Finset V := fun c => S.filter (fun u => col u = c)
  let chunks : Fin C₁ → ℕ := fun c => (cls c).card / Smax + 1
  have hsum_chunks : ∑ c : Fin C₁, chunks c ≤ B := by
    have hsum_cls : ∑ c : Fin C₁, (cls c).card = S.card := by
      have h1 := Finset.card_biUnion (s := (Finset.univ : Finset (Fin C₁)))
        (t := cls) (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun u hu1 hu2 =>
          hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2))
      rw [← h1]
      congr 1; ext u; simp [cls]
    have hdiv_sum : ∑ c : Fin C₁, (cls c).card / Smax ≤ S.card / Smax := by
      have hmul : (∑ c : Fin C₁, (cls c).card / Smax) * Smax ≤ S.card := by
        rw [Finset.sum_mul, ← hsum_cls]
        exact Finset.sum_le_sum fun c _ => Nat.div_mul_le_self _ _
      exact (Nat.le_div_iff_mul_le hSmax_pos).mpr hmul
    have hhalf : S.card / Smax ≤ B / 2 := by
      by_cases h0 : S.card = 0
      · simp [h0]
      · have hgt : 2 * S.card < B * Smax := by
          have := Nat.lt_mul_div_succ (2 * S.card) hB_pos
          dsimp [Smax]; linarith
        have hlt : S.card < (B / 2 + 1) * Smax := by
          have : B ≤ 2 * (B / 2 + 1) := by omega
          have : B * Smax ≤ 2 * (B / 2 + 1) * Smax := Nat.mul_le_mul_right Smax this
          linarith
        have := (Nat.div_lt_iff_lt_mul hSmax_pos).mpr hlt
        omega
    calc ∑ c : Fin C₁, chunks c
        = (∑ c : Fin C₁, (cls c).card / Smax) + C₁ := by
          simp [chunks, Finset.sum_add_distrib]
      _ ≤ S.card / Smax + C₁ := Nat.add_le_add_right hdiv_sum C₁
      _ ≤ B / 2 + C₁ := Nat.add_le_add_right hhalf C₁
      _ ≤ B := by omega
  -- Prefix offsets for each color class
  let offset : Fin C₁ → ℕ := fun c =>
    ∑ c' ∈ Finset.univ.filter (fun x : Fin C₁ => x.val < c.val), chunks c'
  -- Index each element `u ∈ cls c` by a bijection `idx c : cls c ≃ Fin (cls c).card`
  let idx : ∀ c : Fin C₁, {u // u ∈ cls c} ≃ Fin (cls c).card := fun c =>
    (cls c).equivFin
  let rawBin : V → ℕ := fun u =>
    if hu : u ∈ S then
      let c := col u
      have huc : u ∈ cls c := Finset.mem_filter.mpr ⟨hu, rfl⟩
      offset c + (idx c ⟨u, huc⟩).val / Smax
    else 0
  have hraw_lt : ∀ u : V, rawBin u < B := by
    intro u
    dsimp only [rawBin]
    split_ifs with hu
    · set c := col u
      have huc : u ∈ cls c := Finset.mem_filter.mpr ⟨hu, rfl⟩
      have hq : (idx c ⟨u, huc⟩).val / Smax < chunks c := by
        dsimp only [chunks]
        have hlt : (idx c ⟨u, huc⟩).val < (cls c).card := (idx c ⟨u, huc⟩).isLt
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le)
      have hsub : insert c (Finset.univ.filter (fun x : Fin C₁ => x.val < c.val)) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hnotmem : c ∉ Finset.univ.filter (fun x : Fin C₁ => x.val < c.val) := by simp
      have hle : offset c + chunks c ≤ ∑ c' : Fin C₁, chunks c' := by
        rw [add_comm, ← Finset.sum_insert hnotmem]
        exact Finset.sum_le_sum_of_subset hsub
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq _) (le_trans hle hsum_chunks)
    · exact hB_pos
  refine ⟨fun u => ⟨rawBin u, hraw_lt u⟩, ?_, ?_⟩
  · intro u hu v hv heq
    have hval : rawBin u = rawBin v := congrArg Fin.val heq
    dsimp only [rawBin] at hval
    rw [dif_pos hu, dif_pos hv] at hval
    -- If `col u < col v`, then `offset (col u) + chunks (col u) ≤ offset (col v)`, contradiction.
    by_contra hne
    have hlt_imp : ∀ a b : Fin C₁, a.val < b.val → offset a + chunks a ≤ offset b := by
      intro a b hab
      have hnotmem : a ∉ Finset.univ.filter (fun x : Fin C₁ => x.val < a.val) := by simp
      rw [add_comm, ← Finset.sum_insert hnotmem]
      refine Finset.sum_le_sum_of_subset ?_
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx').2 hab⟩
    have hqu : (idx (col u) ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩).val / Smax < chunks (col u) :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (idx (col u) _).isLt.le)
    have hqv : (idx (col v) ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩).val / Smax < chunks (col v) :=
      Nat.lt_succ_of_le (Nat.div_le_div_right (idx (col v) _).isLt.le)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hlt_imp (col u) (col v) hlt
      exact absurd hval (ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left hqu _) (le_trans this (Nat.le_add_right _ _))))
    · have := hlt_imp (col v) (col u) hgt
      exact absurd hval (ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hqv _) (le_trans this (Nat.le_add_right _ _))))
  · intro b
    set F := S.filter (fun u => (⟨rawBin u, hraw_lt u⟩ : Fin B) = b)
    by_cases hF : F.Nonempty
    · obtain ⟨u₀, hu₀⟩ := hF
      have hu₀S : u₀ ∈ S := (Finset.mem_filter.mp hu₀).1
      set c := col u₀
      have hsame_c : ∀ u ∈ F, col u = c := fun u hu => by
        have hbin : (⟨rawBin u, hraw_lt u⟩ : Fin B) = ⟨rawBin u₀, hraw_lt u₀⟩ :=
          (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hu₀).2.symm
        have hval : rawBin u = rawBin u₀ := congrArg Fin.val hbin
        dsimp only [rawBin] at hval
        rw [dif_pos (Finset.mem_filter.mp hu).1, dif_pos hu₀S] at hval
        by_contra hne
        have hlt_imp : ∀ a d : Fin C₁, a.val < d.val → offset a + chunks a ≤ offset d := by
          intro a d had
          have hnotmem : a ∉ Finset.univ.filter (fun x : Fin C₁ => x.val < a.val) := by simp
          rw [add_comm, ← Finset.sum_insert hnotmem]
          refine Finset.sum_le_sum_of_subset fun x hx => ?_
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, had⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx').2 had⟩
        have hq1 : (idx (col u) ⟨u, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩⟩).val /
            Smax < chunks (col u) := Nat.lt_succ_of_le (Nat.div_le_div_right (idx (col u) _).isLt.le)
        have hq2 : (idx c ⟨u₀, Finset.mem_filter.mpr ⟨hu₀S, rfl⟩⟩).val / Smax < chunks c :=
          Nat.lt_succ_of_le (Nat.div_le_div_right (idx c _).isLt.le)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hlt_imp (col u) c hlt
          exact absurd hval (ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left hq1 _) (le_trans this (Nat.le_add_right _ _))))
        · have := hlt_imp c (col u) hgt
          exact absurd hval (ne_of_gt (lt_of_lt_of_le (Nat.add_lt_add_left hq2 _) (le_trans this (Nat.le_add_right _ _))))
      -- Map `F` injectively into `Fin Smax` via `u ↦ (idx c u).val % Smax`
      have hcard_le : F.card ≤ (Finset.univ : Finset (Fin Smax)).card := by
        refine Finset.card_le_card_of_injOn
          (fun u => if h : u ∈ cls c then ⟨(idx c ⟨u, h⟩).val % Smax, Nat.mod_lt _ hSmax_pos⟩
            else ⟨0, hSmax_pos⟩)
          (fun _ _ => Finset.mem_univ _) ?_
        intro u hu v hv heq
        have huc : u ∈ cls c := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, hsame_c u hu⟩
        have hvc : v ∈ cls c := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, hsame_c v hv⟩
        simp only [huc, hvc, ↓reduceDIte, Fin.mk.injEq] at heq
        have hbin : rawBin u = rawBin v :=
          congrArg Fin.val ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        dsimp only [rawBin] at hbin
        rw [dif_pos (Finset.mem_filter.mp hu).1, dif_pos (Finset.mem_filter.mp hv).1] at hbin
        have hdiv : (idx c ⟨u, huc⟩).val / Smax = (idx c ⟨v, hvc⟩).val / Smax := by
          have hc1 : col u = c := hsame_c u hu
          have hc2 : col v = c := hsame_c v hv
          have h1 : offset (col u) = offset c := congrArg offset hc1
          have h2 : offset (col v) = offset c := congrArg offset hc2
          have hidx_eq : ∀ {c₁ c₂ : Fin C₁} (heq : c₁ = c₂) {w : V} (hw₁ : w ∈ cls c₁) (hw₂ : w ∈ cls c₂),
              (idx c₁ ⟨w, hw₁⟩).val = (idx c₂ ⟨w, hw₂⟩).val := fun heq _ _ _ => by subst heq; rfl
          rw [h1, h2, hidx_eq hc1 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, rfl⟩) huc,
              hidx_eq hc2 (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, rfl⟩) hvc] at hbin
          exact Nat.add_left_cancel hbin
        have hval_eq : (idx c ⟨u, huc⟩).val = (idx c ⟨v, hvc⟩).val := by
          have h1 := Nat.div_add_mod (idx c ⟨u, huc⟩).val Smax
          have h2 := Nat.div_add_mod (idx c ⟨v, hvc⟩).val Smax
          rw [← h1, ← h2, hdiv, heq]
        have hinj := (idx c).injective (Fin.ext hval_eq)
        exact congrArg Subtype.val hinj
      simpa using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      simp [hF]

/-! ### 3. Worst-half expurgation -/

/-- Retaining codewords with error `≤ 2 * avg` keeps at least `(M + 1) / 2` codewords. -/
theorem exists_expurgated_subcode {α : Type*} [DecidableEq α]
    (S : Finset α) (err : α → ℝ) (herr : ∀ a ∈ S, 0 ≤ err a) (hS : S.Nonempty) :
    let avg := (∑ a ∈ S, err a) / (S.card : ℝ)
    ∃ S' : Finset α, S' ⊆ S ∧ S.card ≤ 2 * S'.card ∧ ∀ a ∈ S', err a ≤ 2 * avg := by
  intro avg
  let S' := S.filter (fun a => err a ≤ 2 * avg)
  let Bad := S.filter (fun a => ¬ (err a ≤ 2 * avg))
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have havg_nn : 0 ≤ avg := div_nonneg (Finset.sum_nonneg herr) hSpos.le
  refine ⟨S', Finset.filter_subset _ _, ?_, fun a ha => (Finset.mem_filter.mp ha).2⟩
  have hpart : S'.card + Bad.card = S.card := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun a => err a ≤ 2 * avg) (fun _ => (1 : ℕ))
    simpa [S', Bad] using h
  by_cases hBad : Bad.card = 0
  · omega
  · have hBad_pos : (0 : ℝ) < (Bad.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hBad)
    have hsum_bad : (Bad.card : ℝ) * (2 * avg) < ∑ a ∈ Bad, err a := by
      have h1 : ∑ _a ∈ Bad, (2 * avg) < ∑ a ∈ Bad, err a :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hBad))
          (fun a ha => not_le.mp (Finset.mem_filter.mp ha).2)
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hsum_le : ∑ a ∈ Bad, err a ≤ (S.card : ℝ) * avg := by
      have h1 : ∑ a ∈ Bad, err a ≤ ∑ a ∈ S, err a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a ha _ => herr a ha)
      have h2 : (S.card : ℝ) * avg = ∑ a ∈ S, err a := mul_div_cancel₀ _ hSpos.ne'
      linarith
    have hlt_real : (Bad.card : ℝ) * (2 * avg) < (S.card : ℝ) * avg := lt_of_lt_of_le hsum_bad hsum_le
    have havg_pos : 0 < avg := by
      by_contra hle; push Not at hle
      have h0 : avg = 0 := le_antisymm hle havg_nn
      rw [h0] at hlt_real; linarith
    have h2bad : 2 * Bad.card < S.card := by
      have : (2 * Bad.card : ℝ) < (S.card : ℝ) := by nlinarith
      exact_mod_cast this
    omega

/-! ### 4. Type-class bin extraction -/

/-- If `2 * M₁ * (Mmin - 1) ≤ |T|`, some bin `B_i = {x ∈ T : f x = i}` has size `≥ Mmin`
    and conditional error at most twice the average error on `T`. -/
theorem exists_large_good_bin {α : Type*} [DecidableEq α]
    (T : Finset α) (M₁ Mmin : ℕ) (hT : T.Nonempty) (hMmin : 1 ≤ Mmin)
    (f : α → Fin M₁) (err : α → ℝ) (herr : ∀ x ∈ T, 0 ≤ err x)
    (hsize : 2 * M₁ * (Mmin - 1) ≤ T.card) :
    ∃ i : Fin M₁,
      let B := T.filter (fun x => f x = i)
      Mmin ≤ B.card ∧
      (∑ x ∈ B, err x) / (B.card : ℝ) ≤ 2 * (∑ x ∈ T, err x) / (T.card : ℝ) := by
  let bin : Fin M₁ → Finset α := fun i => T.filter (fun x => f x = i)
  let Big : Finset (Fin M₁) := Finset.univ.filter (fun i => Mmin ≤ (bin i).card)
  let Small : Finset (Fin M₁) := Finset.univ.filter (fun i => ¬ (Mmin ≤ (bin i).card))
  have hsum_all : ∑ i : Fin M₁, (bin i).card = T.card := by
    have h1 := Finset.card_biUnion (s := (Finset.univ : Finset (Fin M₁))) (t := bin)
      (fun i _ j _ hne => Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
    rw [← h1]; congr 1; ext x; simp [bin]
  have hsmall_le : ∑ i ∈ Small, (bin i).card ≤ M₁ * (Mmin - 1) := by
    calc ∑ i ∈ Small, (bin i).card
        ≤ ∑ _i ∈ Small, (Mmin - 1) := Finset.sum_le_sum fun i hi => by
            have := not_le.mp (Finset.mem_filter.mp hi).2; omega
      _ = Small.card * (Mmin - 1) := by simp
      _ ≤ M₁ * (Mmin - 1) := Nat.mul_le_mul_right _ (by
            calc Small.card ≤ (Finset.univ : Finset (Fin M₁)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = M₁ := by simp)
  have hbig_ge : T.card ≤ 2 * ∑ i ∈ Big, (bin i).card := by
    have hsplit : ∑ i ∈ Big, (bin i).card + ∑ i ∈ Small, (bin i).card = T.card := by
      rw [Finset.sum_filter_add_sum_filter_not, hsum_all]
    have h2 : 2 * ∑ i ∈ Small, (bin i).card ≤ 2 * M₁ * (Mmin - 1) := by
      calc 2 * ∑ i ∈ Small, (bin i).card ≤ 2 * (M₁ * (Mmin - 1)) := Nat.mul_le_mul_left 2 hsmall_le
        _ = 2 * M₁ * (Mmin - 1) := by ring
    omega
  have hBig_ne : Big.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hbig_ge
    have := hT.card_pos; omega
  have hsum_err_big : ∑ i ∈ Big, ∑ x ∈ bin i, err x ≤ ∑ x ∈ T, err x := by
    have h1 : ∑ i : Fin M₁, ∑ x ∈ bin i, err x = ∑ x ∈ T, err x := by
      rw [← Finset.sum_biUnion (fun i _ j _ hne => Finset.disjoint_left.mpr fun x hx1 hx2 =>
        hne ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))]
      congr 1; ext x; simp [bin]
    rw [← h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun i =>
      Finset.sum_nonneg fun x hx => herr x (Finset.mem_filter.mp hx).1
  -- By averaging over `Big`, some `i ∈ Big` has `∑_{B_i} err ≤ (2 * ∑_T err / |T|) * |B_i|`
  set thr := 2 * (∑ x ∈ T, err x) / (T.card : ℝ)
  have hTpos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hex : ∃ i ∈ Big, ∑ x ∈ bin i, err x ≤ thr * ((bin i).card : ℝ) := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hBig_ne hall
    rw [← Finset.mul_sum] at hlt
    have hbig_real : (T.card : ℝ) ≤ 2 * ∑ i ∈ Big, ((bin i).card : ℝ) := by
      have : ((T.card : ℕ) : ℝ) ≤ ((2 * ∑ i ∈ Big, (bin i).card : ℕ) : ℝ) := by exact_mod_cast hbig_ge
      simpa [Nat.cast_sum] using this
    have hthr_nn : 0 ≤ ∑ x ∈ T, err x := Finset.sum_nonneg herr
    have hge : ∑ x ∈ T, err x ≤ thr * ∑ i ∈ Big, ((bin i).card : ℝ) := by
      dsimp only [thr]
      rw [div_mul_eq_mul_div, le_div_iff₀ hTpos]
      nlinarith
    linarith
  obtain ⟨i, hiBig, hiErr⟩ := hex
  have hiCard : Mmin ≤ (bin i).card := (Finset.mem_filter.mp hiBig).2
  have hiPos : (0 : ℝ) < ((bin i).card : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨i, hiCard, ?_⟩
  exact (div_le_iff₀ hiPos).mpr hiErr

/-! ### 5. Plotkin pairwise-distance averaging -/

/-- Column empirical distribution of a nonempty code `S ⊆ X^n` at coordinate `j`. -/
noncomputable def colDist {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (S : Finset (Fin n → X)) (hS : S.Nonempty) (j : Fin n) : ProbDist X where
  pmf := fun a => ((S.filter (fun x => x j = a)).card : ℝ) / (S.card : ℝ)
  nonneg := fun a => by positivity
  sum_one := by
    rw [← Finset.sum_div]
    have hsum : ∑ a : X, (S.filter (fun x => x j = a)).card = S.card := by
      have h1 := Finset.card_biUnion (s := (Finset.univ : Finset X))
        (t := fun a => S.filter (fun x => x j = a))
        (fun a _ b _ hne => Finset.disjoint_left.mpr fun x hx1 hx2 => by
          have h1 := (Finset.mem_filter.mp hx1).2
          have h2 := (Finset.mem_filter.mp hx2).2
          exact hne (h1.symm.trans h2))
      rw [← h1]; congr 1; ext x; simp
    have hcast : ∑ a : X, ((S.filter (fun x => x j = a)).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hsum
    rw [hcast]
    exact div_self (Nat.cast_ne_zero.mpr hS.card_pos.ne')

/-- Plotkin averaging: in any code `S ⊆ X^n` with `|S| ≥ 2`, some distinct pair `(x, x')`
    has pairwise distance at most `(|S|/(|S|-1)) * ∑_j ∑_{a,b} λ_j(a) λ_j(b) d(a,b)`. -/
theorem exists_pair_le_plotkin {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
    (S : Finset (Fin n → X)) (hS2 : 2 ≤ S.card) (d : X → X → ℝ) (hdiag : ∀ a, d a a = 0) :
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    ∃ x ∈ S, ∃ x' ∈ S, x ≠ x' ∧
      ∑ j : Fin n, d (x j) (x' j) ≤
        ((S.card : ℝ) / ((S.card : ℝ) - 1)) *
          ∑ j : Fin n, ∑ a : X, ∑ b : X,
            (colDist S hS j).pmf a * (colDist S hS j).pmf b * d a b := by
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hS1pos : (0 : ℝ) < (S.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS2
    linarith
  -- Identity: `∑_{x ∈ S} ∑_{x' ∈ S} ∑_j d(x_j, x'_j) = |S|^2 * ∑_j f(colDist_j)`
  have htot : ∑ x ∈ S, ∑ x' ∈ S, ∑ j : Fin n, d (x j) (x' j) =
      (S.card : ℝ) ^ 2 * ∑ j : Fin n, ∑ a : X, ∑ b : X,
        (colDist S hS j).pmf a * (colDist S hS j).pmf b * d a b := by
    have hswap : ∑ x ∈ S, ∑ x' ∈ S, ∑ j : Fin n, d (x j) (x' j) =
        ∑ j : Fin n, ∑ x ∈ S, ∑ x' ∈ S, d (x j) (x' j) := by
      calc ∑ x ∈ S, ∑ x' ∈ S, ∑ j : Fin n, d (x j) (x' j)
          = ∑ x ∈ S, ∑ j : Fin n, ∑ x' ∈ S, d (x j) (x' j) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ j : Fin n, ∑ x ∈ S, ∑ x' ∈ S, d (x j) (x' j) := Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hinner : ∑ x ∈ S, ∑ x' ∈ S, d (x j) (x' j) =
        ∑ a : X, ∑ b : X,
          ((S.filter (fun x => x j = a)).card : ℝ) * ((S.filter (fun x => x j = b)).card : ℝ) * d a b := by
      have h1 : ∀ f : X → ℝ, ∑ x ∈ S, f (x j) = ∑ a : X, ((S.filter (fun x => x j = a)).card : ℝ) * f a := by
        intro f
        have hbi := Finset.sum_biUnion (s := (Finset.univ : Finset X))
          (t := fun a => S.filter (fun x => x j = a)) (f := fun x => f (x j))
          (fun a _ b _ hne => Finset.disjoint_left.mpr fun x hx1 hx2 => by
            have h1 := (Finset.mem_filter.mp hx1).2
            have h2 := (Finset.mem_filter.mp hx2).2
            exact hne (h1.symm.trans h2))
        have hun : Finset.univ.biUnion (fun a => S.filter (fun x => x j = a)) = S := by
          ext x; simp
        calc ∑ x ∈ S, f (x j)
            = ∑ x ∈ Finset.univ.biUnion (fun a => S.filter (fun x => x j = a)), f (x j) := by rw [hun]
          _ = ∑ a : X, ∑ x ∈ S.filter (fun x => x j = a), f (x j) := hbi
          _ = ∑ a : X, ((S.filter (fun x => x j = a)).card : ℝ) * f a := by
              refine Finset.sum_congr rfl fun a _ => ?_
              have hconst : ∑ x ∈ S.filter (fun x => x j = a), f (x j) =
                  ∑ _x ∈ S.filter (fun x => x j = a), f a :=
                Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
              rw [hconst, Finset.sum_const, nsmul_eq_mul]
      calc ∑ x ∈ S, ∑ x' ∈ S, d (x j) (x' j)
          = ∑ x ∈ S, ∑ b : X, ((S.filter (fun x' => x' j = b)).card : ℝ) * d (x j) b :=
            Finset.sum_congr rfl fun x _ => h1 (fun b => d (x j) b)
        _ = ∑ a : X, ((S.filter (fun x => x j = a)).card : ℝ) *
              ∑ b : X, ((S.filter (fun x' => x' j = b)).card : ℝ) * d a b :=
            h1 (fun a => ∑ b : X, ((S.filter (fun x' => x' j = b)).card : ℝ) * d a b)
        _ = ∑ a : X, ∑ b : X,
              ((S.filter (fun x => x j = a)).card : ℝ) * ((S.filter (fun x => x j = b)).card : ℝ) * d a b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold colDist; dsimp only
    field_simp [hSpos.ne']
  -- Diagonal terms are 0, so sum over `S.offDiag` equals total sum
  have hoff : ∑ p ∈ S.offDiag, ∑ j : Fin n, d (p.1 j) (p.2 j) =
      ∑ x ∈ S, ∑ x' ∈ S, ∑ j : Fin n, d (x j) (x' j) := by
    rw [← Finset.sum_product' (s := S) (t := S)]
    have hsplit : S ×ˢ S = S.offDiag ∪ S.diag := by
      ext ⟨x, y⟩; simp only [Finset.mem_product, Finset.mem_union, Finset.mem_offDiag, Finset.mem_diag]
      by_cases h : x = y <;> simp [h]
    have hdisj : Disjoint S.offDiag S.diag := Finset.disjoint_left.mpr fun p h1 h2 =>
      (Finset.mem_offDiag.mp h1).2.2 (Finset.mem_diag.mp h2).2
    rw [hsplit, Finset.sum_union hdisj]
    have hdiag0 : ∑ p ∈ S.diag, ∑ j : Fin n, d (p.1 j) (p.2 j) = 0 :=
      Finset.sum_eq_zero fun p hp => Finset.sum_eq_zero fun j _ => by
        have hpeq : p.1 = p.2 := (Finset.mem_diag.mp hp).2
        rw [hpeq, hdiag]
    rw [hdiag0, add_zero]
  have hoff_card : (S.offDiag.card : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1) := by
    have h1 : S.offDiag.card + S.card = S.card * S.card := by
      have hcard := Finset.offDiag_card (s := S)
      have : S.card ≤ S.card * S.card := Nat.le_mul_self S.card
      omega
    have h2 : (S.offDiag.card : ℝ) + (S.card : ℝ) = (S.card : ℝ) * (S.card : ℝ) := by
      exact_mod_cast h1
    linarith
  have hoff_ne : S.offDiag.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty, Nat.cast_zero] at hoff_card
    nlinarith
  set rhs := ((S.card : ℝ) / ((S.card : ℝ) - 1)) *
    ∑ j : Fin n, ∑ a : X, ∑ b : X,
      (colDist S hS j).pmf a * (colDist S hS j).pmf b * d a b
  have hex : ∃ p ∈ S.offDiag, ∑ j : Fin n, d (p.1 j) (p.2 j) ≤ rhs := by
    by_contra hall; push Not at hall
    have hlt := Finset.sum_lt_sum_of_nonempty hoff_ne hall
    simp only [Finset.sum_const, nsmul_eq_mul] at hlt
    rw [hoff_card, hoff, htot] at hlt
    have hrhs_eq : (S.card : ℝ) * ((S.card : ℝ) - 1) * rhs =
        (S.card : ℝ) ^ 2 * ∑ j : Fin n, ∑ a : X, ∑ b : X,
          (colDist S hS j).pmf a * (colDist S hS j).pmf b * d a b := by
      dsimp only [rhs]; field_simp [hS1pos.ne']
    linarith
  obtain ⟨⟨x, x'⟩, hmem, hle⟩ := hex
  rcases Finset.mem_offDiag.mp hmem with ⟨hx, hx', hne⟩
  exact ⟨x, hx, x', hx', hne, hle⟩

/-! ### 6. Finite Hoeffding's inequality for independent `{0, 1}` variables -/

/-- Hoeffding's MGF lemma for a single Bernoulli random variable `p ∈ [0, 1]`:
    `(1 - p) e^{-t p} + p e^{t(1 - p)} ≤ e^{t^2 / 8}`. -/
lemma hoeffding_mgf_bernoulli {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  by_cases hp : p = 0
  · subst hp; simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
  by_cases hp' : p = 1
  · subst hp'; simp [Real.one_le_exp (by positivity : (0 : ℝ) ≤ t ^ 2 / 8)]
  have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp')
  -- Define `g(x) = x^2 / 8 - log((1 - p) e^{-x p} + p e^{x(1 - p)})`.
  -- Show `g(0) = 0`, `g'(0) = 0`, and `g''(x) ≥ 0` on `ℝ`, hence `g(t) ≥ 0`.
  let h : ℝ → ℝ := fun x => (1 - p) + p * Real.exp x
  have hh_pos : ∀ x, 0 < h x := fun x => by
    dsimp only [h]; positivity
  let φ : ℝ → ℝ := fun x => -x * p + Real.log (h x)
  have hφ_eq : ∀ x, Real.exp (φ x) = (1 - p) * Real.exp (-x * p) + p * Real.exp (x * (1 - p)) := by
    intro x
    dsimp only [φ, h]
    rw [Real.exp_add, Real.exp_log (hh_pos x), mul_add, mul_comm (Real.exp (-x * p)) (1 - p),
      ← mul_assoc, mul_comm (Real.exp (-x * p)) p, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hφ0 : φ 0 = 0 := by simp [φ, h]
  let φ' : ℝ → ℝ := fun x => -p + p * Real.exp x / h x
  have hderiv1 : ∀ x, HasDerivAt φ (φ' x) x := fun x => by
    have h1 : HasDerivAt (fun x => -x * p) (-p) x := by
      have := (hasDerivAt_id x).neg.mul_const p
      simpa using this
    have h2 : HasDerivAt h (p * Real.exp x) x := by
      have := (hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_exp x).const_mul p)
      convert this using 1; ring
    have h3 : HasDerivAt (fun x => Real.log (h x)) (p * Real.exp x / h x) x :=
      h2.log (hh_pos x).ne'
    exact h1.add h3
  have hφ'0 : φ' 0 = 0 := by
    simp [φ', h]
  let φ'' : ℝ → ℝ := fun x => (1 - p) * (p * Real.exp x) / (h x) ^ 2
  have hderiv2 : ∀ x, HasDerivAt φ' (φ'' x) x := fun x => by
    have hnum : HasDerivAt (fun x => p * Real.exp x) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hden : HasDerivAt h (p * Real.exp x) x := by
      have := (hasDerivAt_const x (1 - p)).add ((Real.hasDerivAt_exp x).const_mul p)
      convert this using 1; ring
    have hdiv := hnum.div hden (hh_pos x).ne'
    have hadd := (hasDerivAt_const x (-p)).add hdiv
    convert hadd using 1
    dsimp only [φ'', h]; ring
  have hφ''_le : ∀ x, φ'' x ≤ 1 / 4 := fun x => by
    dsimp only [φ'', h]
    rw [div_le_iff₀ (sq_pos_of_pos (hh_pos x))]
    nlinarith [sq_nonneg ((1 - p) - p * Real.exp x)]
  -- `g'(x) = x / 4 - φ'(x)` has `g'(0) = 0` and `g''(x) = 1/4 - φ''(x) ≥ 0`
  let g : ℝ → ℝ := fun x => x ^ 2 / 8 - φ x
  let g' : ℝ → ℝ := fun x => x / 4 - φ' x
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (x / 4) x := by
      have := (hasDerivAt_pow 2 x).div_const (8 : ℝ)
      convert this using 1; ring
    exact h1.sub (hderiv1 x)
  have hg'_deriv : ∀ x, HasDerivAt g' (1 / 4 - φ'' x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const (4 : ℝ)
    exact h1.sub (hderiv2 x)
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun x => (hg'_deriv x).differentiableAt)
      (fun x => by rw [(hg'_deriv x).deriv]; linarith [hφ''_le x])
  have hg'0 : g' 0 = 0 := by simp [g', hφ'0]
  have hg_nonneg : 0 ≤ g t := by
    have hg0 : g 0 = 0 := by simp [g, hφ0]
    rcases le_total 0 t with ht | ht
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : 0 ≤ x := by
              rw [interior_Ici] at hx; exact le_of_lt hx
            have : g' 0 ≤ g' x := hg'_mono hx0
            linarith)
      rw [← hg0]
      exact hmono (Set.mem_Ici.mpr le_rfl) ht ht
    · have hanti : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun x _ => (hg_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hg_deriv x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hg_deriv x).deriv]
            have hx0 : x ≤ 0 := by
              rw [interior_Iic] at hx; exact le_of_lt hx
            have : g' x ≤ g' 0 := hg'_mono hx0
            linarith)
      rw [← hg0]
      exact hanti ht (Set.mem_Iic.mpr le_rfl) ht
  rw [← hφ_eq t]
  exact Real.exp_le_exp.mpr (by dsimp only [g] at hg_nonneg; linarith)

/-- Finite Hoeffding inequality for independent `{0, 1}` indicators under a product law. -/
theorem hoeffding_bernoulli_prod {α : Type*} [Fintype α] {n : ℕ} (hn : 0 < n)
    (p : Fin n → ProbDist α) (I : Fin n → α → Bool) {δ : ℝ} (hδ : 0 < δ) :
    let q : Fin n → ℝ := fun j => ∑ a : α, (p j).pmf a * (if I j a then 1 else 0)
    let μ : (Fin n → α) → ℝ := fun ω => ∏ j : Fin n, (p j).pmf (ω j)
    let S : (Fin n → α) → ℝ := fun ω => ∑ j : Fin n, ((if I j (ω j) then (1 : ℝ) else 0) - q j)
    ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < |S ω|), μ ω ≤
      2 * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  intro q μ S
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hμ_nn : ∀ ω, 0 ≤ μ ω := fun ω => Finset.prod_nonneg fun j _ => (p j).nonneg _
  have hq_bounds : ∀ j, 0 ≤ q j ∧ q j ≤ 1 := fun j => by
    constructor
    · exact Finset.sum_nonneg fun a _ => mul_nonneg ((p j).nonneg a) (by split_ifs <;> norm_num)
    · calc q j ≤ ∑ a : α, (p j).pmf a * 1 := Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) ((p j).nonneg a)
        _ = 1 := by simp [(p j).sum_one]
  -- MGF of `S` at any `t : ℝ`: `E[exp(t S)] ≤ exp(n t^2 / 8)`
  have hmgf : ∀ t : ℝ, ∑ ω : Fin n → α, μ ω * Real.exp (t * S ω) ≤
      Real.exp ((n : ℝ) * t ^ 2 / 8) := by
    intro t
    let f : Fin n → α → ℝ := fun j a =>
      (p j).pmf a * Real.exp (t * ((if I j a then (1 : ℝ) else 0) - q j))
    have hfactor : ∀ ω : Fin n → α, μ ω * Real.exp (t * S ω) = ∏ j : Fin n, f j (ω j) := by
      intro ω
      dsimp only [μ, S, f]
      rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
    simp_rw [hfactor]
    rw [(Fintype.prod_sum f).symm]
    have hcoord : ∀ j : Fin n,
        ∑ a : α, (p j).pmf a * Real.exp (t * ((if I j a then (1 : ℝ) else 0) - q j)) ≤
          Real.exp (t ^ 2 / 8) := fun j => by
      have hsplit : ∑ a : α, (p j).pmf a * Real.exp (t * ((if I j a then (1 : ℝ) else 0) - q j)) =
          (1 - q j) * Real.exp (-t * q j) + q j * Real.exp (t * (1 - q j)) := by
        have h1 : ∀ a : α,
            (p j).pmf a * Real.exp (t * ((if I j a then (1 : ℝ) else 0) - q j)) =
            (if I j a then (p j).pmf a * Real.exp (t * (1 - q j))
             else (p j).pmf a * Real.exp (-t * q j)) := fun a => by
          cases I j a <;> simp [mul_neg]
        simp_rw [h1]
        have hsum_t : ∑ a ∈ Finset.univ.filter (fun a => I j a = true), (p j).pmf a = q j := by
          dsimp only [q]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        have hsum_f : ∑ a ∈ Finset.univ.filter (fun a => ¬ I j a = true), (p j).pmf a = 1 - q j := by
          have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
            (fun a => I j a = true) (fun a => (p j).pmf a)
          rw [hsum_t, (p j).sum_one] at this; linarith
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => I j a = true)]
        have ht_eq : ∑ a ∈ Finset.univ.filter (fun a => I j a = true),
            (if I j a = true then (p j).pmf a * Real.exp (t * (1 - q j))
             else (p j).pmf a * Real.exp (-t * q j)) = q j * Real.exp (t * (1 - q j)) := by
          rw [← hsum_t, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
        have hf_eq : ∑ a ∈ Finset.univ.filter (fun a => ¬ I j a = true),
            (if I j a = true then (p j).pmf a * Real.exp (t * (1 - q j))
             else (p j).pmf a * Real.exp (-t * q j)) = (1 - q j) * Real.exp (-t * q j) := by
          rw [← hsum_f, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_filter.mp ha).2]
        rw [ht_eq, hf_eq, add_comm]
      rw [hsplit]
      exact hoeffding_mgf_bernoulli (hq_bounds j).1 (hq_bounds j).2 t
    calc ∏ j : Fin n, ∑ a : α, (p j).pmf a * Real.exp (t * ((if I j a then (1 : ℝ) else 0) - q j))
        ≤ ∏ _j : Fin n, Real.exp (t ^ 2 / 8) :=
          Finset.prod_le_prod₀ (fun j _ => Finset.sum_nonneg fun a _ =>
            mul_nonneg ((p j).nonneg a) (Real.exp_nonneg _)) (fun j _ => hcoord j)
      _ = Real.exp ((n : ℝ) * t ^ 2 / 8) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
          congr 1; ring
  -- One-sided Chernoff bounds for `S > nδ` (with `t = 4δ`) and `-S > nδ` (with `t = -4δ`)
  have hpos_tail : ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω), μ ω ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    have h1 : Real.exp (4 * (n : ℝ) * δ ^ 2) *
        ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω), μ ω ≤
        ∑ ω : Fin n → α, μ ω * Real.exp ((4 * δ) * S ω) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω),
            Real.exp (4 * (n : ℝ) * δ ^ 2) * μ ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω),
            μ ω * Real.exp ((4 * δ) * S ω) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hμ_nn ω)
            have := (Finset.mem_filter.mp hω).2; nlinarith
        _ ≤ ∑ ω : Fin n → α, μ ω * Real.exp ((4 * δ) * S ω) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hμ_nn ω) (Real.exp_nonneg _)
    have h2 := le_trans h1 (hmgf (4 * δ))
    have hexp_eq : Real.exp ((n : ℝ) * (4 * δ) ^ 2 / 8) =
        Real.exp (4 * (n : ℝ) * δ ^ 2) * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq] at h2
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  have hneg_tail : ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω), μ ω ≤
      Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
    have h1 : Real.exp (4 * (n : ℝ) * δ ^ 2) *
        ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω), μ ω ≤
        ∑ ω : Fin n → α, μ ω * Real.exp ((-4 * δ) * S ω) := by
      rw [Finset.mul_sum]
      calc ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω),
            Real.exp (4 * (n : ℝ) * δ ^ 2) * μ ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω),
            μ ω * Real.exp ((-4 * δ) * S ω) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hμ_nn ω)
            have := (Finset.mem_filter.mp hω).2; nlinarith
        _ ≤ ∑ ω : Fin n → α, μ ω * Real.exp ((-4 * δ) * S ω) :=
            Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (hμ_nn ω) (Real.exp_nonneg _)
    have h2 := le_trans h1 (hmgf (-4 * δ))
    have hexp_eq : Real.exp ((n : ℝ) * (-4 * δ) ^ 2 / 8) =
        Real.exp (4 * (n : ℝ) * δ ^ 2) * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq] at h2
    exact le_of_mul_le_mul_left h2 (Real.exp_pos _)
  classical
  have hsub : Finset.univ.filter (fun ω => (n : ℝ) * δ < |S ω|) ⊆
      Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω) ∪
      Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω) := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    exact lt_abs.mp hω
  calc ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < |S ω|), μ ω
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω) ∪
          Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω), μ ω :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hμ_nn ω
    _ ≤ (∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω), μ ω) +
        (∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω), μ ω) := by
        have h := Finset.sum_union_inter (s₁ := Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω))
          (s₂ := Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω)) (f := μ)
        have hnn : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => (n : ℝ) * δ < S ω) ∩
            Finset.univ.filter (fun ω => (n : ℝ) * δ < -S ω), μ ω :=
          Finset.sum_nonneg fun ω _ => hμ_nn ω
        linarith
    _ ≤ 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by linarith

/-! ### 7. Hypergeometric Chebyshev concentration -/

/-- Exact first and second moments of a hypergeometric count over `n₁`-subsets of `Fin n`. -/
lemma hypergeom_variance_le {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hnn₁ : n₁ ≤ n)
    (A : Finset (Fin n)) :
    let Ω := (Finset.univ : Finset (Fin n)).powersetCard n₁
    let p : ℝ := (A.card : ℝ) / (n : ℝ)
    ∑ S ∈ Ω, (((S ∩ A).card : ℝ) - (n₁ : ℝ) * p) ^ 2 ≤
      (Ω.card : ℝ) * ((n₁ : ℝ) / 4) := by
  intro Ω p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΩ_card : Ω.card = Nat.choose n n₁ := by simp [Ω]
  -- Count how many `S ∈ Ω` contain a fixed element `i`
  have h1 : ∀ i : Fin n, (Ω.filter (fun S => i ∈ S)).card = Nat.choose (n - 1) (n₁ - 1) := by
    intro i
    let e : {S : Finset (Fin n) // S ∈ Ω.filter (fun S => i ∈ S)} ≃
        {T : Finset (Fin n) // T ∈ (Finset.univ.erase i).powersetCard (n₁ - 1)} :=
      { toFun := fun ⟨S, hS⟩ =>
          ⟨S.erase i, by
            rcases Finset.mem_filter.mp hS with ⟨hSΩ, hiS⟩
            rcases Finset.mem_powersetCard.mp hSΩ with ⟨_, hScard⟩
            refine Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ _), ?_⟩
            rw [Finset.card_erase_of_mem hiS, hScard]⟩
        invFun := fun ⟨T, hT⟩ =>
          ⟨insert i T, by
            rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
            have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
            refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
              Finset.mem_insert_self i T⟩
            rw [Finset.card_insert_of_notMem hiT, hTcard]; omega⟩
        left_inv := fun ⟨S, hS⟩ => Subtype.ext (Finset.insert_erase (Finset.mem_filter.mp hS).2)
        right_inv := fun ⟨T, hT⟩ => Subtype.ext (by
          have hiT : i ∉ T := fun h =>
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
          exact Finset.erase_insert hiT) }
    have hcard := Fintype.card_congr e
    simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  -- Sum of `|(S ∩ A)|` over `Ω`
  have hsum1 : ∑ S ∈ Ω, ((S ∩ A).card : ℝ) = (Ω.card : ℝ) * ((n₁ : ℝ) * p) := by
    have hnat : ∑ S ∈ Ω, (S ∩ A).card = A.card * Nat.choose (n - 1) (n₁ - 1) := by
      calc ∑ S ∈ Ω, (S ∩ A).card
          = ∑ S ∈ Ω, ∑ i ∈ A, if i ∈ S then 1 else 0 := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_comm]; rfl
        _ = ∑ i ∈ A, ∑ S ∈ Ω, if i ∈ S then 1 else 0 := Finset.sum_comm
        _ = ∑ i ∈ A, (Ω.filter (fun S => i ∈ S)).card := by
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_boole]; rfl
        _ = A.card * Nat.choose (n - 1) (n₁ - 1) := by
            simp_rw [h1, Finset.sum_const, smul_eq_mul]
    have hchoose : n * Nat.choose (n - 1) (n₁ - 1) = n₁ * Nat.choose n n₁ := by
      have := Nat.add_one_mul_choose_eq (n - 1) (n₁ - 1)
      have h1' : n - 1 + 1 = n := by omega
      have h2' : n₁ - 1 + 1 = n₁ := by omega
      rw [h1', h2'] at this
      linarith
    have hreal : (n : ℝ) * (Nat.choose (n - 1) (n₁ - 1) : ℝ) = (n₁ : ℝ) * (Ω.card : ℝ) := by
      rw [hΩ_card]; exact_mod_cast hchoose
    have hsum_cast : ∑ S ∈ Ω, ((S ∩ A).card : ℝ) =
        (A.card : ℝ) * (Nat.choose (n - 1) (n₁ - 1) : ℝ) := by
      exact_mod_cast hnat
    rw [hsum_cast]; dsimp only [p]
    field_simp [hn_pos.ne']
    nlinarith
  -- Count how many `S ∈ Ω` contain two distinct elements `i ≠ j`
  have h2 : ∀ i j : Fin n, i ≠ j →
      (Ω.filter (fun S => i ∈ S ∧ j ∈ S)).card =
        if 2 ≤ n₁ then Nat.choose (n - 2) (n₁ - 2) else 0 := by
    intro i j hij
    split_ifs with h2n₁
    · let U := (Finset.univ.erase i).erase j
      have hUcard : U.card = n - 2 := by
        have hjU : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        rw [Finset.card_erase_of_mem hjU, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        omega
      let e : {S : Finset (Fin n) // S ∈ Ω.filter (fun S => i ∈ S ∧ j ∈ S)} ≃
          {T : Finset (Fin n) // T ∈ U.powersetCard (n₁ - 2)} :=
        { toFun := fun ⟨S, hS⟩ =>
            ⟨(S.erase i).erase j, by
              rcases Finset.mem_filter.mp hS with ⟨hSΩ, hiS, hjS⟩
              rcases Finset.mem_powersetCard.mp hSΩ with ⟨_, hScard⟩
              refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
              · exact Finset.erase_subset_erase j (Finset.erase_subset_erase i (Finset.subset_univ _))
              · have hj1 : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
                rw [Finset.card_erase_of_mem hj1, Finset.card_erase_of_mem hiS, hScard]; omega⟩
          invFun := fun ⟨T, hT⟩ =>
            ⟨insert i (insert j T), by
              rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
              have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
              have hiT : i ∉ T := fun h =>
                (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTsub h))).1 rfl
              have hi_jT : i ∉ insert j T := by simp [hij, hiT]
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
                Finset.mem_insert_self i _, Finset.mem_insert_of_mem (Finset.mem_insert_self j T)⟩
              rw [Finset.card_insert_of_notMem hi_jT, Finset.card_insert_of_notMem hjT, hTcard]
              omega⟩
          left_inv := fun ⟨S, hS⟩ => Subtype.ext (by
            dsimp only
            rcases Finset.mem_filter.mp hS with ⟨_, hiS, hjS⟩
            have hj1 : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hij.symm, hjS⟩
            rw [Finset.insert_erase hj1, Finset.insert_erase hiS])
          right_inv := fun ⟨T, hT⟩ => Subtype.ext (by
            dsimp only
            rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, _⟩
            have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hTsub h)).1 rfl
            have hiT : i ∉ T := fun h =>
              (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTsub h))).1 rfl
            have hi_jT : i ∉ insert j T := by simp [hij, hiT]
            rw [Finset.erase_insert hi_jT, Finset.erase_insert hjT]) }
      have hcard := Fintype.card_congr e
      simp only [Fintype.card_coe, Finset.card_powersetCard, hUcard] at hcard
      exact hcard
    · apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro S hS ⟨hi, hj⟩
      have hsub : ({i, j} : Finset (Fin n)) ⊆ S := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hi
        · rw [Finset.mem_singleton.mp hx']; exact hj
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hij, (Finset.mem_powersetCard.mp hS).2] at hcard
      omega
  -- Sum of `|(S ∩ A)| * (|(S ∩ A)| - 1)` over `Ω`
  have hsum2 : ∑ S ∈ Ω, ((S ∩ A).card : ℝ) * (((S ∩ A).card : ℝ) - 1) ≤
      (Ω.card : ℝ) * ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * p ^ 2) := by
    have hnat : ∑ S ∈ Ω, (S ∩ A).card * ((S ∩ A).card - 1) =
        A.card * (A.card - 1) * (if 2 ≤ n₁ then Nat.choose (n - 2) (n₁ - 2) else 0) := by
      have hpair : ∀ S ∈ Ω, (S ∩ A).card * ((S ∩ A).card - 1) =
          ∑ p ∈ A.offDiag, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 := fun S _ => by
        rw [Finset.sum_boole]
        have heq : A.offDiag.filter (fun p => p.1 ∈ S ∧ p.2 ∈ S) = (S ∩ A).offDiag := by
          ext ⟨x, y⟩; simp [Finset.mem_offDiag]; tauto
        rw [heq, Nat.cast_id, Finset.offDiag_card]
        rw [Nat.mul_sub_left_distrib, mul_one]
      calc ∑ S ∈ Ω, (S ∩ A).card * ((S ∩ A).card - 1)
          = ∑ S ∈ Ω, ∑ p ∈ A.offDiag, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 :=
            Finset.sum_congr rfl hpair
        _ = ∑ p ∈ A.offDiag, ∑ S ∈ Ω, if p.1 ∈ S ∧ p.2 ∈ S then 1 else 0 := Finset.sum_comm
        _ = ∑ p ∈ A.offDiag, (Ω.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.sum_boole]; rfl
        _ = A.offDiag.card * (if 2 ≤ n₁ then Nat.choose (n - 2) (n₁ - 2) else 0) := by
            have hconst : ∀ p ∈ A.offDiag,
                (Ω.filter (fun S => p.1 ∈ S ∧ p.2 ∈ S)).card =
                  if 2 ≤ n₁ then Nat.choose (n - 2) (n₁ - 2) else 0 := fun p hp =>
              h2 p.1 p.2 (Finset.mem_offDiag.mp hp).2.2
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        _ = A.card * (A.card - 1) * (if 2 ≤ n₁ then Nat.choose (n - 2) (n₁ - 2) else 0) := by
            rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    have hcast_lhs : ∑ S ∈ Ω, ((S ∩ A).card : ℝ) * (((S ∩ A).card : ℝ) - 1) =
        ((∑ S ∈ Ω, (S ∩ A).card * ((S ∩ A).card - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases h0 : (S ∩ A).card = 0
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
    rw [hcast_lhs, hnat]
    by_cases h2n₁ : 2 ≤ n₁
    · simp only [h2n₁, ↓reduceIte]
      have hchoose2 : n * (n - 1) * Nat.choose (n - 2) (n₁ - 2) =
          n₁ * (n₁ - 1) * Nat.choose n n₁ := by
        have hc1 := Nat.add_one_mul_choose_eq (n - 1) (n₁ - 1)
        have hc2 := Nat.add_one_mul_choose_eq (n - 2) (n₁ - 2)
        have h1' : n - 1 + 1 = n := by omega
        have h2' : n₁ - 1 + 1 = n₁ := by omega
        have h3' : n - 2 + 1 = n - 1 := by omega
        have h4' : n₁ - 2 + 1 = n₁ - 1 := by omega
        rw [h1', h2'] at hc1; rw [h3', h4'] at hc2
        calc n * (n - 1) * Nat.choose (n - 2) (n₁ - 2)
            = n * ((n - 1) * Nat.choose (n - 2) (n₁ - 2)) := by ring
          _ = n * (Nat.choose (n - 1) (n₁ - 1) * (n₁ - 1)) := by rw [hc2]
          _ = (n * Nat.choose (n - 1) (n₁ - 1)) * (n₁ - 1) := by ring
          _ = (Nat.choose n n₁ * n₁) * (n₁ - 1) := by rw [hc1]
          _ = n₁ * (n₁ - 1) * Nat.choose n n₁ := by ring
      have hA_le : A.card ≤ n := by
        calc A.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := by simp
      -- `(A.card * (A.card - 1)) / (n * (n - 1)) ≤ (A.card / n)^2` since `A.card ≤ n`
      have hfrac : ((A.card : ℝ) * ((A.card : ℝ) - 1)) * (n : ℝ) ≤
          (A.card : ℝ) ^ 2 * ((n : ℝ) - 1) := by
        have hAn : (A.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hA_le
        have hA0 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        linarith
      have hc2_real : (n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (n₁ - 2) : ℝ) =
          (n₁ : ℝ) * ((n₁ : ℝ) - 1) * (Ω.card : ℝ) := by
        rw [hΩ_card]
        have : ((n * (n - 1) * Nat.choose (n - 2) (n₁ - 2) : ℕ) : ℝ) =
            ((n₁ * (n₁ - 1) * Nat.choose n n₁ : ℕ) : ℝ) := by exact_mod_cast hchoose2
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 1 ≤ n₁), Nat.cast_one] at this
        exact this
      have hcast_A : ((A.card * (A.card - 1) * Nat.choose (n - 2) (n₁ - 2) : ℕ) : ℝ) =
          (A.card : ℝ) * ((A.card : ℝ) - 1) * (Nat.choose (n - 2) (n₁ - 2) : ℝ) := by
        by_cases hA0 : A.card = 0
        · simp [hA0]
        · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hA0), Nat.cast_one]
      rw [hcast_A]
      dsimp only [p]
      have hden : 0 < (n : ℝ) ^ 2 * ((n : ℝ) - 1) := by positivity
      have hmul_lhs : ((A.card : ℝ) * ((A.card : ℝ) - 1) * (Nat.choose (n - 2) (n₁ - 2) : ℝ)) *
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) =
          ((A.card : ℝ) * ((A.card : ℝ) - 1) * (n : ℝ)) *
          ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * (Ω.card : ℝ)) := by
        calc _ = ((A.card : ℝ) * ((A.card : ℝ) - 1) * (n : ℝ)) *
              ((n : ℝ) * ((n : ℝ) - 1) * (Nat.choose (n - 2) (n₁ - 2) : ℝ)) := by ring
          _ = _ := by rw [hc2_real]
      have hmul_rhs : ((Ω.card : ℝ) * ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * ((A.card : ℝ) / (n : ℝ)) ^ 2)) *
          ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) =
          ((A.card : ℝ) ^ 2 * ((n : ℝ) - 1)) * ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * (Ω.card : ℝ)) := by
        field_simp [hn_pos.ne']
      have hnn : 0 ≤ (n₁ : ℝ) * ((n₁ : ℝ) - 1) * (Ω.card : ℝ) := by
        have h1 : (2 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast h2n₁
        have h2 : 0 ≤ (n₁ : ℝ) - 1 := by linarith
        positivity
      exact le_of_mul_le_mul_right (by rw [hmul_lhs, hmul_rhs]; exact mul_le_mul_of_nonneg_right hfrac hnn) hden
    · simp only [h2n₁, ↓reduceIte, mul_zero, Nat.cast_zero]
      have h1 : n₁ = 1 := by omega
      subst h1; simp
  -- Expand variance: `∑ (X - μ)^2 = ∑ X(X-1) + ∑ X - |Ω| μ^2 ≤ |Ω| n₁ p (1 - p) ≤ |Ω| n₁ / 4`
  have hexp : ∑ S ∈ Ω, (((S ∩ A).card : ℝ) - (n₁ : ℝ) * p) ^ 2 =
      (∑ S ∈ Ω, ((S ∩ A).card : ℝ) * (((S ∩ A).card : ℝ) - 1)) +
      (∑ S ∈ Ω, ((S ∩ A).card : ℝ)) - (Ω.card : ℝ) * ((n₁ : ℝ) * p) ^ 2 := by
    have h1 : ∀ S ∈ Ω, (((S ∩ A).card : ℝ) - (n₁ : ℝ) * p) ^ 2 =
        ((S ∩ A).card : ℝ) * (((S ∩ A).card : ℝ) - 1) +
        (1 - 2 * ((n₁ : ℝ) * p)) * ((S ∩ A).card : ℝ) + ((n₁ : ℝ) * p) ^ 2 := fun S _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum1, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hexp, hsum1]
  have hp_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hΩ_nn : (0 : ℝ) ≤ (Ω.card : ℝ) := Nat.cast_nonneg _
  have hn₁_nn : (0 : ℝ) ≤ (n₁ : ℝ) := Nat.cast_nonneg _
  have hbound : (Ω.card : ℝ) * ((n₁ : ℝ) * ((n₁ : ℝ) - 1) * p ^ 2) + (Ω.card : ℝ) * ((n₁ : ℝ) * p) -
      (Ω.card : ℝ) * ((n₁ : ℝ) * p) ^ 2 = (Ω.card : ℝ) * (n₁ : ℝ) * (p * (1 - p)) := by ring
  have hbound2 : (Ω.card : ℝ) * (n₁ : ℝ) * (p * (1 - p)) ≤ (Ω.card : ℝ) * ((n₁ : ℝ) / 4) := by
    have := mul_le_mul_of_nonneg_left hp_le (mul_nonneg hΩ_nn hn₁_nn)
    linarith
  linarith

/-- Hypergeometric Chebyshev `L¹`-concentration for sampling `n₁` coordinates without replacement. -/
theorem hypergeom_l1_tail_le {X : Type*} [Fintype X] [DecidableEq X]
    {n n₁ : ℕ} (hn₁ : 1 ≤ n₁) (hnn₁ : n₁ ≤ n) (x : Fin n → X) {η : ℝ} (hη : 0 < η) :
    let Ω := (Finset.univ : Finset (Fin n)).powersetCard n₁
    let bad := Ω.filter (fun S =>
      η < ∑ a : X, |((S.filter (fun i => x i = a)).card : ℝ) / (n₁ : ℝ) -
        ((typeCount x a : ℝ) / (n : ℝ))|)
    (bad.card : ℝ) / (Ω.card : ℝ) ≤
      (Fintype.card X : ℝ) ^ 3 / (4 * (n₁ : ℝ) * η ^ 2) := by
  intro Ω bad
  by_cases hX : Fintype.card X = 0
  · haveI : IsEmpty X := Fintype.card_eq_zero_iff.mp hX
    have hbad : bad = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S _
      simp [hη.le]
    simp [hbad, hX]
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    have h1 : 0 < Ω.card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hnn₁
    exact Nat.cast_pos.mpr h1
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Union bound over `a : X`: if `∑_a |...| > η`, some `a` has `|...| > η / |X|`
  let badA : X → Finset (Finset (Fin n)) := fun a =>
    Ω.filter (fun S =>
      η / (Fintype.card X : ℝ) <
        |((S.filter (fun i => x i = a)).card : ℝ) / (n₁ : ℝ) - ((typeCount x a : ℝ) / (n : ℝ))|)
  have hsub : bad ⊆ Finset.univ.biUnion badA := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hSΩ, hgt⟩
    rw [Finset.mem_biUnion]
    by_contra hall; push Not at hall
    have hle : ∑ a : X, |((S.filter (fun i => x i = a)).card : ℝ) / (n₁ : ℝ) -
        ((typeCount x a : ℝ) / (n : ℝ))| ≤ η := by
      calc _ ≤ ∑ _a : X, (η / (Fintype.card X : ℝ)) :=
            Finset.sum_le_sum fun a _ => by
              have h := hall a (Finset.mem_univ a)
              simp only [badA, Finset.mem_filter, hSΩ, true_and, not_lt] at h
              exact h
        _ = η := by simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hXpos.ne']
    linarith
  have hbadA_le : ∀ a : X, ((badA a).card : ℝ) ≤
      (Ω.card : ℝ) * ((Fintype.card X : ℝ) ^ 2 / (4 * (n₁ : ℝ) * η ^ 2)) := by
    intro a
    let A := Finset.univ.filter (fun i : Fin n => x i = a)
    have hAcard : A.card = typeCount x a := by unfold typeCount; congr 1; ext i; simp [A]
    have hvar := hypergeom_variance_le hn₁ hnn₁ A
    have hcheb : ((badA a).card : ℝ) * ((n₁ : ℝ) * (η / (Fintype.card X : ℝ))) ^ 2 ≤
        ∑ S ∈ Ω, (((S ∩ A).card : ℝ) - (n₁ : ℝ) * ((A.card : ℝ) / (n : ℝ))) ^ 2 := by
      have h1 : ∑ _S ∈ badA a, ((n₁ : ℝ) * (η / (Fintype.card X : ℝ))) ^ 2 ≤
          ∑ S ∈ badA a, (((S ∩ A).card : ℝ) - (n₁ : ℝ) * ((A.card : ℝ) / (n : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hgt := (Finset.mem_filter.mp hS).2
        have hSA : S.filter (fun i => x i = a) = S ∩ A := by
          ext i; simp [A]
        rw [hSA, ← hAcard] at hgt
        have hmul : (n₁ : ℝ) * (η / (Fintype.card X : ℝ)) <
            |((S ∩ A).card : ℝ) - (n₁ : ℝ) * ((A.card : ℝ) / (n : ℝ))| := by
          have heq : (n₁ : ℝ) * |((S ∩ A).card : ℝ) / (n₁ : ℝ) - (A.card : ℝ) / (n : ℝ)| =
              |((S ∩ A).card : ℝ) - (n₁ : ℝ) * ((A.card : ℝ) / (n : ℝ))| := by
            rw [← abs_of_pos hn₁_pos, ← abs_mul, abs_of_pos hn₁_pos]
            congr 1; field_simp [hn₁_pos.ne']
          rw [← heq]
          exact mul_lt_mul_of_pos_left hgt hn₁_pos
        have hnn : 0 ≤ (n₁ : ℝ) * (η / (Fintype.card X : ℝ)) := by positivity
        nlinarith [sq_abs (((S ∩ A).card : ℝ) - (n₁ : ℝ) * ((A.card : ℝ) / (n : ℝ)))]
      calc ((badA a).card : ℝ) * ((n₁ : ℝ) * (η / (Fintype.card X : ℝ))) ^ 2
          = ∑ _S ∈ badA a, ((n₁ : ℝ) * (η / (Fintype.card X : ℝ))) ^ 2 := by simp
        _ ≤ ∑ S ∈ badA a, (((S ∩ A).card : ℝ) - (n₁ : ℝ) * ((A.card : ℝ) / (n : ℝ))) ^ 2 := h1
        _ ≤ ∑ S ∈ Ω, (((S ∩ A).card : ℝ) - (n₁ : ℝ) * ((A.card : ℝ) / (n : ℝ))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hcomb := le_trans hcheb hvar
    have hden_pos : 0 < ((n₁ : ℝ) * (η / (Fintype.card X : ℝ))) ^ 2 := by positivity
    rw [← le_div_iff₀ hden_pos] at hcomb
    refine le_trans hcomb ?_
    have heq : (Ω.card : ℝ) * ((n₁ : ℝ) / 4) / ((n₁ : ℝ) * (η / (Fintype.card X : ℝ))) ^ 2 =
        (Ω.card : ℝ) * ((Fintype.card X : ℝ) ^ 2 / (4 * (n₁ : ℝ) * η ^ 2)) := by
      field_simp [hn₁_pos.ne', hη.ne', hXpos.ne']
    exact le_of_eq heq
  have hcard_union : (bad.card : ℝ) ≤ ∑ a : X, ((badA a).card : ℝ) := by
    have h1 : bad.card ≤ ∑ a : X, (badA a).card :=
      le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
    exact_mod_cast h1
  rw [div_le_iff₀ hΩ_pos]
  calc (bad.card : ℝ) ≤ ∑ a : X, ((badA a).card : ℝ) := hcard_union
    _ ≤ ∑ _a : X, (Ω.card : ℝ) * ((Fintype.card X : ℝ) ^ 2 / (4 * (n₁ : ℝ) * η ^ 2)) :=
        Finset.sum_le_sum fun a _ => hbadA_le a
    _ = (Fintype.card X : ℝ) ^ 3 / (4 * (n₁ : ℝ) * η ^ 2) * (Ω.card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
