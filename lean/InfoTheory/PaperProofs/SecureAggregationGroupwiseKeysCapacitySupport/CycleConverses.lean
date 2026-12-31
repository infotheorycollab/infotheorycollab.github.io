import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorPart3

/-!
# Theorem 6 Part 3 (Cycles): Exact Cycle Converses `C_K` (`K ≥ 4`)

This module proves all four cycle inequalities of Theorem 6 Part 3 (Eqs. (17)–(19)) on
`Hypergraph.cycleGraph K hK` (`K ≥ 4`, `U = K - 1`, `T = 0`):
- `R_1 + 3 R_2 ≥ 3`
- `∀ e, Re e + R_2 ≥ 2`
- `∑ e, Re e ≥ (3 K - 1) (1 - R_2)`
- `∑ e, Re e ≥ (K + 6) / 2`
-/

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

section CycleConverses

/-- Modular addition on `Fin K`. -/
def finAdd {K : ℕ} [NeZero K] (a : Fin K) (b : ℕ) : Fin K :=
  ⟨(a.1 + b) % K, Nat.mod_lt _ (NeZero.pos K)⟩

/-- Modular subtraction on `Fin K`. -/
def finSub {K : ℕ} [NeZero K] (a : Fin K) (b : ℕ) : Fin K :=
  ⟨(a.1 + (K - b % K)) % K, Nat.mod_lt _ (NeZero.pos K)⟩

lemma finAdd_zero {K : ℕ} [NeZero K] (a : Fin K) : finAdd a 0 = a := by
  ext; simp [finAdd, Nat.mod_eq_of_lt a.2]

lemma finAdd_add {K : ℕ} [NeZero K] (a : Fin K) (b c : ℕ) :
    finAdd (finAdd a b) c = finAdd a (b + c) := by
  ext; simp [finAdd, Nat.add_assoc]

lemma finAdd_inj {K : ℕ} [NeZero K] (b : ℕ) : Function.Injective (fun a : Fin K => finAdd a b) := by
  intro x y h
  have h1 := congrArg Fin.val h
  dsimp [finAdd] at h1
  have h2 : (x.1 + b) % K = (y.1 + b) % K := h1
  have h3 : x.1 % K = y.1 % K := by
    have hK := NeZero.pos K
    have hx := Nat.ModEq.add_right_cancel' b h2
    exact hx
  rw [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at h3
  exact Fin.ext h3

lemma finAdd_ne_of_lt {K : ℕ} [NeZero K] (a : Fin K) {b c : ℕ} (hbc : b < c) (hc : c - b < K) :
    finAdd a b ≠ finAdd a c := by
  intro h
  have h1 := congrArg Fin.val h
  dsimp [finAdd] at h1
  have h2 : (a.1 + b + 0) % K = (a.1 + b + (c - b)) % K := by
    have : a.1 + b + (c - b) = a.1 + c := by omega
    rw [Nat.add_zero, this]; exact h1
  have h3 : 0 % K = (c - b) % K := Nat.ModEq.add_left_cancel' (a.1 + b) h2
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hc] at h3
  omega

/-- The `i`-th edge `{i, finAdd i 1}` of `C_K` as a subtype element of `(Hypergraph.cycleGraph K hK).edges`. -/
def cycleEdgeSub (K : ℕ) (hK : 4 ≤ K) (i : Fin K) : ↥(Hypergraph.cycleGraph K hK).edges :=
  ⟨cycleEdge K hK i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩

lemma cycleEdge_inj (K : ℕ) (hK : 4 ≤ K) : Function.Injective (cycleEdge K hK) := by
  haveI : NeZero K := ⟨by omega⟩
  intro i j h
  have hi : i ∈ cycleEdge K hK j := h ▸ Finset.mem_insert_self _ _
  have hi1 : finAdd i 1 ∈ cycleEdge K hK j :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rcases Finset.mem_insert.mp hi with hij | hij
  · exact hij
  · rw [Finset.mem_singleton] at hij
    have hij' : i = finAdd j 1 := hij
    rcases Finset.mem_insert.mp hi1 with h1 | h2
    · have hA : finAdd j 0 = finAdd j 2 := by
        calc finAdd j 0 = j := finAdd_zero j
          _ = finAdd i 1 := h1.symm
          _ = finAdd (finAdd j 1) 1 := by rw [hij']
          _ = finAdd j 2 := finAdd_add j 1 1
      exact False.elim (finAdd_ne_of_lt j (by omega) (by omega) hA)
    · rw [Finset.mem_singleton] at h2
      have hA : finAdd i 0 = finAdd i 1 := by
        calc finAdd i 0 = i := finAdd_zero i
          _ = finAdd j 1 := hij'
          _ = finAdd i 1 := h2.symm
      exact False.elim (finAdd_ne_of_lt i (by omega) (by omega) hA)

lemma cycleEdgeSub_bijective (K : ℕ) (hK : 4 ≤ K) : Function.Bijective (cycleEdgeSub K hK) := by
  constructor
  · intro i j h; exact cycleEdge_inj K hK (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

/-- The two edges incident to vertex `k` in `C_K` are `e_{k-1}` and `e_k`. -/
lemma cycleEdge_mem_iff (K : ℕ) (hK : 4 ≤ K) (k i : Fin K) :
    letI : NeZero K := ⟨by omega⟩
    k ∈ cycleEdge K hK i ↔ i = k ∨ i = finSub k 1 := by
  haveI : NeZero K := ⟨by omega⟩
  unfold cycleEdge
  rw [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · right
      ext; dsimp [finSub]
      have h1 := congrArg Fin.val h; dsimp at h1
      rw [h1, Nat.mod_eq_of_lt (by omega : 1 < K)]
      have : ((i.1 + 1) % K + (K - 1)) % K = i.1 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : i.1 + 1 + (K - 1) = i.1 + K := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      exact this.symm
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      ext; dsimp [finSub]
      rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : k.1 + (K - 1) + 1 = k.1 + K := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

/-- Single-vertex cut bound on `C_K` (Eq. (20)): for any vertex `k` and non-adjacent dropout `d`
    (i.e. `d ∉ {k - 1, k, k + 1}`), `H_q(X_k | X_{A_d \ {k}}) ≥ (3 - 3 R_2) L` and
    `H_q(X_k | X_{A_d \ {k}}) + H_q(Y_k^{A_d}) + H_q(W_k | X_k, Z_{e_{k-1}}) + H_q(W_k | X_k, Z_{e_k}) ≥ 3 L`. -/
lemma cycle_single_cut_bound (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    (k d : Fin K)
    (hd0 : d ≠ k)
    (hd1 : d ≠ ⟨(k.1 + 1) % K, Nat.mod_lt _ (by omega)⟩)
    (hd_prev : d ≠ ⟨(k.1 + (K - 1)) % K, Nat.mod_lt _ (by omega)⟩) :
    letI : NeZero K := ⟨by omega⟩
    let H := Hypergraph.cycleGraph K hK
    let A : Finset (Fin K) := Finset.univ.erase d
    have hA : K - 1 ≤ A.card := by
      dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hkA : k ∈ A := Finset.mem_erase.mpr ⟨hd0.symm, Finset.mem_univ _⟩
    let ek : ↥H.edges := cycleEdgeSub K hK k
    let eprev : ↥H.edges := cycleEdgeSub K hK (finSub k 1)
    HqCond sch.q sch.dist (sch.X k) (sch.XSet (A.erase k)) +
      Hq sch.q sch.dist (sch.Y A hA k hkA) +
      HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z eprev ω)) +
      HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z ek ω)) ≥
      3 * (sch.L : ℝ) := by
  classical
  haveI : NeZero K := ⟨by omega⟩
  intro H A hA hkA ek eprev
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  -- Distance of `d` from `k` along the cycle: `dist(k, d) ∈ {2, ..., K - 2}`!
  let dist (x : Fin K) : ℕ := (x.1 + K - k.1) % K
  have hdist_d_ge : 2 ≤ dist d := by
    have h1 : dist d ≠ 0 := by
      intro h0; apply hd0; ext
      dsimp [dist] at h0
      by_cases hdk : k.1 ≤ d.1
      · have : d.1 + K - k.1 = (d.1 - k.1) + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
    have h2 : dist d ≠ 1 := by
      intro h0; apply hd1; ext; dsimp
      dsimp [dist] at h0
      by_cases hdk : k.1 ≤ d.1
      · have : d.1 + K - k.1 = (d.1 - k.1) + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
        have : d.1 = k.1 + 1 := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)] at h0
        have : d.1 = 0 ∧ k.1 = K - 1 := by omega
        rw [this.1, this.2]; have : K - 1 + 1 = K := by omega
        rw [this, Nat.mod_self]
    omega
  have hdist_d_le : dist d ≤ K - 2 := by
    have hlt : dist d < K := Nat.mod_lt _ (by omega)
    have hne : dist d ≠ K - 1 := by
      intro h0; apply hd_prev; ext; dsimp
      dsimp [dist] at h0
      by_cases hdk : k.1 ≤ d.1
      · have : d.1 + K - k.1 = (d.1 - k.1) + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
        have : d.1 = K - 1 ∧ k.1 = 0 := by omega
        rw [this.1, this.2]; simp [Nat.mod_eq_of_lt (by omega : K - 1 < K)]
      · rw [Nat.mod_eq_of_lt (by omega)] at h0
        have : d.1 = k.1 - 1 := by omega
        have hkpos : 1 ≤ k.1 := by omega
        have : k.1 + (K - 1) = (k.1 - 1) + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    omega
  -- Partition `A \ {k}` into `P 0 := {x ∈ A | 0 < dist x ∧ dist x < dist d}` and `P 1 := {x ∈ A | dist d < dist x}`!
  let P : Fin 2 → Finset (Fin K) := fun r =>
    if r.1 = 0 then A.filter fun x => 0 < dist x ∧ dist x < dist d
    else A.filter fun x => dist d < dist x
  have hdist_k : dist k = 0 := by
    dsimp [dist]; have : k.1 + K - k.1 = K := by omega
    rw [this, Nat.mod_self]
  have hdist_k1 : dist (finAdd k 1) = 1 := by
    dsimp [dist, finAdd]
    by_cases hk1 : k.1 + 1 < K
    · rw [Nat.mod_eq_of_lt hk1]
      have : k.1 + 1 + K - k.1 = 1 + K := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have hkK : k.1 + 1 = K := by omega
      rw [hkK, Nat.mod_self]
      have : 0 + K - k.1 = 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hdist_kprev : dist (finSub k 1) = K - 1 := by
    dsimp [dist, finSub]
    rw [Nat.mod_eq_of_lt (by omega : 1 < K)]
    by_cases hk0 : k.1 = 0
    · rw [hk0]; simp [Nat.mod_eq_of_lt (by omega : K - 1 < K)]
    · have hkpos : 1 ≤ k.1 := by omega
      have : k.1 + (K - 1) = (k.1 - 1) + K := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < K)]
      have : k.1 - 1 + K - k.1 = K - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
  have hPne : ∀ r : Fin 2, (P r).Nonempty := by
    intro r
    fin_cases r
    · refine ⟨finAdd k 1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd1.symm, Finset.mem_univ _⟩, by omega, by omega⟩⟩
    · refine ⟨finSub k 1, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, by omega⟩⟩
      intro h; apply hd_prev; rw [← h]; ext; dsimp [finSub]; rw [Nat.mod_eq_of_lt (by omega : 1 < K)]
  have hPdisj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂) := by
    intro r₁ r₂ hne
    fin_cases r₁ <;> fin_cases r₂
    · exact False.elim (hne rfl)
    · exact Finset.disjoint_left.mpr fun x h1 h2 => by
        have ha := (Finset.mem_filter.mp h1).2.2; have hb := (Finset.mem_filter.mp h2).2; omega
    · exact Finset.disjoint_left.mpr fun x h1 h2 => by
        have ha := (Finset.mem_filter.mp h1).2; have hb := (Finset.mem_filter.mp h2).2.2; omega
    · exact False.elim (hne rfl)
  have hPunion : Finset.univ.biUnion P = (A \ ∅) \ {k} := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.sdiff_empty,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨r, hr⟩
      fin_cases r
      · rcases Finset.mem_filter.mp hr with ⟨hxA, hpos, _⟩
        exact ⟨hxA, fun h => by subst h; omega⟩
      · rcases Finset.mem_filter.mp hr with ⟨hxA, hgt⟩
        exact ⟨hxA, fun h => by subst h; omega⟩
    · rintro ⟨hxA, hxk⟩
      have hxd : x ≠ d := (Finset.mem_erase.mp hxA).1
      have hdist_x0 : dist x ≠ 0 := by
        intro h0; apply hxk; ext
        dsimp [dist] at h0
        by_cases hxk1 : k.1 ≤ x.1
        · have : x.1 + K - k.1 = (x.1 - k.1) + K := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
      have hdist_xd : dist x ≠ dist d := by
        intro h0; apply hxd; ext
        dsimp [dist] at h0
        have hmod : (x.1 + K - k.1) % K = (d.1 + K - k.1) % K := h0
        have hadd : (x.1 + (K - k.1)) % K = (d.1 + (K - k.1)) % K := by
          have h1 : x.1 + K - k.1 = x.1 + (K - k.1) := by omega
          have h2 : d.1 + K - k.1 = d.1 + (K - k.1) := by omega
          rw [← h1, ← h2]; exact hmod
        have h3 : x.1 % K = d.1 % K := Nat.ModEq.add_right_cancel' (K - k.1) hadd
        rw [Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt d.2] at h3; exact h3
      by_cases hlt : dist x < dist d
      · exact ⟨0, Finset.mem_filter.mpr ⟨hxA, by omega, hlt⟩⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨hxA, by omega⟩⟩
  have hnoCross : ∀ e ∈ H.edges, Disjoint e ∅ →
      ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → ¬Disjoint e (P r₁) → Disjoint e (P r₂) := by
    intro e he _ r₁ r₂ hne hnd
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    -- An edge `{i, finAdd i 1}` has `dist (finAdd i 1) = (dist i + 1) % K`, so it can only jump between
    -- `(0, dist d)` and `(dist d, K)` if one endpoint has `dist ∈ {0, dist d}` (i.e. `k` or `d`, neither in `P r`)!
    have hstep : dist (finAdd i 1) = (dist i + 1) % K := by
      dsimp [dist, finAdd]
      have h1 : (i.1 + 1) % K + K - k.1 = (i.1 + 1) % K + (K - k.1) := by omega
      have h2 : i.1 + K - k.1 = i.1 + (K - k.1) := by omega
      rw [h1, h2, Nat.mod_add_mod, Nat.mod_add_mod]
      congr 1; omega
    have hnot_both : ∀ x ∈ cycleEdge K hK i, ∀ y ∈ cycleEdge K hK i,
        ¬(x ∈ P 0 ∧ y ∈ P 1) := by
      intro x hx y hy ⟨hx0, hy1⟩
      dsimp only [P] at hx0 hy1
      simp only [Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero] at hx0 hy1
      have hx_lt := (Finset.mem_filter.mp hx0).2.2
      have hx_pos := (Finset.mem_filter.mp hx0).2.1
      have hy_gt := (Finset.mem_filter.mp hy1).2
      have hy_ltK : dist y < K := Nat.mod_lt _ (by omega)
      rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
      · omega
      · rw [Finset.mem_singleton] at hy'; subst hy'
        change dist (finAdd x 1) > dist d at hy_gt
        rw [hstep] at hy_gt
        rw [Nat.mod_eq_of_lt (by omega)] at hy_gt; omega
      · rw [Finset.mem_singleton] at hx'; subst hx'
        change dist (finAdd y 1) < dist d at hx_lt
        rw [hstep] at hx_lt
        by_cases hyK : dist y + 1 < K
        · rw [Nat.mod_eq_of_lt hyK] at hx_lt; omega
        · have hyK1 : dist y + 1 = K := by omega
          rw [hyK1, Nat.mod_self] at hx_lt
          change 0 < dist (finAdd y 1) at hx_pos
          rw [hstep, hyK1, Nat.mod_self] at hx_pos; omega
      · rw [Finset.mem_singleton] at hx' hy'; subst hx' hy'; omega
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxe, hxr1⟩
    rw [Finset.disjoint_left]
    intro y hye hyr2
    fin_cases r₁ <;> fin_cases r₂
    · exact hne rfl
    · exact hnot_both x hxe y hye ⟨hxr1, hyr2⟩
    · exact hnot_both y hye x hxe ⟨hyr2, hxr1⟩
    · exact hne rfl
  have hE0_empty : (Finset.univ.filter fun e : ↥H.edges =>
      Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k} ∧ ∀ r : Fin 2, Disjoint e.1 (P r)) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and]
    intro _ hnd hall
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxe, hxk⟩
    rw [Finset.mem_singleton] at hxk; subst x
    rcases Finset.mem_image.mp e.2 with ⟨i, _, heq⟩
    have hki : k ∈ cycleEdge K hK i := heq ▸ hxe
    rcases (cycleEdge_mem_iff K hK k i).mp hki with rfl | rfl
    · have h0 := hall 0; rw [← heq] at h0
      exact Finset.disjoint_left.mp h0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (by
          dsimp only [P]; simp only [Fin.val_zero, ↓reduceIte]
          refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hd1.symm, Finset.mem_univ _⟩, ?_, ?_⟩
          · change 0 < dist (finAdd i 1); omega
          · change dist (finAdd i 1) < dist d; omega)
    · have h1 := hall 1; rw [← heq] at h1
      exact Finset.disjoint_left.mp h1 (Finset.mem_insert_self _ _)
        (by
          dsimp only [P]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by
            intro h; apply hd_prev; rw [← h]; ext; dsimp [finSub]; rw [Nat.mod_eq_of_lt (by omega : 1 < K)], Finset.mem_univ _⟩, by omega⟩)
  -- Apply `thm_separator_sm_comm` with `m = 2, S = S' = {k}, C = ∅`!
  have hsm := thm_separator_sm_comm (K := K) (U := K - 1) (T := 0) (H := H)
    (by omega) (by omega) sch hvalid A ∅ {k} {k} hA (by simp)
    (by rw [Finset.sdiff_empty, Finset.singleton_subset_iff]; exact hkA) (Finset.singleton_nonempty k)
    Finset.Subset.rfl (by simpa using hA) (by omega) P hPne hPdisj hPunion hnoCross
    (fun _ => ∅) (fun _ _ _ => Finset.disjoint_empty_left _)
    (by rw [hE0_empty]; ext e; simp)
  dsimp only at hsm
  rw [Finset.card_singleton] at hsm
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.cast_one, one_mul, Nat.cast_ofNat] at hsm
  -- Bound `HqCond (XSet {k}, YSet A {k}) B ≤ HqCond (X k) (XSet (A.erase k)) + Hq (Y A k)`!
  have hU'_le : HqCond sch.q sch.dist
      (fun ω => (sch.XSet {k} ω, sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω))
      (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))) ≤
      HqCond sch.q sch.dist (sch.X k) (sch.XSet (A.erase k)) + Hq sch.q sch.dist (sch.Y A hA k hkA) := by
    unfold HqCond Hq
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
    have hc := H2Cond_pair_left sch.dist (sch.XSet {k})
      (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA))
      (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)))
    have hY : H2Cond sch.dist (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA))
        (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))) ≤
        H2 sch.dist (sch.Y A hA k hkA) := by
      have h1 := H2Cond_le sch.dist (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA))
        (fun ω => (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)))
      have h2 : H2 sch.dist (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA)) ≤
          H2 sch.dist (sch.Y A hA k hkA) := by
        have h := H2_comp_le sch.dist (sch.Y A hA k hkA) (fun y (x : ↥({k} : Finset (Fin K))) => (Finset.mem_singleton.mp x.2).symm ▸ y)
        have hcomp : ((fun y (x : ↥({k} : Finset (Fin K))) => (Finset.mem_singleton.mp x.2).symm ▸ y) ∘ sch.Y A hA k hkA) =
            sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) := by
          funext ω x; rcases x with ⟨x, hx⟩; have hxk := Finset.mem_singleton.mp hx; subst hxk; rfl
        rw [hcomp] at h; exact h
      linarith
    have hX : H2Cond sch.dist (sch.XSet {k})
        (fun ω => (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω,
          (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)))) ≤
        H2Cond sch.dist (sch.X k) (sch.XSet (A.erase k)) := by
      have hleft := H2Cond_left_eq_of_bij sch.dist (sch.XSet {k}) (sch.X k)
        (fun ω => (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω,
          (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))))
        (fun f => f ⟨k, Finset.mem_singleton_self _⟩)
        (fun x (u : ↥({k} : Finset (Fin K))) => (Finset.mem_singleton.mp u.2).symm ▸ x)
        rfl (by funext ω u; rcases u with ⟨u, hu⟩; have huk := Finset.mem_singleton.mp hu; subst huk; rfl)
      rw [hleft]
      have hmemP : ∀ u : ↥(A.erase k), ∃ r : Fin 2, u.1 ∈ P r := by
        intro u
        have hu1 : u.1 ∈ (A \ ∅) \ {k} := by
          rw [Finset.sdiff_empty, Finset.mem_sdiff, Finset.mem_singleton]
          exact ⟨(Finset.mem_erase.mp u.2).2, (Finset.mem_erase.mp u.2).1⟩
        rw [← hPunion] at hu1
        rcases Finset.mem_biUnion.mp hu1 with ⟨r, _, hr⟩
        exact ⟨r, hr⟩
      let projX : ((∀ u : ↥({k} : Finset (Fin K)), sch.YType A hA u.1) ×
          (((∀ _ : ↥(∅ : Finset (Fin K)), Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges ∅}, sch.KeyType e.1)) ×
           (∀ r : Fin 2, (∀ u : ↥(P r), sch.XType u.1) × (∀ u : ↥(P r), sch.YType A hA u.1)))) →
          (∀ u : ↥(A.erase k), sch.XType u.1) :=
        fun p u => (p.2.2 (Classical.choose (hmemP u))).1 ⟨u.1, Classical.choose_spec (hmemP u)⟩
      have hcX : projX ∘
          (fun ω => (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω,
            (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω)))) =
          sch.XSet (A.erase k) := rfl
      rw [← hcX]
      exact H2Cond_comp_right_le sch.dist (sch.X k)
        (fun ω => (sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω,
          (sch.D ∅ ω, fun r => (sch.XSet (P r) ω, sch.YSet A (P r) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hx⟩)).1).1) ω))))
        projX
    linarith
  -- For `r = 0`: `eprev ∈ Esc \ Er 0`, so the `r = 0` term is `≤ HqCond (W k) (X k, Z eprev)`!
  -- For `r = 1`: `ek ∈ Esc \ Er 1`, so the `r = 1` term is `≤ HqCond (W k) (X k, Z ek)`!
  have heprev_in : eprev ∈ (Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
      ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 0)) ∪ ∅) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _,
      Finset.not_disjoint_iff.mpr ⟨k, (cycleEdge_mem_iff K hK k (finSub k 1)).mpr (Or.inr rfl), Finset.mem_singleton_self _⟩⟩, ?_⟩
    rw [Finset.union_empty, Finset.mem_filter]; intro ⟨_, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxe, hxP0⟩
    dsimp only [P] at hxP0; simp only [Fin.val_zero, ↓reduceIte] at hxP0
    have hx_lt := (Finset.mem_filter.mp hxP0).2.2
    have hx_pos := (Finset.mem_filter.mp hxP0).2.1
    rcases (cycleEdge_mem_iff K hK x (finSub k 1)).mp hxe with h1 | h2
    · rw [← h1] at hx_lt; omega
    · have hxk : x = k := by
        have h3 := congrArg Fin.val h2; dsimp [finSub] at h3
        have h4 : k.1 % K = x.1 % K := Nat.ModEq.add_right_cancel' (K - 1 % K) (by exact h3)
        rw [Nat.mod_eq_of_lt k.2, Nat.mod_eq_of_lt x.2] at h4; exact Fin.ext h4.symm
      subst hxk; omega
  have hek_in : ek ∈ (Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
      ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 1)) ∪ ∅) := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.disjoint_empty_right _,
      Finset.not_disjoint_iff.mpr ⟨k, (cycleEdge_mem_iff K hK k k).mpr (Or.inl rfl), Finset.mem_singleton_self _⟩⟩, ?_⟩
    rw [Finset.union_empty, Finset.mem_filter]; intro ⟨_, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hxe, hxP1⟩
    dsimp only [P] at hxP1; simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hxP1
    have hx_gt := (Finset.mem_filter.mp hxP1).2
    rcases Finset.mem_insert.mp hxe with rfl | h2
    · omega
    · rw [Finset.mem_singleton] at h2; subst h2
      change dist d < dist (finAdd k 1) at hx_gt; omega
  have hterm0 : HqCond sch.q sch.dist (sch.WSet {k})
      (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {k} ω, sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 0)) ∪ ∅)) ω)) ≤
      HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z eprev ω)) := by
    unfold HqCond; apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
    have hleft := H2Cond_left_eq_of_bij sch.dist (sch.WSet {k}) (sch.W k)
      (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {k} ω, sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 0)) ∪ ∅)) ω))
      (fun f => f ⟨k, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
      (by funext ω u; rcases u with ⟨u, hu⟩; have huk := Finset.mem_singleton.mp hu; subst huk; rfl)
    rw [hleft]
    exact H2Cond_comp_right_le sch.dist (sch.W k)
      (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {k} ω, sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 0)) ∪ ∅)) ω))
      (fun p => (p.2.1.1 ⟨k, Finset.mem_singleton_self _⟩, p.2.2 ⟨eprev, heprev_in⟩))
  have hterm1 : HqCond sch.q sch.dist (sch.WSet {k})
      (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {k} ω, sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 1)) ∪ ∅)) ω)) ≤
      HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z ek ω)) := by
    unfold HqCond; apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
    have hleft := H2Cond_left_eq_of_bij sch.dist (sch.WSet {k}) (sch.W k)
      (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {k} ω, sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 1)) ∪ ∅)) ω))
      (fun f => f ⟨k, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
      (by funext ω u; rcases u with ⟨u, hu⟩; have huk := Finset.mem_singleton.mp hu; subst huk; rfl)
    rw [hleft]
    exact H2Cond_comp_right_le sch.dist (sch.W k)
      (fun ω => ((sch.D ∅ ω, fun q => (sch.XSet (P q) ω, sch.YSet A (P q) hA (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hPunion ▸ Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ _, hx⟩)).1).1) ω)),
        (sch.XSet {k} ω, sch.YSet A {k} hA (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hkA) ω),
        restrictTuple (fun e ω => sch.Z e ω)
          ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}) \
            ((Finset.univ.filter fun e : ↥H.edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter (fun e => ¬Disjoint e.1 (P 1)) ∪ ∅)) ω))
      (fun p => (p.2.1.1 ⟨k, Finset.mem_singleton_self _⟩, p.2.2 ⟨ek, hek_in⟩))
  rw [Fin.sum_univ_two] at hsm
  linarith

/-- Keep-`k` on a cycle edge: `H_q(W_k | X_k, Z_{e_k}) ≤ R_2 L` and `H_q(W_k | X_k, Z_{e_{k-1}}) ≤ R_2 L`. -/
lemma cycle_keep_edge (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.cycleGraph K hK).edges → ℝ}
    (hach : sch.AchievesRates R1 R2 Re) (k : Fin K) :
    letI : NeZero K := ⟨by omega⟩
    let H := Hypergraph.cycleGraph K hK
    HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK k) ω)) ≤ R2 * (sch.L : ℝ) ∧
    HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK (finSub k 1)) ω)) ≤ R2 * (sch.L : ℝ) := by
  classical
  haveI : NeZero K := ⟨by omega⟩
  intro H
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  constructor
  · -- Drop `finSub k 1`: `Eic \ P` contains only `cycleEdgeSub k`!
    let A : Finset (Fin K) := Finset.univ.erase (finSub k 1)
    have hA_card : A.card = K - 1 := by
      dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hkA : k ∈ A := Finset.mem_erase.mpr ⟨by
      intro h; have h1 := congrArg Fin.val h; dsimp [finSub] at h1
      rw [Nat.mod_eq_of_lt (by omega : 1 < K)] at h1
      by_cases hk0 : k.1 = 0
      · rw [hk0] at h1; simp [Nat.mod_eq_of_lt (by omega : K - 1 < K)] at h1; omega
      · have hkpos : 1 ≤ k.1 := by omega
        have : k.1 + (K - 1) = (k.1 - 1) + K := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < K)] at h1; omega, Finset.mem_univ _⟩
    have hkeep := sch.keep_i_bound hvalid.1 ∅ k (Finset.notMem_empty _) A hA_card (by simpa using hkA)
    dsimp only at hkeep
    have hYrate : Hq sch.q sch.dist (sch.Y A (le_of_eq hA_card.symm) k hkA) ≤ R2 * (sch.L : ℝ) :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 A (le_of_eq hA_card.symm) k hkA)
    -- Every edge in `Eic \ P` equals `cycleEdgeSub K hK k`!
    have hsub : ((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
        (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k}) ⊆
        {cycleEdgeSub K hK k} := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      have hke : k ∈ e.1 := (Finset.mem_filter.mp he1).2.2
      rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, rfl⟩
      rcases (cycleEdge_mem_iff K hK k i).mp hke with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exfalso; apply he2
        refine Finset.mem_filter.mpr ⟨he1, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, A, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hx, hne⟩
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact False.elim (hne rfl)
          · rw [Finset.mem_singleton] at h2; rw [h2]
            ext; dsimp [finSub]
            rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : k.1 + (K - 1) + 1 = k.1 + K := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
        · rintro hx; subst x
          exact ⟨(cycleEdge_mem_iff K hK k (finSub k 1)).mpr (Or.inr rfl), (Finset.mem_erase.mp hkA).1⟩
    unfold HqCond at hkeep ⊢
    have hle : H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK k) ω)) ≤
        H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.D ∅ ω,
          restrictTuple (fun e ω => sch.Z e ω)
            (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k})) ω)) := by
      let proj : (sch.XType k × sch.KeyType (cycleEdgeSub K hK k)) →
          (sch.XType k ×
           (((∀ _ : ↥(∅ : Finset (Fin K)), Fin sch.L → sch.F) ×
             (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges ∅}, sch.KeyType e.1)) ×
            (∀ e : ↥(((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k})),
              sch.KeyType e.1))) :=
        fun p => (p.1,
          ((fun u => False.elim (Finset.notMem_empty u.1 u.2),
            fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))),
           fun e => cast (congrArg sch.KeyType (Finset.mem_singleton.mp (hsub e.2)).symm) p.2))
      have hcomp : proj ∘ (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK k) ω)) =
          fun ω => (sch.X k ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω)
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
                (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k})) ω) := by
        funext ω; refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
          (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _)))) (funext fun e => ?_))
        rcases e with ⟨e, he⟩; have h1 := Finset.mem_singleton.mp (hsub he); subst h1; rfl
      rw [← hcomp]
      exact H2Cond_comp_right_le sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK k) ω)) proj
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hqpos)
    linarith
  · -- Drop `finAdd k 1`: `Eic \ P` contains only `cycleEdgeSub (finSub k 1)`!
    let A : Finset (Fin K) := Finset.univ.erase (finAdd k 1)
    have hA_card : A.card = K - 1 := by
      dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hkA : k ∈ A := Finset.mem_erase.mpr ⟨fun h => finAdd_ne_of_lt k (b := 0) (c := 1) (by omega) (by omega) (by rw [finAdd_zero]; exact h), Finset.mem_univ _⟩
    have hkeep := sch.keep_i_bound hvalid.1 ∅ k (Finset.notMem_empty _) A hA_card (by simpa using hkA)
    dsimp only at hkeep
    have hYrate : Hq sch.q sch.dist (sch.Y A (le_of_eq hA_card.symm) k hkA) ≤ R2 * (sch.L : ℝ) :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 A (le_of_eq hA_card.symm) k hkA)
    have hsub : ((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
        (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k}) ⊆
        {cycleEdgeSub K hK (finSub k 1)} := by
      intro e he
      rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
      have hke : k ∈ e.1 := (Finset.mem_filter.mp he1).2.2
      rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, rfl⟩
      rcases (cycleEdge_mem_iff K hK k i).mp hke with rfl | rfl
      · exfalso; apply he2
        refine Finset.mem_filter.mpr ⟨he1, ?_⟩
        ext x; simp only [Finset.mem_inter, Finset.mem_singleton, A, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hx, hne⟩
          rcases Finset.mem_insert.mp hx with rfl | h2
          · rfl
          · rw [Finset.mem_singleton] at h2; exact False.elim (hne h2)
        · rintro rfl
          exact ⟨Finset.mem_insert_self _ _, (Finset.mem_erase.mp hkA).1⟩
      · exact Finset.mem_singleton_self _
    unfold HqCond at hkeep ⊢
    have hle : H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK (finSub k 1)) ω)) ≤
        H2Cond sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.D ∅ ω,
          restrictTuple (fun e ω => sch.Z e ω)
            (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k})) ω)) := by
      let proj : (sch.XType k × sch.KeyType (cycleEdgeSub K hK (finSub k 1))) →
          (sch.XType k ×
           (((∀ _ : ↥(∅ : Finset (Fin K)), Fin sch.L → sch.F) ×
             (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges ∅}, sch.KeyType e.1)) ×
            (∀ e : ↥(((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k})),
              sch.KeyType e.1))) :=
        fun p => (p.1,
          ((fun u => False.elim (Finset.notMem_empty u.1 u.2),
            fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _))),
           fun e => cast (congrArg sch.KeyType (Finset.mem_singleton.mp (hsub e.2)).symm) p.2))
      have hcomp : proj ∘ (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK (finSub k 1)) ω)) =
          fun ω => (sch.X k ω, sch.D ∅ ω,
            restrictTuple (fun e ω => sch.Z e ω)
              (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1) \
                (((Finset.univ : Finset ↥H.edges).filter fun e => Disjoint e.1 ∅ ∧ k ∈ e.1).filter fun e => e.1 ∩ A = {k})) ω) := by
        funext ω; refine Prod.ext rfl (Prod.ext (Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
          (funext fun e => False.elim ((Finset.mem_filter.mp e.2).2 (Finset.disjoint_empty_right _)))) (funext fun e => ?_))
        rcases e with ⟨e, he⟩; have h1 := Finset.mem_singleton.mp (hsub he); subst h1; rfl
      rw [← hcomp]
      exact H2Cond_comp_right_le sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK (finSub k 1)) ω)) proj
    have hdiv := div_le_div_of_nonneg_right hle (le_of_lt hqpos)
    linarith

/-- **Theorem 6, Part 3 (Eq. (17)): Cycle communication and single-edge key tradeoffs.** -/
theorem thm_separator_cycle_eq17 (K : ℕ) (hK : 4 ≤ K)
    (sch : SecAggScheme (Hypergraph.cycleGraph K hK) (K - 1) 0) (hvalid : sch.IsValid)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.cycleGraph K hK).edges → ℝ}
    (hach : sch.AchievesRates R1 R2 Re) :
    R1 + 3 * R2 ≥ 3 ∧ ∀ e : ↥(Hypergraph.cycleGraph K hK).edges, Re e + R2 ≥ 2 := by
  classical
  haveI : NeZero K := ⟨by omega⟩
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  constructor
  · -- `R1 + 3 R2 ≥ 3` from `cycle_single_cut_bound` at `k = 0, d = 2`!
    let k0 : Fin K := ⟨0, by omega⟩
    let d0 : Fin K := ⟨2, by omega⟩
    have hcut := cycle_single_cut_bound K hK sch hvalid k0 d0
      (by intro h; have := congrArg Fin.val h; dsimp [k0, d0] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [k0, d0] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
      (by intro h; have := congrArg Fin.val h; dsimp [k0, d0] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    dsimp only at hcut
    have hkeep := cycle_keep_edge K hK sch hvalid hach k0
    have hX : HqCond sch.q sch.dist (sch.X k0) (sch.XSet ((Finset.univ.erase d0).erase k0)) ≤ R1 * (sch.L : ℝ) := by
      have h1 : HqCond sch.q sch.dist (sch.X k0) (sch.XSet ((Finset.univ.erase d0).erase k0)) ≤ Hq sch.q sch.dist (sch.X k0) :=
        div_le_div_of_nonneg_right (H2Cond_le sch.dist _ _) (le_of_lt hqpos)
      have h2 := (div_le_iff₀ hLpos).mp (hach.2.1 k0)
      linarith
    have hY : Hq sch.q sch.dist (sch.Y (Finset.univ.erase d0) (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin])
        k0 (Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; dsimp [k0, d0] at this; omega, Finset.mem_univ _⟩)) ≤ R2 * (sch.L : ℝ) :=
      (div_le_iff₀ hLpos).mp (hach.2.2.1 _ _ _ _)
    have hmul : 3 * (sch.L : ℝ) ≤ (R1 + 3 * R2) * (sch.L : ℝ) := by linarith
    exact le_of_mul_le_mul_right hmul hLpos
  · -- `Re e + R2 ≥ 2` from `thm_separator_smj_key` with `S = {k}, d = k + 2, J = {0}`!
    intro e
    rcases (cycleEdgeSub_bijective K hK).2 e with ⟨k, rfl⟩
    let d : Fin K := finAdd k 2
    let A : Finset (Fin K) := Finset.univ.erase d
    have hA : K - 1 ≤ A.card := by
      dsimp only [A]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hd0 : d ≠ k := fun h => finAdd_ne_of_lt k (b := 0) (c := 2) (by omega) (by omega) (by rw [finAdd_zero]; exact h.symm)
    have hd1 : d ≠ finAdd k 1 := fun h => finAdd_ne_of_lt k (b := 1) (c := 2) (by omega) (by omega) h.symm
    let P : Fin 2 → Finset (Fin K) := fun r =>
      if r.1 = 0 then {finAdd k 1} else (A.erase k).erase (finAdd k 1)
    have hkA : k ∈ A := Finset.mem_erase.mpr ⟨hd0.symm, Finset.mem_univ _⟩
    have hk1A : finAdd k 1 ∈ A := Finset.mem_erase.mpr ⟨hd1.symm, Finset.mem_univ _⟩
    have hk1_ne_k : finAdd k 1 ≠ k := fun h => finAdd_ne_of_lt k (b := 0) (c := 1) (by omega) (by omega) (by rw [finAdd_zero]; exact h.symm)
    have hPne : ∀ r : Fin 2, (P r).Nonempty := by
      intro r; fin_cases r
      · exact Finset.singleton_nonempty _
      · dsimp only [P]; simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
        refine ⟨finSub k 1, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩⟩⟩
        · intro h
          have h1 : finAdd (finSub k 1) 0 = finAdd (finSub k 1) 2 := by
            calc finAdd (finSub k 1) 0 = finSub k 1 := finAdd_zero _
              _ = finAdd k 1 := h
              _ = finAdd (finSub k 1) 2 := by
                ext; dsimp [finAdd, finSub]
                rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
                have : k.1 + (K - 1) + 2 = k.1 + 1 + K := by omega
                rw [this, Nat.add_mod_right]
          exact finAdd_ne_of_lt (finSub k 1) (by omega) (by omega) h1
        · intro h
          have h1 : finAdd (finSub k 1) 0 = finAdd (finSub k 1) 1 := by
            calc finAdd (finSub k 1) 0 = finSub k 1 := finAdd_zero _
              _ = k := h
              _ = finAdd (finSub k 1) 1 := by
                ext; dsimp [finAdd, finSub]
                rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
                have : k.1 + (K - 1) + 1 = k.1 + K := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
          exact finAdd_ne_of_lt (finSub k 1) (by omega) (by omega) h1
        · intro h
          have h1 : finAdd (finSub k 1) 0 = finAdd (finSub k 1) 3 := by
            calc finAdd (finSub k 1) 0 = finSub k 1 := finAdd_zero _
              _ = d := h
              _ = finAdd (finSub k 1) 3 := by
                ext; dsimp [finAdd, finSub, d]
                rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
                have : k.1 + (K - 1) + 3 = k.1 + 2 + K := by omega
                rw [this, Nat.add_mod_right]
          exact finAdd_ne_of_lt (finSub k 1) (by omega) (by omega) h1
    have hPdisj : ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → Disjoint (P r₁) (P r₂) := by
      intro r₁ r₂ hne; fin_cases r₁ <;> fin_cases r₂
      · exact False.elim (hne rfl)
      · exact Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
      · exact Finset.disjoint_singleton_right.mpr (Finset.notMem_erase _ _)
      · exact False.elim (hne rfl)
    have hPunion : Finset.univ.biUnion P = (A \ ∅) \ {k} := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.sdiff_empty,
        Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨r, hr⟩; fin_cases r
        · dsimp only [P] at hr; simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton] at hr
          subst hr; exact ⟨hk1A, hk1_ne_k⟩
        · dsimp only [P] at hr; simp only [Fin.val_one, one_ne_zero, ↓reduceIte] at hr
          exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2, (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1⟩
      · rintro ⟨hxA, hxk⟩
        by_cases hx1 : x = finAdd k 1
        · exact ⟨0, Finset.mem_singleton.mpr hx1⟩
        · exact ⟨1, Finset.mem_erase.mpr ⟨hx1, Finset.mem_erase.mpr ⟨hxk, hxA⟩⟩⟩
    have hnoCross : ∀ e ∈ (Hypergraph.cycleGraph K hK).edges, Disjoint e ∅ →
        ∀ r₁ r₂ : Fin 2, r₁ ≠ r₂ → ¬Disjoint e (P r₁) → Disjoint e (P r₂) := by
      intro e he _ r₁ r₂ hne hnd
      rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
      have hnot : ∀ x ∈ cycleEdge K hK i, ∀ y ∈ cycleEdge K hK i, ¬(x ∈ P 0 ∧ y ∈ P 1) := by
        intro x hx y hy ⟨hx0, hy1⟩
        dsimp only [P] at hx0 hy1; simp only [Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte] at hx0 hy1
        rw [Finset.mem_singleton] at hx0; subst hx0
        rcases (cycleEdge_mem_iff K hK (finAdd k 1) i).mp hx with rfl | hi
        · -- `i = finAdd k 1`, so edge is `{finAdd k 1, finAdd k 2} = {finAdd k 1, d}`!
          rcases Finset.mem_insert.mp hy with rfl | h2
          · exact (Finset.mem_erase.mp hy1).1 rfl
          · rw [Finset.mem_singleton] at h2
            have hyd : y = d := by
              rw [h2]; ext; dsimp [finAdd, d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hy1).2).2).1 hyd
        · -- `i = finSub (finAdd k 1) 1 = k`, so edge is `{k, finAdd k 1}`!
          have hik : i = k := by
            rw [hi]; ext; dsimp [finSub, finAdd]
            rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : k.1 + 1 + (K - 1) = k.1 + K := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
          subst hik
          rcases Finset.mem_insert.mp hy with rfl | h2
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hy1).2).1 rfl
          · rw [Finset.mem_singleton] at h2; exact (Finset.mem_erase.mp hy1).1 h2
      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, hxe, hxr1⟩
      rw [Finset.disjoint_left]; intro y hye hyr2
      fin_cases r₁ <;> fin_cases r₂
      · exact hne rfl
      · exact hnot x hxe y hye ⟨hxr1, hyr2⟩
      · exact hnot y hye x hxe ⟨hyr2, hxr1⟩
      · exact hne rfl
    have hsmj := thm_separator_smj_key sch hvalid hach A ∅ {k} hA (by simp)
      (by rw [Finset.sdiff_empty, Finset.singleton_subset_iff]; exact hkA) (Finset.singleton_nonempty k)
      (by omega) P hPne hPdisj hPunion hnoCross {0} (Finset.singleton_nonempty _)
      (by intro h; have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h ▸ Finset.mem_univ _; simp at h1)
      ∅ (fun _ h => False.elim (Finset.notMem_empty _ h))
    dsimp only at hsmj
    -- Show `EJ' = {cycleEdgeSub K hK k}`!
    have hEJ_eq : (∅ ∪ ({0} : Finset (Fin 2)).biUnion fun r =>
        (Finset.univ.filter fun e : ↥(Hypergraph.cycleGraph K hK).edges => Disjoint e.1 ∅ ∧ ¬Disjoint e.1 {k}).filter
          fun e => ¬Disjoint e.1 (P r)) = {cycleEdgeSub K hK k} := by
      ext e; simp only [Finset.empty_union, Finset.singleton_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.disjoint_empty_right, Finset.mem_singleton]
      constructor
      · rintro ⟨hnd1, hnd2⟩
        rcases (cycleEdgeSub_bijective K hK).2 e with ⟨i, rfl⟩
        rw [Finset.not_disjoint_iff] at hnd1 hnd2
        rcases hnd1 with ⟨x, hxe, hxk⟩; rw [Finset.mem_singleton] at hxk; subst x
        rcases hnd2 with ⟨y, hye, hy1⟩; dsimp only [P] at hy1; simp only [Fin.val_zero, ↓reduceIte, Finset.mem_singleton] at hy1; subst y
        rcases (cycleEdge_mem_iff K hK k i).mp hxe with rfl | rfl
        · rfl
        · exfalso
          rcases Finset.mem_insert.mp hye with h1 | h2
          · have hA : finAdd (finSub k 1) 0 = finAdd (finSub k 1) 2 := by
              calc finAdd (finSub k 1) 0 = finSub k 1 := finAdd_zero _
                _ = finAdd k 1 := h1.symm
                _ = finAdd (finSub k 1) 2 := by
                  ext; dsimp [finAdd, finSub]
                  rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
                  have : k.1 + (K - 1) + 2 = k.1 + 1 + K := by omega
                  rw [this, Nat.add_mod_right]
            exact finAdd_ne_of_lt (finSub k 1) (by omega) (by omega) hA
          · rw [Finset.mem_singleton] at h2
            have hA : finAdd k 0 = finAdd k 1 := by
              calc finAdd k 0 = k := finAdd_zero _
                _ = finAdd (finSub k 1) 1 := by
                  ext; dsimp [finAdd, finSub]
                  rw [Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_add_mod]
                  have : k.1 + (K - 1) + 1 = k.1 + K := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
                _ = finAdd k 1 := h2.symm
            exact finAdd_ne_of_lt k (by omega) (by omega) hA
      · rintro rfl
        exact ⟨Finset.not_disjoint_iff.mpr ⟨k, Finset.mem_insert_self _ _, Finset.mem_singleton_self _⟩,
               Finset.not_disjoint_iff.mpr ⟨finAdd k 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_singleton_self _⟩⟩
    rw [hEJ_eq, Finset.sum_singleton, Finset.card_singleton, Finset.card_singleton] at hsmj
    have hkeep := (cycle_keep_edge K hK sch hvalid hach k).1
    have hW_le : HqCond sch.q sch.dist (sch.WSet {k})
        (fun ω => (sch.XSet {k} ω, sch.D ∅ ω, restrictTuple (fun e ω => sch.Z e ω) {cycleEdgeSub K hK k} ω)) ≤
        HqCond sch.q sch.dist (sch.W k) (fun ω => (sch.X k ω, sch.Z (cycleEdgeSub K hK k) ω)) := by
      unfold HqCond; apply div_le_div_of_nonneg_right _ (le_of_lt hqpos)
      have hleft := H2Cond_left_eq_of_bij sch.dist (sch.WSet {k}) (sch.W k)
        (fun ω => (sch.XSet {k} ω, sch.D ∅ ω, restrictTuple (fun e ω => sch.Z e ω) {cycleEdgeSub K hK k} ω))
        (fun f => f ⟨k, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
        (by funext ω u; rcases u with ⟨u, hu⟩; have huk := Finset.mem_singleton.mp hu; subst huk; rfl)
      rw [hleft]
      exact H2Cond_comp_right_le sch.dist (sch.W k)
        (fun ω => (sch.XSet {k} ω, sch.D ∅ ω, restrictTuple (fun e ω => sch.Z e ω) {cycleEdgeSub K hK k} ω))
        (fun p => (p.1 ⟨k, Finset.mem_singleton_self _⟩, p.2.2 ⟨cycleEdgeSub K hK k, Finset.mem_singleton_self _⟩))
    have hdiv : (1 / (sch.L : ℝ)) * HqCond sch.q sch.dist (sch.WSet {k})
        (fun ω => (sch.XSet {k} ω, sch.D ∅ ω, restrictTuple (fun e ω => sch.Z e ω) {cycleEdgeSub K hK k} ω)) ≤ R2 := by
      calc (1 / (sch.L : ℝ)) * _ ≤ (1 / (sch.L : ℝ)) * (R2 * (sch.L : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans hW_le hkeep) (by positivity)
        _ = R2 := by field_simp
    norm_num at hsmj
    rw [one_div] at hdiv
    linarith

end CycleConverses

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
