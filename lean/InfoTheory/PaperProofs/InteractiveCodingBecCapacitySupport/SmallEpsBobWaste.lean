import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.SmallEpsLemma7Combine

open Filter Set
open scoped BigOperators Classical Topology

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Theorem 3, Step 1: Bob-Side Single-Slot Waste Bound (`main.tex` eq. (505) & (509)) -/

/-- Single-slot entropy drop `δ_{k, t}(xy) = H_k(t) - H_k(t + 1)` at slot `t` for path bit `k`. -/
noncomputable def deltaBit {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (t : ℕ) (xy : TreeInput T 0 × TreeInput T 1) : ℝ :=
  bitCondEntropy s k t ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s t xy) -
  bitCondEntropy s k (t + 1) ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le) (transcriptBefore s (t + 1) xy)

/-- Minority probability `Q_m(t)(xy) = min(q, 1 - q)` of path bit `m` before slot `t`. -/
noncomputable def bitMinProb {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (t : ℕ) (xy : TreeInput T 0 × TreeInput T 1) : ℝ :=
  min (bitCondProb s m t ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s t xy))
      (1 - bitCondProb s m t ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le) (transcriptBefore s t xy))

/-- Cumulative minority sum `S_{< m₀}(t)(xy) = ∑_{m < m₀, m even} Q_m(t)(xy)`. -/
noncomputable def aliceMinoritySumBefore {T N : ℕ}
    (strat : OrderedStrategy (TreeInput T 0) (TreeInput T 1) T N)
    (e : Fin N → Bool) (tStar : Fin N) (t : ℕ) (xy : TreeInput T 0 × TreeInput T 1) : ℝ :=
  ∑ m : {m : Fin T // m.val % 2 = 0},
    if m.1.val < cutIdx strat e tStar xy then bitMinProb (strat.noiseless e) m.1 t xy else 0

/-- Symmetric twin of `path_determined_by_subtreeX`: given `m : Fin T`, `(V_{m-1} = v, B_m = b, X = x)`
and Bob's labels in `childSubtreeNodes T 1 m v b` uniquely determine the entire path `P`. -/
theorem path_determined_by_subtreeY {T : ℕ} (m : Fin T) (v : Fin m.val → Bool) (b : Bool)
    (xy1 xy2 : TreeInput T 0 × TreeInput T 1)
    (hX : xy1.1 = xy2.1)
    (hv1 : (treeProtocol T).prefix xy1.1 xy1.2 m.val m.isLt.le = v)
    (hv2 : (treeProtocol T).prefix xy2.1 xy2.2 m.val m.isLt.le = v)
    (hb1 : (treeProtocol T).transcript xy1.1 xy1.2 m = b)
    (hb2 : (treeProtocol T).transcript xy2.1 xy2.2 m = b)
    (hsub : ∀ u : childSubtreeNodes T 1 m v b, xy1.2.labels u.1 = xy2.2.labels u.1) :
    (treeProtocol T).transcript xy1.1 xy1.2 = (treeProtocol T).transcript xy2.1 xy2.2 := by
  funext k
  suffices hall : ∀ (n : ℕ) (k : Fin T), k.val = n →
      (treeProtocol T).transcript xy1.1 xy1.2 k = (treeProtocol T).transcript xy2.1 xy2.2 k from
    hall k.val k rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hkn
    by_cases hlt : k.val < m.val
    · have h1 := congrFun hv1 ⟨k.val, hlt⟩
      have h2 := congrFun hv2 ⟨k.val, hlt⟩
      have ht1 : (treeProtocol T).prefix xy1.1 xy1.2 m.val m.isLt.le ⟨k.val, hlt⟩ =
          (treeProtocol T).transcript xy1.1 xy1.2 k :=
        ((treeProtocol T).prefix_castLE xy1.1 xy1.2 m.isLt.le le_rfl ⟨k.val, hlt⟩).symm
      have ht2 : (treeProtocol T).prefix xy2.1 xy2.2 m.val m.isLt.le ⟨k.val, hlt⟩ =
          (treeProtocol T).transcript xy2.1 xy2.2 k :=
        ((treeProtocol T).prefix_castLE xy2.1 xy2.2 m.isLt.le le_rfl ⟨k.val, hlt⟩).symm
      rw [← ht1, ← ht2, h1, h2]
    · by_cases heq : k.val = m.val
      · have hkm : k = m := Fin.ext heq; rw [hkm, hb1, hb2]
      · have hgt : m.val < k.val := by omega
        have hpref : (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le =
                     (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
          funext i
          rw [← (treeProtocol T).prefix_castLE xy1.1 xy1.2 k.isLt.le le_rfl i,
              ← (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl i]
          exact ih i.val (hkn ▸ i.isLt) ⟨i.val, lt_trans i.isLt k.isLt⟩ rfl
        rw [(treeProtocol T).transcript_step xy1.1 xy1.2 k, (treeProtocol T).transcript_step xy2.1 xy2.2 k]
        have heq1 : (fun j : Fin k.val => (treeProtocol T).transcript xy1.1 xy1.2 (Fin.castLE k.isLt.le j)) =
            (treeProtocol T).prefix xy1.1 xy1.2 k.val k.isLt.le := by
          funext j; exact (treeProtocol T).prefix_castLE xy1.1 xy1.2 k.isLt.le le_rfl j
        have heq2 : (fun j : Fin k.val => (treeProtocol T).transcript xy2.1 xy2.2 (Fin.castLE k.isLt.le j)) =
            (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le := by
          funext j; exact (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl j
        rw [heq1, heq2, hpref]
        by_cases hev : k.val % 2 = 0
        · simp only [treeProtocol, hev, ↓reduceIte, ↓reduceDIte, hX]
        · have hodd : k.val % 2 = 1 := by omega
          simp only [treeProtocol, hodd, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]
          let node : TreeNode T 1 := ⟨⟨k, hodd⟩, (treeProtocol T).prefix xy2.1 xy2.2 k.val k.isLt.le⟩
          have hmem : node ∈ childSubtreeNodes T 1 m v b := by
            unfold childSubtreeNodes; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hgt, ?_, ?_⟩
            · dsimp only [node]
              have hc := (treeProtocol T).prefix_castLE xy2.1 xy2.2 k.isLt.le le_rfl ⟨m.val, hgt⟩
              rw [← hc]; exact hb2
            · intro i; dsimp only [node]
              have hc := (treeProtocol T).prefix_castLE xy2.1 xy2.2 hgt.le k.isLt.le i
              rw [hc]; exact congrFun hv2 i
          exact hsub ⟨node, hmem⟩

private lemma simultaneous_prefix_finset_rect {T N k j : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (hk : k ≤ T) (path : Fin k → Bool) (bits : DeliveredBefore mask j → Bool) :
    ∃ A : Finset (TreeInput T 0), ∃ B : Finset (TreeInput T 1),
      ∀ x y, ((treeProtocol T).prefix x y k hk, transcriptBefore s j (x, y)) = (path, bits) ↔
        x ∈ A ∧ y ∈ B := by
  obtain ⟨As, Bs, hrect⟩ := simultaneous_prefix_rectangle (treeProtocol T) s hk path bits
  refine ⟨Finset.univ.filter (· ∈ As), Finset.univ.filter (· ∈ Bs), fun x y => ?_⟩
  have hmem := Set.ext_iff.mp hrect (x, y)
  simp only [Set.mem_setOf_eq, Set.mem_prod, Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
  rw [Prod.mk.injEq]
  exact (and_congr Iff.rfl funext_iff).trans hmem

/-- **Single-step Bob data processing:** At an unerased Bob slot `t`, on any positive-probability
`(V_{m-1} = v, \Pi_{< t} = π)` fiber (for even `m`), the expected on-path `subtreeDeficitY` step
bounds the sum of `deltaBit` over all odd `k > m`. -/
theorem subtreeDeficitY_step_ge_sum_delta {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 0)
    (t : Fin N) (ht : mask t = false) (hB : s.schedule ⟨t, ht⟩ = true)
    (v : Fin m.val → Bool) (π : DeliveredBefore mask t.val → Bool)
    (hpos : 0 < ((treeLaw T).map fun xy =>
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t.val xy)).pmf (v, π)) :
    let g := fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t.val xy)
    let P := condDist ((treeLaw T).map fun xy => (xy, g xy)) (v, π)
    ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
      distExpect P (fun xy => deltaBit s k t.val xy) ≤
    distExpect P (fun xy =>
      subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) (t.val + 1) v (transcriptBefore s (t.val + 1) xy) -
      subtreeDeficitY s m ((treeProtocol T).transcript xy.1 xy.2 m) t.val v π) := by
  intro g P
  -- Obtain rectangle `A × B` for `(v, π)`:
  obtain ⟨A, B, hrect⟩ := simultaneous_prefix_finset_rect s m.isLt.le v π
  have hex0 : ∃ xy0, g xy0 = (v, π) := by
    by_contra hall; push Not at hall
    have h0 : ((treeLaw T).map g).pmf (v, π) = 0 := by
      simp only [ProbDist.map]; exact Finset.sum_eq_zero fun xy _ => by simp [hall xy]
    linarith
  obtain ⟨xy0, hxy0⟩ := hex0
  have hxy0_in : xy0.1 ∈ A ∧ xy0.2 ∈ B := (hrect xy0.1 xy0.2).mp hxy0
  have hA_ne : A.Nonempty := ⟨xy0.1, hxy0_in.1⟩
  have hB_ne : B.Nonempty := ⟨xy0.2, hxy0_in.2⟩
  -- `P` is literally `(uniformOn A hA_ne).prod (uniformOn B hB_ne)`!
  have hP_eq : P = (uniformOn A hA_ne).prod (uniformOn B hB_ne) := by
    have hcond := uniform_prod_cond_rectangle g (v, π) A B hrect hA_ne hB_ne
    exact hcond.2
  -- Notice: for EVERY fixed `x ∈ A`, let `b_x := (treeProtocol T).transcript x xy0.2 m = x.labels ⟨⟨m, hm⟩, v⟩`,
  -- and let `Py := uniformOn B hB_ne`.
  -- We prove the inequality POINTWISE for each `x ∈ A` (taking expectation over `y ~ Py`) and average over `x ∈ A`!
  have hper_x : ∀ x ∈ A,
      let b := x.labels ⟨⟨m, hm⟩, v⟩
      ∑ k ∈ Finset.univ.filter (fun k : Fin T => m.val < k.val ∧ k.val % 2 = 1),
        distExpect (uniformOn B hB_ne) (fun y => deltaBit s k t.val (x, y)) ≤
      distExpect (uniformOn B hB_ne) (fun y =>
        subtreeDeficitY s m b (t.val + 1) v (transcriptBefore s (t.val + 1) (x, y)) -
        subtreeDeficitY s m b t.val v π) := by
    intro x hxA b
    set Py := uniformOn B hB_ne
    -- Let `Mt : TreeInput T 1 → Bool` be Bob's bit at slot `t` (independent of `x` given `π` since `s.schedule ⟨t, ht⟩ = true`!):
    let Mt : TreeInput T 1 → Bool := fun y => s.transcript x y ⟨t, ht⟩
    let Ysub : TreeInput T 1 → (childSubtreeNodes T 1 m v b → Bool) := fun y u => y.labels u.1
    -- Step 1: Identify RHS with `shannonEntropy (Py.map Ysub) - condEntropy (Py.map (Ysub, Mt))`!
    -- Extend `π` by `u : Bool` at slot `t`:
    let π_ext (u : Bool) : DeliveredBefore mask (t.val + 1) → Bool := fun d =>
      if hlt : d.1.1.val < t.val then π ⟨d.1, hlt⟩ else u
    have htr_ext : ∀ y ∈ B, transcriptBefore s (t.val + 1) (x, y) = π_ext (Mt y) := by
      intro y hyB; funext d; dsimp only [π_ext]
      have hvp := (hrect x y).mpr ⟨hxA, hyB⟩
      by_cases hlt : d.1.1.val < t.val
      · rw [dif_pos hlt]; exact congrFun (congrArg Prod.snd hvp) ⟨d.1, hlt⟩
      · rw [dif_neg hlt]
        have hge : t.val ≤ d.1.1.val := Nat.le_of_not_lt hlt
        have hlt1 : d.1.1.val < t.val + 1 := d.2
        have hd_eq : d.1 = ⟨t, ht⟩ := Subtype.ext (Fin.ext (by change d.1.1.val = t.val; omega))
        show s.transcript x y d.1 = Mt y; rw [hd_eq]
    have hcd0 := condDist_treeLaw_snd s m.val m.isLt.le t.val v π A B hA_ne hB_ne hrect
      (fun y : TreeInput T 1 => fun u : childSubtreeNodes T 1 m v b => y.labels u.1)
    have hH0 : subtreeDeficitY s m b t.val v π =
        ((childSubtreeNodes T 1 m v b).card : ℝ) - shannonEntropy (Py.map Ysub) := by
      unfold subtreeDeficitY; dsimp only; rw [hcd0]
    have hH1 : distExpect Py (fun y => subtreeDeficitY s m b (t.val + 1) v (transcriptBefore s (t.val + 1) (x, y))) =
        ((childSubtreeNodes T 1 m v b).card : ℝ) - condEntropy (Py.map fun y => (Ysub y, Mt y)) := by
      rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]; unfold distExpect
      have hconst : ((childSubtreeNodes T 1 m v b).card : ℝ) =
          ∑ y, Py.pmf y * ((childSubtreeNodes T 1 m v b).card : ℝ) := by
        rw [← Finset.sum_mul, Py.sum_one, one_mul]
      rw [hconst, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      by_cases hyB : y ∈ B
      · rw [← mul_sub]; apply congrArg (Py.pmf y * ·); dsimp only
        have hπ1 := htr_ext y hyB; rw [hπ1]
        obtain ⟨A1, B1, hrect1⟩ := simultaneous_prefix_finset_rect s m.isLt.le v (π_ext (Mt y))
        have hv_xy : (treeProtocol T).prefix x y m.val m.isLt.le = v := (Prod.ext_iff.mp ((hrect x y).mpr ⟨hxA, hyB⟩)).1
        have hxy_in1 : x ∈ A1 ∧ y ∈ B1 := (hrect1 x y).mp (Prod.ext hv_xy hπ1)
        have hA1_ne : A1.Nonempty := ⟨x, hxy_in1.1⟩
        have hB1_ne : B1.Nonempty := ⟨y, hxy_in1.2⟩
        have hcd1 := condDist_treeLaw_snd s m.val m.isLt.le (t.val + 1) v (π_ext (Mt y)) A1 B1 hA1_ne hB1_ne hrect1
          (fun y' : TreeInput T 1 => fun u : childSubtreeNodes T 1 m v b => y'.labels u.1)
        have hB1_eq : ∀ y' : TreeInput T 1, y' ∈ B1 ↔ y' ∈ B ∧ Mt y' = Mt y := by
          intro y'; constructor
          · intro hy1
            have hvp1 := (hrect1 x y').mpr ⟨hxy_in1.1, hy1⟩
            have hv' : (treeProtocol T).prefix x y' m.val m.isLt.le = v := congrArg Prod.fst hvp1
            have htr1 : transcriptBefore s (t.val + 1) (x, y') = π_ext (Mt y) := congrArg Prod.snd hvp1
            have htr0 : transcriptBefore s t.val (x, y') = π := by
              funext d; have h := congrFun htr1 ⟨d.1, Nat.lt_succ_of_lt d.2⟩
              dsimp only [π_ext] at h; rw [dif_pos d.2] at h; exact h
            have hyB' : y' ∈ B := ((hrect x y').mp (Prod.ext hv' htr0)).2
            have hMy : Mt y' = Mt y := by
              have h := congrFun htr1 ⟨⟨t, ht⟩, Nat.lt_succ_self t.val⟩
              simpa [π_ext, Mt, transcriptBefore] using h
            exact ⟨hyB', hMy⟩
          · rintro ⟨hyB', hMy⟩
            have hv0 : (treeProtocol T).prefix x y' m.val m.isLt.le = v := (Prod.ext_iff.mp ((hrect x y').mpr ⟨hxA, hyB'⟩)).1
            have htr1 : transcriptBefore s (t.val + 1) (x, y') = π_ext (Mt y) := by
              rw [htr_ext y' hyB', hMy]
            exact ((hrect1 x y').mp (Prod.ext hv0 htr1)).2
        have hposM : 0 < (Py.map fun y' => (Ysub y', Mt y')).snd.pmf (Mt y) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]
          have hPy_pos : 0 < Py.pmf y := by simp [Py, uniformOn, hyB]; exact hB_ne
          have hle := Finset.single_le_sum
            (f := fun y' => if Mt y' = Mt y then Py.pmf y' else 0)
            (fun y' _ => by split_ifs; exact Py.nonneg _; exact le_rfl) (Finset.mem_univ y)
          simp only [↓reduceIte] at hle; exact lt_of_lt_of_le hPy_pos (by convert hle)
        have hden : (Py.map fun y' => (Ysub y', Mt y')).snd.pmf (Mt y) = (B1.card : ℝ) / (B.card : ℝ) := by
          rw [probDist_map_snd]; simp only [ProbDist.map]
          trans (∑ y' : TreeInput T 1, if y' ∈ B1 then (1 : ℝ) / (B.card : ℝ) else 0)
          · apply Finset.sum_congr rfl; intro y' _
            dsimp only [Py]; unfold uniformOn; dsimp only
            by_cases hy1 : y' ∈ B1
            · have ⟨hyB', hMy⟩ := (hB1_eq y').mp hy1
              rw [if_pos hMy, if_pos hyB', if_pos hy1]
            · rw [if_neg hy1]
              by_cases hMy : Mt y' = Mt y
              · have hyB' : y' ∉ B := fun h => hy1 ((hB1_eq y').mpr ⟨h, hMy⟩)
                rw [if_pos hMy, if_neg hyB']
              · rw [if_neg hMy]
          · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        have hcd_eq : condDist (Py.map fun y' => (Ysub y', Mt y')) (Mt y) = (uniformOn B1 hB1_ne).map Ysub := by
          apply probDist_eq_of_pmf'; intro lbl
          rw [condDist_pmf _ hposM, hden]
          have hnum : (Py.map fun y' => (Ysub y', Mt y')).pmf (lbl, Mt y) =
              ((uniformOn B1 hB1_ne).map Ysub).pmf lbl * ((B1.card : ℝ) / (B.card : ℝ)) := by
            simp only [ProbDist.map, Py, uniformOn, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro y' _
            have hB1_ne0 : (B1.card : ℝ) ≠ 0 := by exact_mod_cast hB1_ne.card_pos.ne'
            have hB_ne0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB_ne.card_pos.ne'
            by_cases hy1 : y' ∈ B1
            · have ⟨hyB', hMy⟩ := (hB1_eq y').mp hy1
              by_cases hlbl : Ysub y' = lbl
              · have hp : (Ysub y', Mt y') = (lbl, Mt y) := Prod.ext hlbl hMy
                rw [if_pos hp, if_pos hyB', if_pos hlbl, if_pos hy1]; field_simp [hB1_ne0, hB_ne0]
              · have hp : (Ysub y', Mt y') ≠ (lbl, Mt y) := fun h => hlbl (congrArg Prod.fst h)
                rw [if_neg hp, if_neg hlbl, zero_mul]
            · rw [if_neg hy1, ite_self, zero_mul]
              by_cases hp : (Ysub y', Mt y') = (lbl, Mt y)
              · have hyB' : y' ∉ B := fun h => hy1 ((hB1_eq y').mpr ⟨h, congrArg Prod.snd hp⟩)
                rw [if_pos hp, if_neg hyB']
              · rw [if_neg hp]
          have hdiv_pos : (0 : ℝ) < (B1.card : ℝ) / (B.card : ℝ) :=
            div_pos (by exact_mod_cast hB1_ne.card_pos) (by exact_mod_cast hB_ne.card_pos)
          rw [hnum, mul_div_cancel_right₀ _ hdiv_pos.ne']
        unfold subtreeDeficitY; dsimp only; rw [hcd1, ← hcd_eq]
      · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
        simp [h0]
    have hrhs_eq : distExpect Py (fun y =>
          subtreeDeficitY s m b (t.val + 1) v (transcriptBefore s (t.val + 1) (x, y)) -
          subtreeDeficitY s m b t.val v π) =
        shannonEntropy (Py.map Ysub) - condEntropy (Py.map fun y => (Ysub y, Mt y)) := by
      rw [distExpect_sub, distExpect_const, hH0, hH1]; ring
    rw [hrhs_eq]
    -- Step 2: By data processing (`path_determined_by_subtreeY`), `P(x, y)` is a deterministic function of `Ysub y` on `y ∈ B`,
    -- so `H(Mt) - H(Mt | P) ≤ H(Mt) - H(Mt | Ysub) = H(Ysub) - H(Ysub | Mt)`!
    let PathOf : TreeInput T 1 → (Fin T → Bool) := fun y => (treeProtocol T).transcript x y
    have hmi_Ysub : shannonEntropy (Py.map Ysub) - condEntropy (Py.map fun y => (Ysub y, Mt y)) =
        shannonEntropy (Py.map Mt) - condEntropy (Py.map fun y => (Mt y, Ysub y)) := by
      have hp1 := condEntropy_pair (Py.map fun y => (Mt y, (Ysub y, ())))
      have hp2 := condEntropy_pair (Py.map fun y => (Ysub y, (Mt y, ())))
      have hsw := condEntropy_map_equiv_fst (Py.map fun y => ((Mt y, Ysub y), ())) (Equiv.prodComm _ _)
      simp_rw [probDist_map_map] at hp1 hp2 hsw
      dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hsw
      have hunit : ∀ {α : Type} [Fintype α] (f : TreeInput T 1 → α),
          condEntropy (Py.map fun y => (f y, ())) = shannonEntropy (Py.map f) := by
        intro α _ f
        have hpr : (Py.map fun y => (f y, ())) = (Py.map f).prod (ProbDist.uniform : ProbDist Unit) := by
          apply probDist_eq_of_pmf'; intro ⟨a, ⟨⟩⟩
          simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
          apply Finset.sum_congr rfl; intro y _; simp
        rw [hpr, condEntropy_prod]
      have hd1 := condEntropy_map_equiv_snd (Py.map fun y => (Mt y, (Ysub y, ()))) (Equiv.prodPUnit _)
      have hd2 := condEntropy_map_equiv_snd (Py.map fun y => (Ysub y, (Mt y, ()))) (Equiv.prodPUnit _)
      rw [probDist_map_map] at hd1 hd2
      simp only [Function.comp_def, Equiv.prodPUnit_apply] at hd1 hd2
      rw [hunit Ysub] at hp1; rw [hunit Mt] at hp2; linarith
    have hdp_path : condEntropy (Py.map fun y => (Mt y, Ysub y)) ≤ condEntropy (Py.map fun y => (Mt y, PathOf y)) := by
      let recP : (childSubtreeNodes T 1 m v b → Bool) → (Fin T → Bool) := fun lbl =>
        if h : ∃ y : TreeInput T 1, y ∈ B ∧ Ysub y = lbl then PathOf (Classical.choose h) else fun _ => false
      have hdp := condEntropy_map_snd_le (Py.map fun y => (Mt y, Ysub y)) recP
      rw [probDist_map_map] at hdp
      have heq_d : (Py.map ((fun p : Bool × _ => (p.1, recP p.2)) ∘ fun y => (Mt y, Ysub y))) =
          (Py.map fun y => (Mt y, PathOf y)) := by
        apply probDist_eq_of_pmf'; intro q; simp only [ProbDist.map, Function.comp_def]
        apply Finset.sum_congr rfl; intro y _
        by_cases hyB : y ∈ B
        · have hex : ∃ y' : TreeInput T 1, y' ∈ B ∧ Ysub y' = Ysub y := ⟨y, hyB, rfl⟩
          have hspec := Classical.choose_spec hex
          have h1 := (hrect x (Classical.choose hex)).mpr ⟨hxA, hspec.1⟩
          have h2 := (hrect x y).mpr ⟨hxA, hyB⟩
          have hb_at : ∀ y' ∈ B, (treeProtocol T).transcript x y' m = b := by
            intro y' hy'
            rw [(treeProtocol T).transcript_step x y' m]
            have hpref' : (fun j : Fin m.val => (treeProtocol T).transcript x y' (Fin.castLE m.isLt.le j)) = v := by
              funext j; exact ((treeProtocol T).prefix_castLE x y' m.isLt.le le_rfl j).trans
                (congrFun (Prod.ext_iff.mp ((hrect x y').mpr ⟨hxA, hy'⟩)).1 j)
            rw [hpref']; simp only [treeProtocol, hm, ↓reduceIte, ↓reduceDIte]; rfl
          have hPeq : recP (Ysub y) = PathOf y := by
            dsimp only [recP]; rw [dif_pos hex]
            exact path_determined_by_subtreeY m v b (x, Classical.choose hex) (x, y) rfl
              (congrArg Prod.fst h1) (congrArg Prod.fst h2) (hb_at _ hspec.1) (hb_at y hyB)
              (fun u => congrFun hspec.2 u)
          by_cases hq : (Mt y, PathOf y) = q <;> simp [hPeq, hq]
        · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
          simp [h0]
      rw [heq_d] at hdp; exact hdp
    -- Step 3: `H(Mt) - H(Mt | PathOf) = H(PathOf) - H(PathOf | Mt) = ∑_{k = 0}^{T - 1} (H(B_k | V_{k-1}) - H(B_k | V_{k-1}, Mt))`!
    -- For `k ≤ m` or `k` even, `B_k` is deterministic given `(x, V_{k-1})`, so `H(B_k | V_{k-1}) = H(B_k | V_{k-1}, Mt) = 0`!
    -- For `k > m` with `k` odd, `H(B_k | V_{k-1}) - H(B_k | V_{k-1}, Mt) = E_{Py}[deltaBit s k t (x, y)]`!
    have hmi_path : shannonEntropy (Py.map Mt) - condEntropy (Py.map fun y => (Mt y, PathOf y)) =
        shannonEntropy (Py.map PathOf) - condEntropy (Py.map fun y => (PathOf y, Mt y)) := by
      have hp1 := condEntropy_pair (Py.map fun y => (Mt y, (PathOf y, ())))
      have hp2 := condEntropy_pair (Py.map fun y => (PathOf y, (Mt y, ())))
      have hsw := condEntropy_map_equiv_fst (Py.map fun y => ((Mt y, PathOf y), ())) (Equiv.prodComm _ _)
      simp_rw [probDist_map_map] at hp1 hp2 hsw
      dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hsw
      have hunit : ∀ {α : Type} [Fintype α] (f : TreeInput T 1 → α),
          condEntropy (Py.map fun y => (f y, ())) = shannonEntropy (Py.map f) := by
        intro α _ f
        have hpr : (Py.map fun y => (f y, ())) = (Py.map f).prod (ProbDist.uniform : ProbDist Unit) := by
          apply probDist_eq_of_pmf'; intro ⟨a, ⟨⟩⟩
          simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
          apply Finset.sum_congr rfl; intro y _; simp
        rw [hpr, condEntropy_prod]
      have hd1 := condEntropy_map_equiv_snd (Py.map fun y => (Mt y, (PathOf y, ()))) (Equiv.prodPUnit _)
      have hd2 := condEntropy_map_equiv_snd (Py.map fun y => (PathOf y, (Mt y, ()))) (Equiv.prodPUnit _)
      rw [probDist_map_map] at hd1 hd2
      simp only [Function.comp_def, Equiv.prodPUnit_apply] at hd1 hd2
      rw [hunit PathOf] at hp1; rw [hunit Mt] at hp2; linarith
    -- Chain rule on `PathOf` under `Py` (both unconditioned and conditioned on `Mt`):
    have hchain_path : ∀ {γ : Type} [Fintype γ] (Z : TreeInput T 1 → γ),
        condEntropy (Py.map fun y => (PathOf y, Z y)) =
        ∑ k : Fin T, condEntropy (Py.map fun y =>
          (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Z y))) := by
      intro γ _ Z
      suffices hind : ∀ (r : ℕ) (hr : r ≤ T),
          condEntropy (Py.map fun y => ((treeProtocol T).prefix x y r hr, Z y)) =
          ∑ k : Fin r, condEntropy (Py.map fun y =>
            (PathOf y ⟨k.val, lt_of_lt_of_le k.isLt hr⟩,
             ((treeProtocol T).prefix x y k.val (lt_of_lt_of_le k.isLt hr).le, Z y))) by
        have hT := hind T le_rfl
        have hprefT : (fun y => ((treeProtocol T).prefix x y T le_rfl, Z y)) = fun y => (PathOf y, Z y) := by
          funext y; rfl
        rw [hprefT] at hT; exact hT
      intro r; induction r with
      | zero =>
        intro _; simp only [Finset.univ_eq_empty, Finset.sum_empty]
        rw [condEntropy_eq_expect]; unfold distExpect; apply Finset.sum_eq_zero; intro z _
        by_cases hz : (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)).snd.pmf z = 0
        · simp [hz]
        have hsh0 : shannonEntropy (condDist (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)) z) = 0 := by
          unfold shannonEntropy
          have huniq : ∀ f : Fin 0 → Bool, f = Fin.elim0 := fun f => funext fun i => i.elim0
          rw [Finset.sum_eq_single Fin.elim0]
          · have h1 : (condDist (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)) z).pmf Fin.elim0 = 1 := by
              have hsum := (condDist (Py.map fun y => ((treeProtocol T).prefix x y 0 (Nat.zero_le T), Z y)) z).sum_one
              rw [Finset.sum_eq_single Fin.elim0] at hsum; · exact hsum
              · intro f _ hne; exact absurd (huniq f) hne
              · intro h; exact absurd (Finset.mem_univ _) h
            simp [negPLogP, log2, h1]
          · intro f _ hne; exact absurd (huniq f) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        simp [hsh0]
      | succ r ih =>
        intro hr
        rw [Fin.sum_univ_castSucc]; simp only [Fin.coe_castSucc]; rw [← ih (Nat.le_of_succ_le hr)]
        let eqv : (Fin (r + 1) → Bool) ≃ Bool × (Fin r → Bool) :=
          { toFun := fun f => (f (Fin.last r), fun i => f i.castSucc)
            invFun := fun p i => if h : i.val < r then p.2 ⟨i.val, h⟩ else p.1
            left_inv := fun f => by
              funext i; by_cases h : i.val < r
              · simp [h]
              · have hi : i = Fin.last r := Fin.ext (by simp [Fin.last]; omega)
                simp [h, hi]
            right_inv := fun ⟨a, g⟩ => by
              apply Prod.ext; · simp [Fin.last]
              · funext i; simp [i.isLt] }
        have hsp := condEntropy_map_equiv_fst (Py.map fun y => ((treeProtocol T).prefix x y (r + 1) hr, Z y)) eqv
        rw [probDist_map_map] at hsp
        have hpair := condEntropy_pair (Py.map fun y =>
          (PathOf y ⟨r, hr⟩, ((treeProtocol T).prefix x y r (Nat.le_of_succ_le hr), Z y)))
        simp_rw [probDist_map_map] at hpair
        have hfn : ((fun p : (Fin (r + 1) → Bool) × γ => (eqv p.1, p.2)) ∘ fun y => ((treeProtocol T).prefix x y (r + 1) hr, Z y)) =
            (fun y => ((PathOf y ⟨r, hr⟩, (treeProtocol T).prefix x y r (Nat.le_of_succ_le hr)), Z y)) := by
          funext y; dsimp only [Function.comp_def, eqv, Equiv.coe_fn_mk]
          apply Prod.ext
          · apply Prod.ext
            · exact ((treeProtocol T).prefix_castLE x y hr le_rfl (Fin.last r)).symm
            · funext i; exact (treeProtocol T).prefix_castLE x y (Nat.le_succ r) hr i
          · rfl
        rw [hfn] at hsp; rw [← hsp]; exact hpair
    have hH_P0 : shannonEntropy (Py.map PathOf) =
        ∑ k : Fin T, condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, ()))) := by
      have hpr : (Py.map fun y => (PathOf y, ())) = (Py.map PathOf).prod (ProbDist.uniform : ProbDist Unit) := by
        apply probDist_eq_of_pmf'; intro ⟨a, ⟨⟩⟩
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.card_unit, Nat.cast_one, div_one, mul_one]
        apply Finset.sum_congr rfl; intro y _; simp
      rw [← condEntropy_prod (Py.map PathOf) (ProbDist.uniform : ProbDist Unit), ← hpr]
      exact hchain_path (fun _ => ())
    have hH_PM := hchain_path Mt
    -- For each `k : Fin T`:
    -- (a) `H(B_k | V_{k-1}, ()) - H(B_k | V_{k-1}, Mt) ≥ 0` (by `condEntropy_map_snd_le`!),
    -- (b) when `m.val < k.val ∧ k.val % 2 = 1`, `H(B_k | V_{k-1}, ()) - H(B_k | V_{k-1}, Mt) = E_{Py}[deltaBit s k t (x, y)]`!
    have hterm_ge : ∀ k : Fin T,
        (if m.val < k.val ∧ k.val % 2 = 1 then distExpect Py (fun y => deltaBit s k t.val (x, y)) else 0) ≤
        condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, ()))) -
        condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Mt y))) := by
      intro k
      by_cases hk : m.val < k.val ∧ k.val % 2 = 1
      · rw [if_pos hk]
        -- Show `H(B_k | V_{k-1}, ()) = E_{Py}[bitCondEntropy s k t V_{k-1} π]` and
        -- `H(B_k | V_{k-1}, Mt) = E_{Py}[bitCondEntropy s k (t+1) V_{k-1} \Pi_{< t+1}]`!
        have h0_k : condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, ()))) =
            distExpect Py (fun y => bitCondEntropy s k t.val ((treeProtocol T).prefix x y k.val k.isLt.le) (transcriptBefore s t.val (x, y))) := by
          rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]; unfold distExpect
          apply Finset.sum_congr rfl; intro y _
          by_cases hyB : y ∈ B
          · apply congrArg (Py.pmf y * ·); dsimp only
            set vk := (treeProtocol T).prefix x y k.val k.isLt.le
            have htr_y : transcriptBefore s t.val (x, y) = π := congrArg Prod.snd ((hrect x y).mpr ⟨hxA, hyB⟩)
            rw [htr_y]
            obtain ⟨Ak, Bk, hrectk⟩ := simultaneous_prefix_finset_rect s k.isLt.le vk π
            have hxy_k : x ∈ Ak ∧ y ∈ Bk := (hrectk x y).mp (Prod.ext rfl htr_y)
            have hAk_ne : Ak.Nonempty := ⟨x, hxy_k.1⟩
            have hBk_ne : Bk.Nonempty := ⟨y, hxy_k.2⟩
            have hcdk := condDist_treeLaw_snd s k.val k.isLt.le t.val vk π Ak Bk hAk_ne hBk_ne hrectk
              (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)
            -- `Bk = {y' ∈ B | prefix x y' k = vk}`!
            have hBk_eq : ∀ y' : TreeInput T 1, y' ∈ Bk ↔ y' ∈ B ∧ (treeProtocol T).prefix x y' k.val k.isLt.le = vk := by
              intro y'; constructor
              · intro hyk
                have hvp := (hrectk x y').mpr ⟨hxy_k.1, hyk⟩
                have hvk' : (treeProtocol T).prefix x y' k.val k.isLt.le = vk := (Prod.ext_iff.mp hvp).1
                have htr' : transcriptBefore s t.val (x, y') = π := (Prod.ext_iff.mp hvp).2
                have hvm : (treeProtocol T).prefix x y' m.val m.isLt.le = v := by
                  funext i
                  have hc1 := (treeProtocol T).prefix_castLE x y' hk.1.le k.isLt.le i
                  have hc2 := (treeProtocol T).prefix_castLE x y hk.1.le k.isLt.le i
                  rw [← hc1, hvk']
                  exact hc2.trans (congrFun (Prod.ext_iff.mp ((hrect x y).mpr ⟨hxA, hyB⟩)).1 i)
                exact ⟨((hrect x y').mp (Prod.ext hvm htr')).2, hvk'⟩
              · rintro ⟨hyB', hvk'⟩
                exact ((hrectk x y').mp (Prod.ext hvk' (Prod.ext_iff.mp ((hrect x y').mpr ⟨hxA, hyB'⟩)).2)).2
            -- Compare `condDist` of `Py.map (PathOf k, (prefix k, ()))` at `(vk, ())` with `condDist` of `treeLaw` at `(vk, π)`!
            have hpos_k : 0 < (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))).snd.pmf (vk, ()) := by
              rw [probDist_map_snd]; simp only [ProbDist.map]
              have hPy_pos : 0 < Py.pmf y := by simp [Py, uniformOn, hyB]; exact hB_ne
              have hle := Finset.single_le_sum
                (f := fun y' => if ((treeProtocol T).prefix x y' k.val k.isLt.le, ()) = (vk, ()) then Py.pmf y' else 0)
                (fun y' _ => by split_ifs; exact Py.nonneg _; exact le_rfl) (Finset.mem_univ y)
              rw [if_pos rfl] at hle; exact lt_of_lt_of_le hPy_pos (by convert hle)
            have hden_k : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))).snd.pmf (vk, ()) =
                (Bk.card : ℝ) / (B.card : ℝ) := by
              rw [probDist_map_snd]; simp only [ProbDist.map]
              trans (∑ y' : TreeInput T 1, if y' ∈ Bk then (1 : ℝ) / (B.card : ℝ) else 0)
              · apply Finset.sum_congr rfl; intro y' _
                dsimp only [Py]; unfold uniformOn; dsimp only
                by_cases hyk : y' ∈ Bk
                · have ⟨hyB', hvk'⟩ := (hBk_eq y').mp hyk
                  have hp : ((treeProtocol T).prefix x y' k.val k.isLt.le, ()) = (vk, ()) := Prod.ext hvk' rfl
                  rw [if_pos hp, if_pos hyB', if_pos hyk]
                · rw [if_neg hyk]
                  by_cases hp : ((treeProtocol T).prefix x y' k.val k.isLt.le, ()) = (vk, ())
                  · have hyB' : y' ∉ B := fun h => hyk ((hBk_eq y').mpr ⟨h, congrArg Prod.fst hp⟩)
                    rw [if_pos hp, if_neg hyB']
                  · rw [if_neg hp]
              · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hcd_eq : condDist (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))) (vk, ()) =
                (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
              apply probDist_eq_of_pmf'; intro c
              rw [condDist_pmf _ hpos_k, hden_k]
              have hnum : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ()))).pmf (c, (vk, ())) =
                  ((uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)).pmf c *
                  ((Bk.card : ℝ) / (B.card : ℝ)) := by
                simp only [ProbDist.map, Py, uniformOn, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro y' _
                have hBk_ne0 : (Bk.card : ℝ) ≠ 0 := by exact_mod_cast hBk_ne.card_pos.ne'
                have hB_ne0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB_ne.card_pos.ne'
                by_cases hyk : y' ∈ Bk
                · have ⟨hyB', hvk'⟩ := (hBk_eq y').mp hyk
                  have hP_lbl : PathOf y' k = y'.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                    dsimp only [PathOf]; rw [(treeProtocol T).transcript_step x y' k]
                    have heq : (fun j : Fin k.val => (treeProtocol T).transcript x y' (Fin.castLE k.isLt.le j)) = vk := by
                      funext j; exact ((treeProtocol T).prefix_castLE x y' k.isLt.le le_rfl j).trans (congrFun hvk' j)
                    rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
                  by_cases hc : y'.labels ⟨⟨k, hk.2⟩, vk⟩ = c
                  · have hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ())) = (c, (vk, ())) :=
                      Prod.ext (hP_lbl.trans hc) (Prod.ext hvk' rfl)
                    rw [if_pos hp, if_pos hyB', if_pos hc, if_pos hyk]; field_simp [hBk_ne0, hB_ne0]
                  · have hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ())) ≠ (c, (vk, ())) := fun hh =>
                      hc (hP_lbl.symm.trans (congrArg Prod.fst hh))
                    rw [if_neg hp, if_neg hc, zero_mul]
                · rw [if_neg hyk, ite_self, zero_mul]
                  by_cases hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, ())) = (c, (vk, ()))
                  · have hyB' : y' ∉ B := fun h => hyk ((hBk_eq y').mpr ⟨h, congrArg (fun q : Bool × ((Fin k.val → Bool) × Unit) => q.2.1) hp⟩)
                    rw [if_pos hp, if_neg hyB']
                  · rw [if_neg hp]
              have hdiv_pos : (0 : ℝ) < (Bk.card : ℝ) / (B.card : ℝ) :=
                div_pos (by exact_mod_cast hBk_ne.card_pos) (by exact_mod_cast hB_ne.card_pos)
              rw [hnum, mul_div_cancel_right₀ _ hdiv_pos.ne']
            -- Also `condDist ((treeLaw T).map (B_k, (V_{k-1}, \Pi_{<t}))) (vk, π) = (uniformOn Bk).map (fun y' => y'.labels ⟨⟨k, hk.2⟩, vk⟩)`!
            have hcd_tree : condDist ((treeLaw T).map fun xy' =>
                ((treeProtocol T).transcript xy'.1 xy'.2 k,
                 ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy'))) (vk, π) =
                (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
              rw [← hcdk]
              have hpos_t : 0 < ((treeLaw T).map fun xy' =>
                  ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy')).pmf (vk, π) := by
                simp only [ProbDist.map]
                have htl_pos : 0 < (treeLaw T).pmf (x, y) := by
                  simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
                have hle := Finset.single_le_sum
                  (f := fun xy' => if ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy') = (vk, π)
                    then (treeLaw T).pmf xy' else 0)
                  (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ (x, y))
                have hcond : ((treeProtocol T).prefix (x, y).1 (x, y).2 k.val k.isLt.le, transcriptBefore s t.val (x, y)) = (vk, π) :=
                  Prod.ext rfl htr_y
                rw [if_pos hcond] at hle; exact lt_of_lt_of_le htl_pos (by convert hle)
              apply probDist_eq_of_pmf'; intro c
              rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t),
                  condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t), probDist_map_snd, probDist_map_snd]
              congr 1; simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _
              by_cases hvp : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy') = (vk, π)
              · have hvk' : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = vk := congrArg Prod.fst hvp
                have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                  rw [(treeProtocol T).transcript_step xy'.1 xy'.2 k]
                  have heq : (fun j : Fin k.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE k.isLt.le j)) = vk := by
                    funext j; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl j).trans (congrFun hvk' j)
                  rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
                by_cases hc : xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ = c
                · rw [if_pos (Prod.ext (hlbl.trans hc) hvp), if_pos (Prod.ext hc hvp)]
                · have h1 : ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy')) ≠ (c, (vk, π)) :=
                    fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh))
                  have h2 : (xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy')) ≠ (c, (vk, π)) :=
                    fun hh => hc (congrArg Prod.fst hh)
                  rw [if_neg h1, if_neg h2]
              · have h1 : ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy')) ≠ (c, (vk, π)) :=
                  fun hh => hvp (congrArg Prod.snd hh)
                have h2 : (xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s t.val xy')) ≠ (c, (vk, π)) :=
                  fun hh => hvp (congrArg Prod.snd hh)
                rw [if_neg h1, if_neg h2]
            unfold bitCondEntropy; rw [hcd_eq, ← hcd_tree]
          · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
            simp [h0]
        have h1_k : condEntropy (Py.map fun y => (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Mt y))) =
            distExpect Py (fun y => bitCondEntropy s k (t.val + 1) ((treeProtocol T).prefix x y k.val k.isLt.le) (transcriptBefore s (t.val + 1) (x, y))) := by
          rw [condEntropy_eq_expect, probDist_map_snd, distExpect_map]; unfold distExpect
          apply Finset.sum_congr rfl; intro y _
          by_cases hyB : y ∈ B
          · apply congrArg (Py.pmf y * ·); dsimp only
            set vk := (treeProtocol T).prefix x y k.val k.isLt.le
            have hπ1 := htr_ext y hyB; rw [hπ1]
            obtain ⟨Ak, Bk, hrectk⟩ := simultaneous_prefix_finset_rect s k.isLt.le vk (π_ext (Mt y))
            have hxy_k : x ∈ Ak ∧ y ∈ Bk := (hrectk x y).mp (Prod.ext rfl hπ1)
            have hAk_ne : Ak.Nonempty := ⟨x, hxy_k.1⟩
            have hBk_ne : Bk.Nonempty := ⟨y, hxy_k.2⟩
            have hcdk := condDist_treeLaw_snd s k.val k.isLt.le (t.val + 1) vk (π_ext (Mt y)) Ak Bk hAk_ne hBk_ne hrectk
              (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)
            have hBk_eq : ∀ y' : TreeInput T 1, y' ∈ Bk ↔ y' ∈ B ∧ (treeProtocol T).prefix x y' k.val k.isLt.le = vk ∧ Mt y' = Mt y := by
              intro y'; constructor
              · intro hyk
                have hvp := (hrectk x y').mpr ⟨hxy_k.1, hyk⟩
                have hvk' : (treeProtocol T).prefix x y' k.val k.isLt.le = vk := (Prod.ext_iff.mp hvp).1
                have htr1 : transcriptBefore s (t.val + 1) (x, y') = π_ext (Mt y) := (Prod.ext_iff.mp hvp).2
                have htr0 : transcriptBefore s t.val (x, y') = π := by
                  funext d; have h := congrFun htr1 ⟨d.1, Nat.lt_succ_of_lt d.2⟩
                  dsimp only [π_ext] at h; rw [dif_pos d.2] at h; exact h
                have hvm : (treeProtocol T).prefix x y' m.val m.isLt.le = v := by
                  funext i
                  have hc1 := (treeProtocol T).prefix_castLE x y' hk.1.le k.isLt.le i
                  have hc2 := (treeProtocol T).prefix_castLE x y hk.1.le k.isLt.le i
                  rw [← hc1, hvk']
                  exact hc2.trans (congrFun (Prod.ext_iff.mp ((hrect x y).mpr ⟨hxA, hyB⟩)).1 i)
                have hMy : Mt y' = Mt y := by
                  have h := congrFun htr1 ⟨⟨t, ht⟩, Nat.lt_succ_self t.val⟩
                  simpa [π_ext, Mt, transcriptBefore] using h
                exact ⟨((hrect x y').mp (Prod.ext hvm htr0)).2, hvk', hMy⟩
              · rintro ⟨hyB', hvk', hMy⟩
                exact ((hrectk x y').mp (Prod.ext hvk' (by rw [htr_ext y' hyB', hMy]))).2
            have hpos_k : 0 < (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))).snd.pmf (vk, Mt y) := by
              rw [probDist_map_snd]; simp only [ProbDist.map]
              have hPy_pos : 0 < Py.pmf y := by simp [Py, uniformOn, hyB]; exact hB_ne
              have hle := Finset.single_le_sum
                (f := fun y' => if ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y') = (vk, Mt y) then Py.pmf y' else 0)
                (fun y' _ => by split_ifs; exact Py.nonneg _; exact le_rfl) (Finset.mem_univ y)
              rw [if_pos rfl] at hle; exact lt_of_lt_of_le hPy_pos (by convert hle)
            have hden_k : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))).snd.pmf (vk, Mt y) =
                (Bk.card : ℝ) / (B.card : ℝ) := by
              rw [probDist_map_snd]; simp only [ProbDist.map]
              trans (∑ y' : TreeInput T 1, if y' ∈ Bk then (1 : ℝ) / (B.card : ℝ) else 0)
              · apply Finset.sum_congr rfl; intro y' _
                dsimp only [Py]; unfold uniformOn; dsimp only
                by_cases hyk : y' ∈ Bk
                · have ⟨hyB', hvk', hMy⟩ := (hBk_eq y').mp hyk
                  rw [if_pos (Prod.ext hvk' hMy), if_pos hyB', if_pos hyk]
                · rw [if_neg hyk]
                  by_cases hp : ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y') = (vk, Mt y)
                  · have hyB' : y' ∉ B := fun h => hyk ((hBk_eq y').mpr ⟨h, congrArg Prod.fst hp, congrArg Prod.snd hp⟩)
                    rw [if_pos hp, if_neg hyB']
                  · rw [if_neg hp]
              · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
            have hcd_eq : condDist (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))) (vk, Mt y) =
                (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
              apply probDist_eq_of_pmf'; intro c
              rw [condDist_pmf _ hpos_k, hden_k]
              have hnum : (Py.map fun y' => (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y'))).pmf (c, (vk, Mt y)) =
                  ((uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩)).pmf c *
                  ((Bk.card : ℝ) / (B.card : ℝ)) := by
                simp only [ProbDist.map, Py, uniformOn, Finset.sum_mul]
                apply Finset.sum_congr rfl; intro y' _
                have hBk_ne0 : (Bk.card : ℝ) ≠ 0 := by exact_mod_cast hBk_ne.card_pos.ne'
                have hB_ne0 : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB_ne.card_pos.ne'
                by_cases hyk : y' ∈ Bk
                · have ⟨hyB', hvk', hMy⟩ := (hBk_eq y').mp hyk
                  have hP_lbl : PathOf y' k = y'.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                    dsimp only [PathOf]; rw [(treeProtocol T).transcript_step x y' k]
                    have heq : (fun j : Fin k.val => (treeProtocol T).transcript x y' (Fin.castLE k.isLt.le j)) = vk := by
                      funext j; exact ((treeProtocol T).prefix_castLE x y' k.isLt.le le_rfl j).trans (congrFun hvk' j)
                    rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
                  by_cases hc : y'.labels ⟨⟨k, hk.2⟩, vk⟩ = c
                  · have hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y')) = (c, (vk, Mt y)) :=
                      Prod.ext (hP_lbl.trans hc) (Prod.ext hvk' hMy)
                    rw [if_pos hp, if_pos hyB', if_pos hc, if_pos hyk]; field_simp [hBk_ne0, hB_ne0]
                  · have hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y')) ≠ (c, (vk, Mt y)) := fun hh =>
                      hc (hP_lbl.symm.trans (congrArg Prod.fst hh))
                    rw [if_neg hp, if_neg hc, zero_mul]
                · rw [if_neg hyk, ite_self, zero_mul]
                  by_cases hp : (PathOf y' k, ((treeProtocol T).prefix x y' k.val k.isLt.le, Mt y')) = (c, (vk, Mt y))
                  · have hyB' : y' ∉ B := fun h => hyk ((hBk_eq y').mpr ⟨h,
                      congrArg (fun q : Bool × ((Fin k.val → Bool) × Bool) => q.2.1) hp,
                      congrArg (fun q : Bool × ((Fin k.val → Bool) × Bool) => q.2.2) hp⟩)
                    rw [if_pos hp, if_neg hyB']
                  · rw [if_neg hp]
              have hdiv_pos : (0 : ℝ) < (Bk.card : ℝ) / (B.card : ℝ) :=
                div_pos (by exact_mod_cast hBk_ne.card_pos) (by exact_mod_cast hB_ne.card_pos)
              rw [hnum, mul_div_cancel_right₀ _ hdiv_pos.ne']
            have hcd_tree : condDist ((treeLaw T).map fun xy' =>
                ((treeProtocol T).transcript xy'.1 xy'.2 k,
                 ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy'))) (vk, π_ext (Mt y)) =
                (uniformOn Bk hBk_ne).map (fun y' : TreeInput T 1 => y'.labels ⟨⟨k, hk.2⟩, vk⟩) := by
              rw [← hcdk]
              have hpos_t : 0 < ((treeLaw T).map fun xy' =>
                  ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy')).pmf (vk, π_ext (Mt y)) := by
                simp only [ProbDist.map]
                have htl_pos : 0 < (treeLaw T).pmf (x, y) := by
                  simp only [treeLaw, ProbDist.prod, ProbDist.uniform]; positivity
                have hle := Finset.single_le_sum
                  (f := fun xy' => if ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy') = (vk, π_ext (Mt y))
                    then (treeLaw T).pmf xy' else 0)
                  (fun xy' _ => by split_ifs; exact (treeLaw T).nonneg _; exact le_rfl) (Finset.mem_univ (x, y))
                have hcond : ((treeProtocol T).prefix (x, y).1 (x, y).2 k.val k.isLt.le, transcriptBefore s (t.val + 1) (x, y)) = (vk, π_ext (Mt y)) :=
                  Prod.ext rfl hπ1
                rw [if_pos hcond] at hle; exact lt_of_lt_of_le htl_pos (by convert hle)
              apply probDist_eq_of_pmf'; intro c
              rw [condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t),
                  condDist_pmf _ (by rw [probDist_map_snd]; exact hpos_t), probDist_map_snd, probDist_map_snd]
              congr 1; simp only [ProbDist.map]; apply Finset.sum_congr rfl; intro xy' _
              by_cases hvp : ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy') = (vk, π_ext (Mt y))
              · have hvk' : (treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le = vk := congrArg Prod.fst hvp
                have hlbl : (treeProtocol T).transcript xy'.1 xy'.2 k = xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ := by
                  rw [(treeProtocol T).transcript_step xy'.1 xy'.2 k]
                  have heq : (fun j : Fin k.val => (treeProtocol T).transcript xy'.1 xy'.2 (Fin.castLE k.isLt.le j)) = vk := by
                    funext j; exact ((treeProtocol T).prefix_castLE xy'.1 xy'.2 k.isLt.le le_rfl j).trans (congrFun hvk' j)
                  rw [heq]; simp only [treeProtocol, hk.2, show ¬ (1 = 0) by norm_num, ↓reduceIte, ↓reduceDIte]; rfl
                by_cases hc : xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩ = c
                · rw [if_pos (Prod.ext (hlbl.trans hc) hvp), if_pos (Prod.ext hc hvp)]
                · have h1 : ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy')) ≠ (c, (vk, π_ext (Mt y))) :=
                    fun hh => hc (hlbl.symm.trans (congrArg Prod.fst hh))
                  have h2 : (xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy')) ≠ (c, (vk, π_ext (Mt y))) :=
                    fun hh => hc (congrArg Prod.fst hh)
                  rw [if_neg h1, if_neg h2]
              · have h1 : ((treeProtocol T).transcript xy'.1 xy'.2 k, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy')) ≠ (c, (vk, π_ext (Mt y))) :=
                  fun hh => hvp (congrArg Prod.snd hh)
                have h2 : (xy'.2.labels ⟨⟨k, hk.2⟩, vk⟩, ((treeProtocol T).prefix xy'.1 xy'.2 k.val k.isLt.le, transcriptBefore s (t.val + 1) xy')) ≠ (c, (vk, π_ext (Mt y))) :=
                  fun hh => hvp (congrArg Prod.snd hh)
                rw [if_neg h1, if_neg h2]
            unfold bitCondEntropy; rw [hcd_eq, ← hcd_tree]
          · have h0 : Py.pmf y = 0 := by simp [Py, uniformOn, hyB]
            simp [h0]
        rw [h0_k, h1_k, ← distExpect_sub]; rfl
      · rw [if_neg hk]
        have hdp := condEntropy_map_snd_le (Py.map fun y =>
          (PathOf y k, ((treeProtocol T).prefix x y k.val k.isLt.le, Mt y))) (fun q => (q.1, ()))
        rw [probDist_map_map] at hdp; dsimp only [Function.comp_def] at hdp; linarith
    have hsum_k := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hterm_ge k
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib] at hsum_k
    linarith [hmi_Ysub, hdp_path, hmi_path, hH_P0, hH_PM, hsum_k]
  -- Average `hper_x` over `x ~ uniformOn A hA_ne` using `hP_eq`!
  rw [hP_eq]
  have hprod_exp : ∀ F : TreeInput T 0 × TreeInput T 1 → ℝ,
      distExpect ((uniformOn A hA_ne).prod (uniformOn B hB_ne)) F =
      distExpect (uniformOn A hA_ne) (fun x => distExpect (uniformOn B hB_ne) (fun y => F (x, y))) := by
    intro F; unfold distExpect ProbDist.prod; rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro y _; ring
  simp_rw [hprod_exp]
  rw [← distExpect_finset_sum]
  unfold distExpect; apply Finset.sum_le_sum; intro x _
  by_cases hxA : x ∈ A
  · refine mul_le_mul_of_nonneg_left ((hper_x x hxA).trans (le_of_eq ?_)) ((uniformOn A hA_ne).nonneg x)
    unfold distExpect; apply Finset.sum_congr rfl; intro y _
    by_cases hyB : y ∈ B
    · have hb_eq : (treeProtocol T).transcript x y m = x.labels ⟨⟨m, hm⟩, v⟩ := by
        rw [(treeProtocol T).transcript_step x y m]
        have heq : (fun j : Fin m.val => (treeProtocol T).transcript x y (Fin.castLE m.isLt.le j)) = v := by
          funext j; exact ((treeProtocol T).prefix_castLE x y m.isLt.le le_rfl j).trans
            (congrFun (Prod.ext_iff.mp ((hrect x y).mpr ⟨hxA, hyB⟩)).1 j)
        rw [heq]; simp only [treeProtocol, hm, ↓reduceIte, ↓reduceDIte]; rfl
      dsimp only; rw [hb_eq]
    · have h0 : (uniformOn B hB_ne).pmf y = 0 := by simp [uniformOn, hyB]
      simp [h0]
  · have h0 : (uniformOn A hA_ne).pmf x = 0 := by simp [uniformOn, hxA]
    simp [h0]

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
