import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.MixingLinesCells
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.SubtreeEquiv
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.Separations
import Mathlib.NumberTheory.Bertrand

/-!
# Theorem 3 (`thm:lines`): Bounded Mixing-Line Upper Bound and `r = 1` Sharpness

Formalizes **Theorem 3** (`thm:lines`) of the manuscript:
- **Part (a)** (`theorem3_lines_bound`): If a rate-3 multicast network `𝒩` with `N ≥ 1` sinks
  admits a feasible generic binary mixing circuit using at most `r` distinct mixing lines:
  - if `r = 0`, every finite field `F` suffices (and `qMinNet 𝒩 ≤ 2`);
  - if `r ≥ 1`, every prime `p ≥ max(2B, 8 r H (1 + rb) k)` suffices (where `b = 3 + 2r`,
    `B = 100(r + 1)^3`, `H = B^{C(r-1, 2)}`, `k = 1 + ⌊√(18N + 8r + 12)⌋`), and by Bertrand's
    postulate `qMinNet 𝒩 ≤ 2 * max(2B, 8 r H (1 + rb) k)`.
- **Part (b)** (`theorem3_lines_sharpness_r1`): Already for `r = 1`, for every `N ≥ 3` and
  every `m ≥ 3` with `m.choose 2 ≤ N` (in particular the largest such `m`, satisfying
  `m * (m + 1) / 2 > N`, i.e., `m = Θ(√N)`), there exists an explicit `N`-sink rate-3 multicast
  network admitting a feasible generic binary circuit on a single mixing line (`r = 1`) such that
  every solving finite field `F` satisfies `Fintype.card F + 1 ≥ m` (hence `qMinNet 𝒩 ≥ m - 1`).
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators Classical

/-! ### Part (a): Bounded Mixing-Line Upper Bound -/

/-- Helper: if `L = 0` (no gates, i.e., `r' = 0` mixing lines), then `𝒩` is solvable over every
field `F`. -/
lemma solvable_of_L_zero {N : ℕ} (𝒩 : MulticastNetwork N 3)
    (G : GenericBinaryCircuitOf 𝒩) (hL0 : G.L = 0) (F : Type) [Field F] :
    IsSolvableOver 𝒩 F := by
  let v : Fin (3 + G.L) → (Fin 3 → F) := fun u =>
    if u.val = 0 then ![1, 0, 0] else if u.val = 1 then ![0, 1, 0] else ![0, 0, 1]
  apply G.liftToCode F v
  · intro w; exfalso; have := w.isLt; omega
  · intro j
    have hfeas := G.feasible j
    -- Since L = 0, all 3 sink labels are in {0, 1, 2} and must be pairwise distinct!
    have hsym_std : ∀ u : Fin (3 + G.L),
        G.circuit.symVec u = if u.val = 0 then ![1, 0, 0] else if u.val = 1 then ![0, 1, 0] else ![0, 0, 1] := by
      intro u
      have hu3 : u.val < 3 := by omega
      interval_cases huv : u.val
      · rw [show u = ⟨0, by omega⟩ from Fin.ext huv, G.circuit.symVec_zero]; simp
      · rw [show u = ⟨1, by omega⟩ from Fin.ext huv, G.circuit.symVec_one]; simp
      · rw [show u = ⟨2, by omega⟩ from Fin.ext huv, G.circuit.symVec_two]; simp
    have h0 : (G.circuit.sinks j 0).val < 3 := by omega
    have h1 : (G.circuit.sinks j 1).val < 3 := by omega
    have h2 : (G.circuit.sinks j 2).val < 3 := by omega
    unfold GenericBinaryCircuit.SymCollinear at hfeas
    rw [det3_eq, hsym_std _, hsym_std _, hsym_std _] at hfeas
    rw [det3_eq]; dsimp only [v]
    interval_cases (G.circuit.sinks j 0).val <;>
    interval_cases (G.circuit.sinks j 1).val <;>
    interval_cases (G.circuit.sinks j 2).val <;>
    simp_all

set_option maxHeartbeats 600000 in
/-- **Theorem 3(a)** (`thm:lines`): Upper bound for rate-3 multicast networks admitting a feasible
generic binary mixing circuit on at most `r` distinct mixing lines. -/
theorem theorem3_lines_bound {N : ℕ} (_hN : 1 ≤ N) (𝒩 : MulticastNetwork N 3)
    (G : GenericBinaryCircuitOf 𝒩) (r : ℕ)
    (hlines : G.circuit.UsesAtMostLines r) :
    (r = 0 → ∀ (F : Type) [Field F], IsSolvableOver 𝒩 F) ∧
    (1 ≤ r →
      let b := 3 + 2 * r
      let B := 100 * (r + 1) ^ 3
      let H := B ^ ((r - 1).choose 2)
      let k := 1 + Nat.sqrt (18 * N + 8 * r + 12)
      (∀ (p : ℕ) [Fact p.Prime], max (2 * B) (8 * r * H * (1 + r * b) * k) ≤ p →
        IsSolvableOver 𝒩 (ZMod p)) ∧
      qMinNet 𝒩 ≤ 2 * max (2 * B) (8 * r * H * (1 + r * b) * k)) := by
  rcases hlines with ⟨r', hr'_le, rep, hdist_lines, hcover⟩
  constructor
  · intro hr0 F _
    have hr'0 : r' = 0 := by omega
    have hL0 : G.L = 0 := by
      by_contra hne
      obtain ⟨i, _⟩ := hcover ⟨0, Nat.pos_of_ne_zero hne⟩
      have := i.isLt; omega
    exact solvable_of_L_zero 𝒩 G hL0 F
  · intro hr1
    dsimp only
    set b := 3 + 2 * r
    set B := 100 * (r + 1) ^ 3
    set H := B ^ ((r - 1).choose 2)
    set k := 1 + Nat.sqrt (18 * N + 8 * r + 12)
    have hprime_sol : ∀ (p : ℕ) [Fact p.Prime], max (2 * B) (8 * r * H * (1 + r * b) * k) ≤ p →
        IsSolvableOver 𝒩 (ZMod p) := by
      intro p hp_fact hp_ge
      by_cases hr'0 : r' = 0
      · have hL0 : G.L = 0 := by
          by_contra hne
          obtain ⟨i, _⟩ := hcover ⟨0, Nat.pos_of_ne_zero hne⟩
          have := i.isLt; omega
        exact solvable_of_L_zero 𝒩 G hL0 (ZMod p)
      · have hr'1 : 1 ≤ r' := by omega
        -- Apply Lemma 6(1b): anchors
        obtain ⟨𝒜, anch1, anch2, lineOf, hsrcA, hA_card, hlineOf, hanch, hnonanch_uniq, hanch_lt, _, _⟩ :=
          lemma6_part1_anchors G.circuit rep hdist_lines hcover
        -- Marked set = 𝒜 ∪ all sink labels
        let sinkLabels : Finset (Fin (3 + G.L)) :=
          Finset.univ.biUnion fun j : Fin N => {G.circuit.sinks j 0, G.circuit.sinks j 1, G.circuit.sinks j 2}
        let marked := 𝒜 ∪ sinkLabels
        have hmarked_card : marked.card ≤ 3 + 2 * r' + 3 * N := by
          have hs_le : sinkLabels.card ≤ 3 * N := by
            calc sinkLabels.card ≤ ∑ _j : Fin N, (({G.circuit.sinks _j 0, G.circuit.sinks _j 1, G.circuit.sinks _j 2} : Finset _).card) :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _j : Fin N, 3 := Finset.sum_le_sum fun j _ =>
                  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
              _ = 3 * N := by simp [mul_comm]
          have hmu := Finset.card_union_le 𝒜 sinkLabels
          change (𝒜 ∪ sinkLabels).card ≤ _
          omega
        -- Apply Lemma 6(2): backward pruning
        obtain ⟨K_kept, subst, hK_card, hsubst_mark, hmark_kept, hkept_props, hbyp_props⟩ :=
          lemma6_part2_backward_pruning G.circuit marked (fun u hu => Finset.mem_union_left _ (hsrcA u hu))
        -- Apply Lemma 6(3): degeneracy k'-coloring of G_conf
        set k' := 1 + Nat.sqrt (18 * N + 8 * r' + 12)
        have hK_le' : K_kept.card ≤ 2 * (3 + 2 * r' + 3 * N) := by omega
        obtain ⟨col, hcol_par, hcol_sink⟩ :=
          lemma6_part3_conflict_coloring G.circuit G.feasible K_kept subst hK_le' (fun w hw => (hkept_props w hw).2.1)
        -- Apply Lemma 7: anchor placement and k'-element sets P i on each line i
        have hp_ge' : max (2 * (100 * (r' + 1) ^ 3))
            (8 * r' * (100 * (r' + 1) ^ 3) ^ ((r' - 1).choose 2) * (1 + r' * (3 + 2 * r')) * k') ≤ p := by
          have hB' : 100 * (r' + 1) ^ 3 ≤ B := by
            have : r' + 1 ≤ r + 1 := by omega
            have : (r' + 1) ^ 3 ≤ (r + 1) ^ 3 := Nat.pow_le_pow_left this 3
            exact Nat.mul_le_mul_left 100 this
          have hch' : (r' - 1).choose 2 ≤ (r - 1).choose 2 := Nat.choose_le_choose 2 (by omega)
          have hB_pos : 1 ≤ B := by
            have : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow 3 (r + 1) (by omega)
            dsimp only [B]; omega
          have hH' : (100 * (r' + 1) ^ 3) ^ ((r' - 1).choose 2) ≤ H :=
            (Nat.pow_le_pow_left hB' _).trans (Nat.pow_le_pow_right hB_pos hch')
          have hk' : k' ≤ k := Nat.add_le_add_left (Nat.sqrt_le_sqrt (by omega)) 1
          have hprod1 : 8 * r' * (100 * (r' + 1) ^ 3) ^ ((r' - 1).choose 2) ≤ 8 * r * H :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 8 hr'_le) hH'
          have hprod2 : (1 + r' * (3 + 2 * r')) * k' ≤ (1 + r * b) * k :=
            Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul hr'_le (by omega)) 1) hk'
          have h1 : 2 * (100 * (r' + 1) ^ 3) ≤ 2 * B := Nat.mul_le_mul_left 2 hB'
          have h2 : 8 * r' * (100 * (r' + 1) ^ 3) ^ ((r' - 1).choose 2) * (1 + r' * (3 + 2 * r')) * k' ≤
              8 * r * H * (1 + r * b) * k := by
            calc 8 * r' * (100 * (r' + 1) ^ 3) ^ ((r' - 1).choose 2) * (1 + r' * (3 + 2 * r')) * k'
                = (8 * r' * (100 * (r' + 1) ^ 3) ^ ((r' - 1).choose 2)) * ((1 + r' * (3 + 2 * r')) * k') := by ring
              _ ≤ (8 * r * H) * ((1 + r * b) * k) := Nat.mul_le_mul hprod1 hprod2
              _ = 8 * r * H * (1 + r * b) * k := by ring
          exact le_trans (max_le_max h1 h2) hp_ge
        obtain ⟨vA, P, hvA_nz, hvA_inj, hvA_col, hP_props, hCond1, hCond2, hCond3⟩ :=
          lemma7_cells hr'1 G.circuit rep 𝒜 anch1 anch2 lineOf hsrcA hA_card hdist_lines hlineOf
            hanch hanch_lt k' (by omega) p hp_ge'
        -- Enumerate each P i by Fin k'
        let enumP (i : Fin r') : Fin k' ≃ P i :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, (hP_props i).1])).symm
        -- Define v_kept on all labels: anchors get vA u; nonanchor gates get enumP (lineOf w) (col u)!
        let v_kept : Fin (3 + G.L) → (Fin 3 → ZMod p) := fun u =>
          if u ∈ 𝒜 then vA u
          else if hu3 : u.val < 3 then vA u
          else (enumP (lineOf ⟨u.val - 3, by omega⟩) (col u)).1
        -- Final assignment: v_final u := v_kept (subst u)!
        let v_final : Fin (3 + G.L) → (Fin 3 → ZMod p) := fun u => v_kept (subst u)
        have hsubst_onLine := (lemma6_part2_pruning_lines G.circuit rep lineOf hlineOf
          K_kept subst (fun u hu => hsubst_mark u (Finset.mem_union_left _ (hsrcA u hu)))
          (fun w hw => (hkept_props w hw).1)
          (fun w hw i hi => hnonanch_uniq w
            (fun hA => hw (hmark_kept w (Finset.mem_union_left _ hA))) i hi)
          hbyp_props).1
        -- Helper: for any label u on line i, v_kept u lies on L_i = span {vA (anch1 i), vA (anch2 i)}
        have ha1_nz : ∀ i : Fin r', vA (anch1 i) ≠ 0 := fun i => hvA_nz _ (hanch i).1
        have ha2_nz : ∀ i : Fin r', vA (anch2 i) ≠ 0 := fun i => hvA_nz _ (hanch i).2.1
        have ha12_ne : ∀ i : Fin r', anch1 i ≠ anch2 i := fun i h => by have := (hanch i).2.2.1; rw [h] at this; omega
        have ha12_np : ∀ i : Fin r', ¬ PropEq (vA (anch1 i)) (vA (anch2 i)) := fun i =>
          hvA_inj _ (hanch i).1 _ (hanch i).2.1 (ha12_ne i)
        have honLine_iff : ∀ (i : Fin r') (x : Fin (3 + G.L)),
            G.circuit.OnGateLine (rep i) x ↔ G.circuit.SymCollinear (anch1 i) (anch2 i) x := by
          intro i x
          constructor
          · intro hx
            exact G.circuit.symCollinear_of_on_line (G.circuit.par_ne (rep i)) (hanch i).2.2.2.1 (hanch i).2.2.2.2 hx
          · intro hx
            have h1 := G.circuit.symCollinear_of_on_line (G.circuit.par_ne (rep i)) (hanch i).2.2.2.1 (hanch i).2.2.2.2 (G.circuit.onGateLine_parA (rep i))
            have h2 := G.circuit.symCollinear_of_on_line (G.circuit.par_ne (rep i)) (hanch i).2.2.2.1 (hanch i).2.2.2.2 (G.circuit.onGateLine_parC (rep i))
            exact G.circuit.symCollinear_of_on_line (ha12_ne i) h1 h2 hx
        have hvkept_on_Li : ∀ (u : Fin (3 + G.L)) (i : Fin r'),
            G.circuit.OnGateLine (rep i) u →
            v_kept u ≠ 0 ∧ v_kept u ∈ Submodule.span (ZMod p) ({vA (anch1 i), vA (anch2 i)} : Set (Fin 3 → ZMod p)) := by
          intro u i hon
          dsimp only [v_kept]
          by_cases huA : u ∈ 𝒜
          · simp only [huA, ↓reduceIte]
            refine ⟨hvA_nz u huA, (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mp ?_⟩
            exact (hvA_col _ (hanch i).1 _ (hanch i).2.1 u huA).mpr ((honLine_iff i u).mp hon)
          · have hu3 : ¬ u.val < 3 := fun h => huA (hsrcA u h)
            simp only [huA, hu3, ↓reduceIte, ↓reduceDIte]
            let w : Fin G.L := ⟨u.val - 3, by omega⟩
            have hu_eq : u = ⟨3 + w.val, by omega⟩ := Fin.ext (by dsimp only [w]; omega)
            have hi_eq : i = lineOf w := hnonanch_uniq w (hu_eq ▸ huA) i (hu_eq ▸ hon)
            have hmemP := (enumP (lineOf w) (col u)).2
            rw [hi_eq]
            exact ⟨((hP_props (lineOf w)).2.1 _ hmemP).1,
              (collinear_iff_mem_span_pair (ha1_nz (lineOf w)) (ha2_nz (lineOf w)) (ha12_np (lineOf w))).mp
                ((hP_props (lineOf w)).2.1 _ hmemP).2⟩
        -- Helper: two distinct labels x ≠ y on line i with col x ≠ col y get non-proportional v_kept!
        have hvkept_np : ∀ (x y : Fin (3 + G.L)) (i : Fin r'),
            x ≠ y → col x ≠ col y →
            G.circuit.OnGateLine (rep i) x → G.circuit.OnGateLine (rep i) y →
            ¬ PropEq (v_kept x) (v_kept y) := by
          intro x y i hxy hcol_xy honx hony
          dsimp only [v_kept]
          by_cases hxA : x ∈ 𝒜 <;> by_cases hyA : y ∈ 𝒜
          · simp only [hxA, hyA, ↓reduceIte]; exact hvA_inj x hxA y hyA hxy
          · have hy3 : ¬ y.val < 3 := fun h => hyA (hsrcA y h)
            simp only [hxA, hyA, hy3, ↓reduceIte, ↓reduceDIte]
            exact fun hpeq => (hCond1 _ _ (enumP _ (col y)).2).1 x hxA (propEq_symm hpeq)
          · have hx3 : ¬ x.val < 3 := fun h => hxA (hsrcA x h)
            simp only [hxA, hyA, hx3, ↓reduceIte, ↓reduceDIte]
            exact (hCond1 _ _ (enumP _ (col x)).2).1 y hyA
          · have hx3 : ¬ x.val < 3 := fun h => hxA (hsrcA x h)
            have hy3 : ¬ y.val < 3 := fun h => hyA (hsrcA y h)
            simp only [hxA, hyA, hx3, hy3, ↓reduceIte, ↓reduceDIte]
            let wx : Fin G.L := ⟨x.val - 3, by omega⟩
            let wy : Fin G.L := ⟨y.val - 3, by omega⟩
            have hix : i = lineOf wx := hnonanch_uniq wx (by have : x = ⟨3 + wx.val, by omega⟩ := Fin.ext (by dsimp only [wx]; omega); exact this ▸ hxA) i (by have : x = ⟨3 + wx.val, by omega⟩ := Fin.ext (by dsimp only [wx]; omega); exact this ▸ honx)
            have hiy : i = lineOf wy := hnonanch_uniq wy (by have : y = ⟨3 + wy.val, by omega⟩ := Fin.ext (by dsimp only [wy]; omega); exact this ▸ hyA) i (by have : y = ⟨3 + wy.val, by omega⟩ := Fin.ext (by dsimp only [wy]; omega); exact this ▸ hony)
            have hl_eq : lineOf wx = lineOf wy := hix.symm.trans hiy
            have hne_pt : (enumP (lineOf wx) (col x)).1 ≠ (enumP (lineOf wy) (col y)).1 := by
              intro heq
              rw [hl_eq] at heq
              exact hcol_xy ((enumP (lineOf wy)).injective (Subtype.ext heq))
            rw [hl_eq] at hne_pt ⊢
            exact (hP_props (lineOf wy)).2.2 _ (enumP _ (col x)).2 _ (enumP _ (col y)).2 hne_pt
        -- Lift v_final to a scalar linear code of 𝒩 over ZMod p!
        apply G.liftToCode (ZMod p) v_final
        · -- Every gate w satisfies v_final (3 + w) ∈ span {v_final (parA w), v_final (parC w)}!
          intro w
          by_cases hwK : w ∈ K_kept
          · -- Kept gate: a_fin = subst (parA w) and c_fin = subst (parC w) are distinct, differently colored, on lineOf w!
            let i := lineOf w
            let a_fin := subst (G.circuit.parA w)
            let c_fin := subst (G.circuit.parC w)
            have ha_on : G.circuit.OnGateLine (rep i) a_fin := hsubst_onLine _ i (hlineOf w).1
            have hc_on : G.circuit.OnGateLine (rep i) c_fin := hsubst_onLine _ i (hlineOf w).2
            have hw_on : G.circuit.OnGateLine (rep i) ⟨3 + w.val, by omega⟩ :=
              G.circuit.onGateLine_of_sameLine (hlineOf w) (G.circuit.onGateLine_self w)
            have ha_mem := hvkept_on_Li a_fin i ha_on
            have hc_mem := hvkept_on_Li c_fin i hc_on
            have hw_mem := hvkept_on_Li ⟨3 + w.val, by omega⟩ i hw_on
            have hnp := hvkept_np a_fin c_fin i (hkept_props w hwK).2.1 (hcol_par w hwK) ha_on hc_on
            -- Two non-proportional points on L_i span L_i!
            have hspan_eq : Submodule.span (ZMod p) ({vA (anch1 i), vA (anch2 i)} : Set (Fin 3 → ZMod p)) ≤
                Submodule.span (ZMod p) ({v_kept a_fin, v_kept c_fin} : Set (Fin 3 → ZMod p)) := by
              have hcol1 := (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mpr ha_mem.2
              have hcol2 := (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mpr hc_mem.2
              have hboth := unique_line_intersection ha_mem.1 hc_mem.1 hnp (ha1_nz i) (ha2_nz i) (ha12_np i)
                ha_mem.1 hc_mem.1 hnp
                (by unfold Collinear; rw [det3_eq]; ring) (by unfold Collinear; rw [det3_eq]; ring) hcol1 hcol2
              rw [Submodule.span_le]; rintro z (rfl | rfl)
              · exact (collinear_iff_mem_span_pair ha_mem.1 hc_mem.1 hnp).mp hboth.1
              · exact (collinear_iff_mem_span_pair ha_mem.1 hc_mem.1 hnp).mp hboth.2
            dsimp only [v_final]
            rw [(hkept_props w hwK).1]
            exact hspan_eq hw_mem.2
          · -- Unkept gate: copies one of its two parents!
            dsimp only [v_final]
            rcases hbyp_props w hwK with hA | hC
            · rw [hA]; exact Submodule.subset_span (by simp)
            · rw [hC]; exact Submodule.subset_span (by simp)
        · -- Every sink triple (x, y, z) has det ≠ 0!
          intro j
          let x := G.circuit.sinks j 0
          let y := G.circuit.sinks j 1
          let z := G.circuit.sinks j 2
          have hxM : x ∈ marked := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [x]⟩)
          have hyM : y ∈ marked := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [y]⟩)
          have hzM : z ∈ marked := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, by simp [z]⟩)
          change ¬ Collinear (v_final x) (v_final y) (v_final z)
          dsimp only [v_final]
          rw [hsubst_mark x hxM, hsubst_mark y hyM, hsubst_mark z hzM]
          have hsym_nc : ¬ G.circuit.SymCollinear x y z := G.feasible j
          have hxy_col : col x ≠ col y := hcol_sink j 0 1 (by decide)
          have hxz_col : col x ≠ col z := hcol_sink j 0 2 (by decide)
          have hyz_col : col y ≠ col z := hcol_sink j 1 2 (by decide)
          -- Helper for 2 anchors + 1 nonanchor
          have h2A1N : ∀ (a1 a2 u : Fin (3 + G.L)), a1 ∈ 𝒜 → a2 ∈ 𝒜 → u ∉ 𝒜 →
              ¬ G.circuit.SymCollinear a1 a2 u → ¬ Collinear (v_kept a1) (v_kept a2) (v_kept u) := by
            intro a1 a2 u ha1 ha2 huA hnc hcol
            have hu3 : ¬ u.val < 3 := fun h => huA (hsrcA u h)
            have ha12 : a1 ≠ a2 := fun h => hnc (by rw [h]; unfold GenericBinaryCircuit.SymCollinear; rw [det3_eq]; ring)
            dsimp only [v_kept] at hcol
            simp only [ha1, ha2, huA, hu3, ↓reduceIte, ↓reduceDIte] at hcol
            let wu : Fin G.L := ⟨u.val - 3, by omega⟩
            have hu_eq : u = ⟨3 + wu.val, by omega⟩ := Fin.ext (by dsimp only [wu]; omega)
            have hboth : G.circuit.OnGateLine (rep (lineOf wu)) a1 ∧ G.circuit.OnGateLine (rep (lineOf wu)) a2 := by
              by_contra hnot
              exact (hCond1 (lineOf wu) _ (enumP _ (col u)).2).2.2 a1 ha1 a2 ha2 ha12 hnot hcol
            have hu_on : G.circuit.OnGateLine (rep (lineOf wu)) u :=
              hu_eq ▸ G.circuit.onGateLine_of_sameLine (hlineOf wu) (G.circuit.onGateLine_self wu)
            exact hnc (G.circuit.symCollinear_of_on_line (G.circuit.par_ne (rep (lineOf wu))) hboth.1 hboth.2 hu_on)
          -- Helper for 1 anchor + 2 nonanchors
          have h1A2N : ∀ (a u1 u2 : Fin (3 + G.L)), a ∈ 𝒜 → u1 ∉ 𝒜 → u2 ∉ 𝒜 →
              col u1 ≠ col u2 → ¬ G.circuit.SymCollinear a u1 u2 →
              ¬ Collinear (v_kept a) (v_kept u1) (v_kept u2) := by
            intro a u1 u2 ha hu1A hu2A hcol12 hnc hcol
            have hu1_3 : ¬ u1.val < 3 := fun h => hu1A (hsrcA u1 h)
            have hu2_3 : ¬ u2.val < 3 := fun h => hu2A (hsrcA u2 h)
            dsimp only [v_kept] at hcol
            simp only [ha, hu1A, hu2A, hu1_3, hu2_3, ↓reduceIte, ↓reduceDIte] at hcol
            let w1 : Fin G.L := ⟨u1.val - 3, by omega⟩
            let w2 : Fin G.L := ⟨u2.val - 3, by omega⟩
            have hu1_eq : u1 = ⟨3 + w1.val, by omega⟩ := Fin.ext (by dsimp only [w1]; omega)
            have hu2_eq : u2 = ⟨3 + w2.val, by omega⟩ := Fin.ext (by dsimp only [w2]; omega)
            by_cases hl : lineOf w1 = lineOf w2
            · -- Same line i: their distinct colors span L_i, so vA a ∈ L_i => a on line i symbolically!
              let i := lineOf w1
              have hne_pt : (enumP i (col u1)).1 ≠ (enumP i (col u2)).1 := fun h =>
                hcol12 ((enumP i).injective (Subtype.ext h))
              have hnp_pt := (hP_props i).2.2 _ (enumP i (col u1)).2 _ (enumP i (col u2)).2 hne_pt
              have h1_on := ((hP_props i).2.1 _ (enumP i (col u1)).2)
              have h2_on := ((hP_props i).2.1 _ (enumP i (col u2)).2)
              have hcol' : Collinear (enumP i (col u1)).1 (enumP i (col u2)).1 (vA a) := by
                rw [← hl] at hcol
                unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol
              have ha_on_Li : Collinear (vA (anch1 i)) (vA (anch2 i)) (vA a) := by
                have hsp1 := (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mp h1_on.2
                have hsp2 := (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mp h2_on.2
                have hspa := (collinear_iff_mem_span_pair h1_on.1 h2_on.1 hnp_pt).mp hcol'
                have hsub : Submodule.span (ZMod p) ({(enumP i (col u1)).1, (enumP i (col u2)).1} : Set _) ≤
                    Submodule.span (ZMod p) ({vA (anch1 i), vA (anch2 i)} : Set _) := by
                  rw [Submodule.span_le]; rintro q (rfl | rfl) <;> assumption
                exact (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mpr (hsub hspa)
              have ha_sym : G.circuit.OnGateLine (rep i) a :=
                (honLine_iff i a).mpr ((hvA_col _ (hanch i).1 _ (hanch i).2.1 a ha).mp ha_on_Li)
              have hu1_sym : G.circuit.OnGateLine (rep i) u1 :=
                hu1_eq ▸ G.circuit.onGateLine_of_sameLine (hlineOf w1) (G.circuit.onGateLine_self w1)
              have hu2_sym : G.circuit.OnGateLine (rep i) u2 := by
                have hl' : i = lineOf w2 := hl
                exact hu2_eq ▸ G.circuit.onGateLine_of_sameLine (hl'.symm ▸ hlineOf w2) (G.circuit.onGateLine_self w2)
              exact hnc (G.circuit.symCollinear_of_on_line (G.circuit.par_ne (rep i)) ha_sym hu1_sym hu2_sym)
            · exact hCond3 a ha (lineOf w1) (lineOf w2) hl _ (enumP _ (col u1)).2 _ (enumP _ (col u2)).2 hcol
          -- Helper for 0 anchors (3 nonanchors):
          have h0A3N : ∀ (u1 u2 u3 : Fin (3 + G.L)), u1 ∉ 𝒜 → u2 ∉ 𝒜 → u3 ∉ 𝒜 →
              col u1 ≠ col u2 → col u1 ≠ col u3 → col u2 ≠ col u3 →
              ¬ G.circuit.SymCollinear u1 u2 u3 → ¬ Collinear (v_kept u1) (v_kept u2) (v_kept u3) := by
            intro u1 u2 u3 hu1 hu2 hu3 hc12 hc13 hc23 hnc hcol
            have hu1_3 : ¬ u1.val < 3 := fun h => hu1 (hsrcA u1 h)
            have hu2_3 : ¬ u2.val < 3 := fun h => hu2 (hsrcA u2 h)
            have hu3_3 : ¬ u3.val < 3 := fun h => hu3 (hsrcA u3 h)
            dsimp only [v_kept] at hcol
            simp only [hu1, hu2, hu3, hu1_3, hu2_3, hu3_3, ↓reduceIte, ↓reduceDIte] at hcol
            let w1 : Fin G.L := ⟨u1.val - 3, by omega⟩
            let w2 : Fin G.L := ⟨u2.val - 3, by omega⟩
            let w3 : Fin G.L := ⟨u3.val - 3, by omega⟩
            have hu1_eq : u1 = ⟨3 + w1.val, by omega⟩ := Fin.ext (by dsimp only [w1]; omega)
            have hu2_eq : u2 = ⟨3 + w2.val, by omega⟩ := Fin.ext (by dsimp only [w2]; omega)
            have hu3_eq : u3 = ⟨3 + w3.val, by omega⟩ := Fin.ext (by dsimp only [w3]; omega)
            -- Helper when two share line i and third is on line j ≠ i
            have h2same1diff : ∀ (i j : Fin r') (q1 q2 q3 : Fin 3 → ZMod p),
                i ≠ j → q1 ∈ P i → q2 ∈ P i → q1 ≠ q2 → q3 ∈ P j → ¬ Collinear q1 q2 q3 := by
              intro i j q1 q2 q3 hij hq1 hq2 hq12 hq3 hcol'
              have h1 := (hP_props i).2.1 q1 hq1
              have h2 := (hP_props i).2.1 q2 hq2
              have hnp := (hP_props i).2.2 q1 hq1 q2 hq2 hq12
              have hsp1 := (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mp h1.2
              have hsp2 := (collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mp h2.2
              have hsp3 := (collinear_iff_mem_span_pair h1.1 h2.1 hnp).mp hcol'
              have hsub : Submodule.span (ZMod p) ({q1, q2} : Set _) ≤
                  Submodule.span (ZMod p) ({vA (anch1 i), vA (anch2 i)} : Set _) := by
                rw [Submodule.span_le]; rintro q (rfl | rfl) <;> assumption
              exact (hCond1 j q3 hq3).2.1 i hij ((collinear_iff_mem_span_pair (ha1_nz i) (ha2_nz i) (ha12_np i)).mpr (hsub hsp3))
            by_cases h12 : lineOf w1 = lineOf w2
            · by_cases h13 : lineOf w1 = lineOf w3
              · -- All 3 on same line => symbolically collinear!
                exfalso; apply hnc
                exact G.circuit.symCollinear_of_on_line (G.circuit.par_ne (rep (lineOf w1)))
                  (hu1_eq ▸ G.circuit.onGateLine_of_sameLine (hlineOf w1) (G.circuit.onGateLine_self w1))
                  (hu2_eq ▸ G.circuit.onGateLine_of_sameLine (h12 ▸ hlineOf w2) (G.circuit.onGateLine_self w2))
                  (hu3_eq ▸ G.circuit.onGateLine_of_sameLine (h13 ▸ hlineOf w3) (G.circuit.onGateLine_self w3))
              · rw [← h12] at hcol
                exact h2same1diff (lineOf w1) (lineOf w3) _ _ _ h13 (enumP _ (col u1)).2 (enumP _ (col u2)).2
                  (fun h => hc12 ((enumP _).injective (Subtype.ext h))) (enumP _ (col u3)).2 hcol
            · by_cases h13 : lineOf w1 = lineOf w3
              · rw [← h13] at hcol
                exact h2same1diff (lineOf w1) (lineOf w2) _ _ _ h12 (enumP _ (col u1)).2 (enumP _ (col u3)).2
                  (fun h => hc13 ((enumP _).injective (Subtype.ext h))) (enumP _ (col u2)).2
                  (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol)
              · by_cases h23 : lineOf w2 = lineOf w3
                · rw [← h23] at hcol
                  exact h2same1diff (lineOf w2) (lineOf w1) _ _ _ (Ne.symm h12) (enumP _ (col u2)).2 (enumP _ (col u3)).2
                    (fun h => hc23 ((enumP _).injective (Subtype.ext h))) (enumP _ (col u1)).2
                    (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol)
                · exact hCond2 (lineOf w1) (lineOf w2) (lineOf w3) h12 h13 h23 _ (enumP _ (col u1)).2
                    _ (enumP _ (col u2)).2 _ (enumP _ (col u3)).2 hcol
          -- Split on membership of x, y, z in 𝒜!
          by_cases hxA : x ∈ 𝒜 <;> by_cases hyA : y ∈ 𝒜 <;> by_cases hzA : z ∈ 𝒜
          · dsimp only [v_kept]; simp only [hxA, hyA, hzA, ↓reduceIte]
            exact fun hcol => hsym_nc ((hvA_col x hxA y hyA z hzA).mp hcol)
          · exact h2A1N x y z hxA hyA hzA hsym_nc
          · intro hcol
            exact h2A1N x z y hxA hzA hyA (fun h => hsym_nc (G.circuit.symCollinear_perm h).1)
              (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol)
          · exact h1A2N x y z hxA hyA hzA hyz_col hsym_nc
          · intro hcol
            exact h2A1N y z x hyA hzA hxA (fun h => hsym_nc (G.circuit.symCollinear_perm h).2.2.2.1)
              (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol)
          · intro hcol
            exact h1A2N y x z hyA hxA hzA hxz_col (fun h => hsym_nc (G.circuit.symCollinear_perm h).2.1)
              (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination -hcol)
          · intro hcol
            exact h1A2N z x y hzA hxA hyA hxy_col (fun h => hsym_nc (G.circuit.symCollinear_perm h).2.2.1)
              (by unfold Collinear at hcol ⊢; rw [det3_eq] at hcol ⊢; linear_combination hcol)
          · exact h0A3N x y z hxA hyA hzA hxy_col hxz_col hyz_col hsym_nc
    refine ⟨hprime_sol, ?_⟩
    -- Bertrand's postulate gives a prime p with M0 ≤ p ≤ 2 * M0!
    set M0 := max (2 * B) (8 * r * H * (1 + r * b) * k)
    have hM0_pos : 1 ≤ M0 := by
      have : 2 * B ≤ M0 := le_max_left _ _
      have : 1 ≤ B := by
        have : 1 ≤ (r + 1) ^ 3 := Nat.one_le_pow 3 (r + 1) (by omega)
        dsimp only [B]; omega
      omega
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul M0 (by omega)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hsol_p : IsSolvableOver 𝒩 (ZMod p) := hprime_sol p (by omega)
    have hq_le : qMinNet 𝒩 ≤ p := by
      unfold qMinNet
      exact Nat.sInf_le ⟨ZMod p, inferInstance, inferInstance, ZMod.card p, hsol_p⟩
    exact le_trans hq_le hp_le

/-! ### Part (b): Sharpness at `r = 1` (`q(𝒩) = Θ(√N)`) -/

/-- Explicit list of `N` sinks for the `r = 1` sharpness family:
the `m.choose 2` triples `(2, 3 + i, 3 + j)` (`0 ≤ i < j < m`), padded with `(0, 1, 2)` to reach `N`. -/
def r1SinkList (N m : ℕ) : List (Fin 3 → Fin (3 + m)) :=
  let pairs := ((List.finRange m).flatMap fun i =>
    ((List.finRange m).filter fun j => i.val < j.val).map fun j =>
      ![(⟨2, by omega⟩ : Fin (3 + m)), ⟨3 + i.val, by omega⟩, ⟨3 + j.val, by omega⟩])
  pairs ++ List.replicate (N - pairs.length) ![(⟨0, by omega⟩ : Fin (3 + m)), ⟨1, by omega⟩, ⟨2, by omega⟩]

lemma r1Pairs_length (m : ℕ) :
    ((List.finRange m).flatMap fun i =>
      ((List.finRange m).filter fun j => i.val < j.val).map fun j =>
        ![(⟨2, by omega⟩ : Fin (3 + m)), ⟨3 + i.val, by omega⟩, ⟨3 + j.val, by omega⟩]).length = m.choose 2 := by
  have h1 : ∀ i : Fin m, (((List.finRange m).filter fun j => i.val < j.val).map fun j =>
      ![(⟨2, by omega⟩ : Fin (3 + m)), ⟨3 + i.val, by omega⟩, ⟨3 + j.val, by omega⟩]).length = m - 1 - i.val := by
    intro i
    rw [List.length_map]
    have hnd : ((List.finRange m).filter fun j => i.val < j.val).Nodup :=
      (List.nodup_finRange m).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    have heq : ((List.finRange m).filter fun j => i.val < j.val).toFinset =
        Finset.univ.filter fun j : Fin m => i.val < j.val := by
      ext j; simp
    rw [heq]
    let f : Fin m → ℕ := fun j => j.val - (i.val + 1)
    have hinj : Set.InjOn f (Finset.univ.filter fun j : Fin m => i.val < j.val) := by
      intro a ha b hb h
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      dsimp only [f] at h; exact Fin.ext (by omega)
    have himg : (Finset.univ.filter fun j : Fin m => i.val < j.val).image f = Finset.range (m - 1 - i.val) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range, f]
      constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro hx; have := i.isLt; exact ⟨⟨i.val + 1 + x, by omega⟩, by dsimp; omega, by dsimp; omega⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]
  rw [List.length_flatMap, List.map_congr_left fun i _ => h1 i]
  have hsum : (List.map (fun i : Fin m => m - 1 - i.val) (List.finRange m)).sum = ∑ i : Fin m, (m - 1 - i.val) := by
    rw [← List.sum_toFinset _ (List.nodup_finRange m)]
    have : (List.finRange m).toFinset = Finset.univ := by ext x; simp
    rw [this]
  -- Wait: use Finset.sum_fin_eq_sum_range directly via List.sum_map!
  have hsum2 : (List.map (fun i : Fin m => m - 1 - i.val) (List.finRange m)).sum = ∑ i ∈ Finset.range m, (m - 1 - i) := by
    clear hsum h1
    induction m with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Finset.sum_range_succ']
      have hmap : List.map ((fun i : Fin (n + 1) => n + 1 - 1 - i.val) ∘ Fin.succ) (List.finRange n) =
          List.map (fun i : Fin n => n - 1 - i.val) (List.finRange n) := by
        apply List.map_congr_left; intro i _; simp; omega
      rw [hmap, ih]
      simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      have hrg : ∑ k ∈ Finset.range n, (n - (k + 1)) = ∑ k ∈ Finset.range n, (n - 1 - k) :=
        Finset.sum_congr rfl fun k _ => by omega
      rw [hrg]; ring
  rw [hsum2]
  have hrev : ∑ i ∈ Finset.range m, (m - 1 - i) = ∑ i ∈ Finset.range m, i := by
    rw [← Finset.sum_range_reflect (fun i => i) m]
  rw [hrev, Finset.sum_range_id, Nat.choose_two_right]

lemma r1SinkList_length (N m : ℕ) (hmN : m.choose 2 ≤ N) :
    (r1SinkList N m).length = N := by
  unfold r1SinkList
  rw [List.length_append, List.length_replicate, r1Pairs_length m]
  omega

/-- Explicit `N`-sink rate-3 subtree DAG for Theorem 3(b) (`r = 1` sharpness). -/
abbrev dagR1 (N m : ℕ) (hmN : m.choose 2 ≤ N) : SubtreeDAG N 3 where
  n := 3 + m
  hn := by omega
  parents := fun i =>
    if i.val < 3 then ∅
    else ({(⟨0, by omega⟩ : Fin (3 + m)), (⟨1, by omega⟩ : Fin (3 + m))} : Finset (Fin (3 + m)))
  parents_lt := by
    intro i p hp
    split_ifs at hp with h3
    · exact absurd hp (Finset.notMem_empty _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl <;> (change _ < i.val; dsimp; omega)
  parents_source := by
    intro i hi; simp [hi]
  parents_nonempty := by
    intro i hi
    have hnot : ¬ i.val < 3 := by omega
    simp only [hnot, ↓reduceIte]
    exact ⟨⟨0, by omega⟩, by simp⟩
  sinks := fun j => (r1SinkList N m)[j.val]'(by rw [r1SinkList_length N m hmN]; exact j.isLt)

lemma dagR1_disjoint (N m : ℕ) (hmN : m.choose 2 ≤ N) :
    ∀ j : Fin N, HasVertexDisjointPaths (dagR1 N m hmN) ((dagR1 N m hmN).sinkSet j) 3 := by
  intro j
  let u0 : Fin (3 + m) := ⟨0, by omega⟩
  let u1 : Fin (3 + m) := ⟨1, by omega⟩
  let u2 : Fin (3 + m) := ⟨2, by omega⟩
  let r_node : Fin m → Fin (3 + m) := fun i => ⟨3 + i.val, by omega⟩
  have s0 : VertexPathFromS (dagR1 N m hmN) u0 [u0] := VertexPathFromS.source (Γ := dagR1 N m hmN) u0 (by simp [u0])
  have s1 : VertexPathFromS (dagR1 N m hmN) u1 [u1] := VertexPathFromS.source (Γ := dagR1 N m hmN) u1 (by simp [u1])
  have s2 : VertexPathFromS (dagR1 N m hmN) u2 [u2] := VertexPathFromS.source (Γ := dagR1 N m hmN) u2 (by simp [u2])
  have e0r : ∀ i : Fin m, u0 ∈ (dagR1 N m hmN).parents (r_node i) := by
    intro i; simp [dagR1, r_node, u0, show ¬ (3 + i.val < 3) by omega]
  have e1r : ∀ i : Fin m, u1 ∈ (dagR1 N m hmN).parents (r_node i) := by
    intro i; simp [dagR1, r_node, u1, show ¬ (3 + i.val < 3) by omega]
  let t := (r1SinkList N m)[j.val]'(by rw [r1SinkList_length N m hmN]; exact j.isLt)
  have ht_mem : t ∈ r1SinkList N m := List.getElem_mem _
  have hmem_sink : ∀ k : Fin 3, t k ∈ (dagR1 N m hmN).sinkSet j := fun k =>
    Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  unfold r1SinkList at ht_mem
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq, List.mem_replicate] at ht_mem
  rcases ht_mem with ⟨i, j', hij', ht⟩ | ⟨_, ht⟩
  · refine ⟨![u2, r_node i, r_node j'], ![ [u2], [u0, r_node i], [u1, r_node j'] ], ?_,
      path_vec3 s2 (.step s0 (e0r i)) (.step s1 (e1r j')),
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [← ht, u2] using hmem_sink 0
      · simpa [← ht, r_node] using hmem_sink 1
      · simpa [← ht, r_node] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2, r_node] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2, r_node] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1, r_node] at h1 h2; omega
  · refine ⟨![u0, u1, u2], ![ [u0], [u1], [u2] ], ?_, path_vec3 s0 s1 s2,
      list_disjoint_vec3 _ _ _ ?_ ?_ ?_⟩
    · intro k; fin_cases k
      · simpa [ht, u0] using hmem_sink 0
      · simpa [ht, u1] using hmem_sink 1
      · simpa [ht, u2] using hmem_sink 2
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u1] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u0, u2] at h1 h2; omega
    · intro x h1 h2; simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, u1, u2] at h1 h2; omega

/-- **Theorem 3(b)** (`thm:lines`): For every `N ≥ 3` and every `m ≥ 3` with `m.choose 2 ≤ N`
(in particular for the largest such `m`, satisfying `N < (m + 1).choose 2`, so `m = Θ(√N)`),
there exists an explicit `N`-sink rate-3 multicast network `𝒩` admitting a feasible generic
binary mixing circuit on a single mixing line (`r = 1`) such that every solving finite field `F`
satisfies `m ≤ Fintype.card F + 1` (and hence `m - 1 ≤ qMinNet 𝒩`). -/
theorem theorem3_lines_sharpness_r1 (N : ℕ) (hN : 3 ≤ N) (m : ℕ) (hm : 3 ≤ m) (hmN : m.choose 2 ≤ N) :
    ∃ (𝒩 : MulticastNetwork N 3) (G : GenericBinaryCircuitOf 𝒩),
      G.circuit.UsesAtMostLines 1 ∧
      (∀ (F : Type) [Field F] [Fintype F], IsSolvableOver 𝒩 F → m ≤ Fintype.card F + 1) ∧
      m - 1 ≤ qMinNet 𝒩 := by
  let Γ := dagR1 N m hmN
  have hΓn : Γ.n = 3 + m := rfl
  let hdisj := dagR1_disjoint N m hmN
  let 𝒩 := splitNetwork Γ hdisj
  -- Build the r = 1 generic binary mixing circuit for 𝒩!
  let C : GenericBinaryCircuit N m :=
    { parA := fun _ => ⟨0, by omega⟩
      parC := fun _ => ⟨1, by omega⟩
      parA_lt := fun w => by dsimp only; omega
      parC_lt := fun w => by dsimp only; omega
      par_ne := fun _ h => by have := congr_arg Fin.val h; dsimp only at this; omega
      sinks := Γ.sinks }
  have hC_feas : C.IsFeasible := by
    intro j hcol
    let t := (r1SinkList N m)[j.val]'(by rw [r1SinkList_length N m hmN]; exact j.isLt)
    have ht_mem : t ∈ r1SinkList N m := List.getElem_mem _
    unfold r1SinkList at ht_mem
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter, decide_eq_true_eq, List.mem_replicate] at ht_mem
    have hgate : ∀ i : Fin m, C.symVec ⟨3 + i.val, by omega⟩ = ![1, MvPolynomial.X i, 0] := by
      intro i
      rw [C.symVec_gate i]
      dsimp only [C]
      rw [C.symVec_zero, C.symVec_one]
      ext k; fin_cases k <;> simp
    unfold GenericBinaryCircuit.SymCollinear at hcol
    change Matrix.det (Matrix.of ![C.symVec (t 0), C.symVec (t 1), C.symVec (t 2)]) = 0 at hcol
    rcases ht_mem with ⟨i, j', hij', ht⟩ | ⟨_, ht⟩
    · rw [← ht] at hcol
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcol
      rw [C.symVec_two, hgate i, hgate j', det3_eq] at hcol
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcol
      have hXeq : (MvPolynomial.X j' : MvPolynomial (Fin m) ℚ) = MvPolynomial.X i := by
        linear_combination hcol
      have hval := congr_arg (MvPolynomial.eval fun k : Fin m => if k = j' then (1 : ℚ) else 0) hXeq
      have hne_ij' : i ≠ j' := ne_of_lt hij'
      simp [hne_ij'] at hval
    · rw [ht] at hcol
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hcol
      rw [C.symVec_zero, C.symVec_one, C.symVec_two, det3_eq] at hcol
      simp at hcol
  have hC_lines : C.UsesAtMostLines 1 := by
    refine ⟨1, le_refl 1, fun _ => ⟨0, by omega⟩, fun i j hij => absurd (Subsingleton.elim i j) hij, fun w => ⟨0, ?_⟩⟩
    exact ⟨C.onGateLine_parA _, C.onGateLine_parC _⟩
  let gateLabel (w : Fin m) : Fin Γ.n := ⟨3 + w.val, by omega⟩
  let gateNode (w : Fin m) : Fin 𝒩.graph.nV := splitInV Γ (gateLabel w)
  let splitLabel : SplitEdge Γ → Fin Γ.n
    | .srcToIn k => ⟨k.val, by omega⟩
    | .inToOut i => i
    | .parToIn _ p _ => p
    | .outToSink j k => Γ.sinks j k
  let edgeLabel (e : Fin 𝒩.graph.nE) : Option (Fin Γ.n) :=
    some (splitLabel ((allSplitEdges Γ)[e.val]'e.isLt))
  have hlabel (e : SplitEdge Γ) : edgeLabel (splitEdgeIdx Γ e) = some (splitLabel e) :=
    congr_arg (fun d => some (splitLabel d)) (allSplitEdges_get_splitEdgeIdx Γ e)
  let G : GenericBinaryCircuitOf 𝒩 := {
    L := m
    circuit := C
    feasible := hC_feas
    gateNode := gateNode
    edgeLabel := edgeLabel
    parentsAvailable := by
      intro w
      have incoming (k : Fin 2) :
          circuitLabelAvailable 𝒩 gateNode edgeLabel (gateNode w) w.val
            (⟨k.val, by omega⟩ : Fin Γ.n) := by
        let p : Fin Γ.n := ⟨k.val, by omega⟩
        have hp : p ∈ Γ.parents (gateLabel w) := by
          unfold Γ dagR1
          simp only [gateLabel, show ¬ 3 + w.val < 3 by omega, ite_false]
          fin_cases k <;> simp [p]
        let e := SplitEdge.parToIn (gateLabel w) p hp
        exact Or.inr (Or.inl ⟨splitEdgeIdx Γ e,
          splitGraph_dst_idx Γ e, hlabel e⟩)
      exact ⟨incoming 0, incoming 1⟩
    edgeAvailable := by
      intro e label he
      let d : SplitEdge Γ := (allSplitEdges Γ)[e.val]'e.isLt
      have hd : splitLabel d = label := Option.some.inj he
      change circuitLabelAvailable 𝒩 gateNode edgeLabel (splitEdgeSrc Γ d) m label
      rw [← hd]
      have copy (i : Fin Γ.n) :
          circuitLabelAvailable 𝒩 gateNode edgeLabel (splitOutV Γ i) m i :=
        Or.inr (Or.inl ⟨splitEdgeIdx Γ (.inToOut i),
          splitGraph_dst_idx Γ (.inToOut i), hlabel (.inToOut i)⟩)
      cases d with
      | srcToIn k => exact Or.inl ⟨rfl, k.isLt⟩
      | inToOut i =>
        by_cases hi : i.val < 3
        · let e' := SplitEdge.srcToIn (Γ := Γ) ⟨i.val, hi⟩
          exact Or.inr (Or.inl ⟨splitEdgeIdx Γ e',
            splitGraph_dst_idx Γ e',
            hlabel e'⟩)
        · let w : Fin m := ⟨i.val - 3, by omega⟩
          have hw : gateLabel w = i := Fin.ext (by dsimp [gateLabel, w]; omega)
          exact Or.inr (Or.inr ⟨w, w.isLt,
            by change splitInV Γ (gateLabel w) = splitInV Γ i; rw [hw],
            by change i.val = 3 + w.val; dsimp [w]; omega⟩)
      | parToIn _ p _ => exact copy p
      | outToSink j k => exact copy (Γ.sinks j k)
    sinkReceives := by
      intro j _ k
      exact ⟨splitEdgeIdx Γ (.outToSink j k),
        by change (splitGraph Γ).dst _ = _; rw [splitGraph_dst_idx]; rfl,
        hlabel (.outToSink j k)⟩ }
  -- Lower bound: any F-solution forces m ≤ Fintype.card F + 1!
  have hlb : ∀ (F : Type) [Field F] [Fintype F], IsSolvableOver 𝒩 F → m ≤ Fintype.card F + 1 := by
    intro F _ _ hsol
    obtain ⟨A⟩ := (lemma1_part2 (by omega) Γ hdisj F).mp hsol
    have h0_std : A.vec ⟨0, by omega⟩ = Pi.single (0 : Fin 3) 1 := A.source_std 0
    have h1_std : A.vec ⟨1, by omega⟩ = Pi.single (1 : Fin 3) 1 := A.source_std 1
    have h2_std : A.vec ⟨2, by omega⟩ = Pi.single (2 : Fin 3) 1 := A.source_std 2
    have hrel_span : ∀ i : Fin m, A.vec ⟨3 + i.val, by omega⟩ 2 = 0 := by
      intro i
      have hsp := A.localSpan ⟨3 + i.val, by omega⟩ (by dsimp; omega)
      have hpar : (Γ.parents ⟨3 + i.val, by omega⟩ : Set (Fin Γ.n)) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext x; simp [Γ, dagR1, show ¬ (3 + i.val < 3) by omega]
      rw [hpar, Set.image_pair, h0_std, h1_std, Submodule.mem_span_pair] at hsp
      rcases hsp with ⟨a, b, hab⟩
      have h2 := congr_fun hab 2
      simp at h2; exact h2.symm
    let proj : Fin m → Option F := fun i =>
      if A.vec ⟨3 + i.val, by omega⟩ 0 = 0 then none
      else some (A.vec ⟨3 + i.val, by omega⟩ 1 / A.vec ⟨3 + i.val, by omega⟩ 0)
    have hproj_inj : Function.Injective proj := by
      intro i j' hpeq
      by_contra hne
      have hdet_ne : ∀ a b : Fin m, a.val < b.val →
          Matrix.det (Matrix.of ![A.vec ⟨2, by omega⟩, A.vec ⟨3 + a.val, by omega⟩, A.vec ⟨3 + b.val, by omega⟩]) ≠ 0 := by
        intro a b hab
        have hmem : (![⟨2, by omega⟩, ⟨3 + a.val, by omega⟩, ⟨3 + b.val, by omega⟩] : Fin 3 → Fin (3 + m)) ∈ r1SinkList N m := by
          unfold r1SinkList; refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨a, List.mem_finRange _, ?_⟩)
          exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hab]⟩, rfl⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmem
        let j : Fin N := ⟨idx, by rw [r1SinkList_length N m hmN] at hidx_lt; exact hidx_lt⟩
        have hli := A.sinkIndep j
        have heq : (fun k : Fin 3 => A.vec (Γ.sinks j k)) =
            ![A.vec ⟨2, by omega⟩, A.vec ⟨3 + a.val, by omega⟩, A.vec ⟨3 + b.val, by omega⟩] := by
          funext k; change A.vec ((r1SinkList N m)[idx] k) = _; rw [hidx_eq]; fin_cases k <;> rfl
        rw [heq] at hli
        exact (linearIndependent_fin3_iff_det_ne_zero _ _ _).mp hli
      have hdet0 : Matrix.det (Matrix.of ![A.vec ⟨2, by omega⟩, A.vec ⟨3 + i.val, by omega⟩, A.vec ⟨3 + j'.val, by omega⟩]) = 0 := by
        rw [h2_std, det3_eq, hrel_span i, hrel_span j']
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
          Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2)]
        dsimp only [proj] at hpeq
        by_cases hi0 : A.vec ⟨3 + i.val, by omega⟩ 0 = 0 <;>
        by_cases hj0 : A.vec ⟨3 + j'.val, by omega⟩ 0 = 0 <;>
        simp only [hi0, hj0, ↓reduceIte] at hpeq
        · rw [hi0, hj0]; ring
        · exact absurd hpeq (by simp)
        · exact absurd hpeq (by simp)
        · have hrat := Option.some.inj hpeq
          field_simp [hi0, hj0] at hrat
          linear_combination -hrat
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hdet_ne i j' hlt hdet0
      · apply hdet_ne j' i hgt
        rw [det3_eq] at hdet0 ⊢; linear_combination -hdet0
    have hcard := Fintype.card_le_of_injective proj hproj_inj
    simpa [Fintype.card_fin, Fintype.card_option] using hcard
  refine ⟨𝒩, G, hC_lines, hlb, ?_⟩
  -- Hence m - 1 ≤ qMinNet 𝒩!
  have hne_set : {q : ℕ | IsSolvableOverFieldSize 𝒩 q}.Nonempty := by
    have h3a := (theorem3_lines_bound (by omega) 𝒩 G 1 hC_lines).2 (le_refl 1)
    set M0 := max (2 * (100 * (1 + 1) ^ 3))
      (8 * 1 * (100 * (1 + 1) ^ 3) ^ ((1 - 1).choose 2) * (1 + 1 * (3 + 2 * 1)) * (1 + Nat.sqrt (18 * N + 8 * 1 + 12)))
    obtain ⟨p, hp_prime, hp_gt, _⟩ := Nat.exists_prime_lt_and_le_two_mul M0 (by omega)
    have : Fact p.Prime := ⟨hp_prime⟩
    exact ⟨p, ZMod p, inferInstance, inferInstance, ZMod.card p, h3a.1 p (by omega)⟩
  unfold qMinNet
  refine le_csInf hne_set ?_
  rintro q ⟨F, _, _, hcard, hsol⟩
  have := hlb F hsol
  omega

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
