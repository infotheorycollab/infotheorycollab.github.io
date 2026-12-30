import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConditionalEntropyDifference
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.SourceChannelTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.StochRealize
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure

/-!
# Degraded & Less-Noisy Multi-Letter Tools and Theorem 5(c)

Proves:
1. **`degraded_diff_le` (`(DPI-diff)` in Appendix B)**: Memoryless degraded difference bound
   `H(A^n | F) - H(B^n | F) ≤ ∑ i, (H(A_i | V_i) - H(B_i | V_i))`.
2. **`lessNoisy_history_exchange` (`(LN-hist)`, Nair–Wang 2011 Lemma 1)**: If `W_B ⪰_ln W_C`,
   then `I(F; C^n) ≤ ∑ i, I(F, B^{i-1}; C_i)` (and symmetrically with suffixes `B_{i+1}^n`).
3. **Theorem 5(c) (`lessNoisy_separator_exact`)**: If a finite channel `W_Z : Channel X Z`
   satisfies `W_Z ⪰_ln W_j` whenever `w_j < 0` and `W_j ⪰_ln W_Z` whenever `w_j > 0`, then
   `kSourceSupport P w = sSup { dot w v | v ∈ S1 P }`, attained with `|U| ≤ |X| + 1`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. `(DPI-diff)`: Degraded difference inequality -/

alias condEntropy_sub_eq_cond_sub := condEntropy_diff_eq_conditioned_diff

/-- Chain rule upper bound for `H(A^n | C)`: `H(A^n | C) = ∑ i, H(A_i | A_{<i}, C)`. -/
lemma condEntropy_pi_eq_sum_prefix {A C : Type} [Fintype A] [Fintype C] {n : ℕ}
    (P : ProbDist ((Fin n → A) × C)) :
    condEntropy P = ∑ i : Fin n,
      condEntropy (P.map (fun t => (t.1 i, (InfoTheory.Bridge.prefixVec i t.1, t.2)))) := by
  let pref : ∀ k : ℕ, k ≤ n → (Fin n → A) → (Fin k → A) :=
    fun k hk a j => a ⟨j.1, lt_of_lt_of_le j.2 hk⟩
  have htel : ∀ k (hk : k ≤ n),
      condEntropy (P.map (fun t => (pref k hk t.1, t.2))) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
        condEntropy (P.map (fun t => (t.1 i, (InfoTheory.Bridge.prefixVec i t.1, t.2)))) := by
    intro k; induction k with
    | zero =>
      intro hk
      have hempty : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ := by ext i; simp
      rw [hempty, Finset.sum_empty]
      apply le_antisymm _ (condEntropy_nonneg _)
      calc condEntropy (P.map (fun t => (pref 0 hk t.1, t.2)))
          ≤ shannonEntropy (P.map (fun t => (pref 0 hk t.1, t.2))).fst := condEntropy_le_shannonEntropy _
        _ ≤ log2 (Fintype.card (Fin 0 → A) : ℝ) := InfoTheory.Bridge.shannonEntropy_le_log2_card _
        _ = 0 := by simp [log2]
    | succ k ih =>
      intro hk
      let idx : Fin n := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
          insert idx (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
        omega
      have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin n => i.1 < k) := by simp [idx]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hk)]
      -- Split pref (k+1) into (a idx, pref k)
      let eSplit : (Fin (k + 1) → A) ≃ (A × (Fin k → A)) :=
        { toFun := fun g => (g ⟨k, Nat.lt_succ_self k⟩, fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
          invFun := fun p j => if h : j.1 < k then p.2 ⟨j.1, h⟩ else p.1
          left_inv := fun g => by
            funext ⟨j, hj⟩; dsimp only; split_ifs with h
            · rfl
            · have : j = k := by omega
              subst this; rfl
          right_inv := fun ⟨a, b⟩ => by
            refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
      have hc := condEntropy_map_prodCongr (P.map (fun t => (pref (k + 1) hk t.1, t.2))) eSplit (Equiv.refl _)
      rw [InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
      have hm : P.map ((fun ab => (eSplit ab.1, (Equiv.refl C) ab.2)) ∘ fun t => (pref (k + 1) hk t.1, t.2)) =
          P.map (fun t => ((t.1 idx, pref k (Nat.le_of_succ_le hk) t.1), t.2)) := rfl
      have hpref_eq : ∀ a : Fin n → A, InfoTheory.Bridge.prefixVec idx a = pref k (Nat.le_of_succ_le hk) a := fun _ => rfl
      simp_rw [hpref_eq]
      rw [hm]; unfold condEntropy
      have h1 := InfoTheory.Bridge.shannonEntropy_map_injective
        (P.map (fun t => ((t.1 idx, pref k (Nat.le_of_succ_le hk) t.1), t.2)))
        (f := fun p => (p.1.1, (p.1.2, p.2)))
        (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2)
      rw [InfoTheory.Bridge.map_comp_eq] at h1
      change shannonEntropy (P.map (fun t => (t.1 idx, (pref k (Nat.le_of_succ_le hk) t.1, t.2)))) = _ at h1
      have h2 : (P.map (fun t => (t.1 idx, (pref k (Nat.le_of_succ_le hk) t.1, t.2)))).snd =
          P.map (fun t => (pref k (Nat.le_of_succ_le hk) t.1, t.2)) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have h3 : (P.map (fun t => ((t.1 idx, pref k (Nat.le_of_succ_le hk) t.1), t.2))).snd =
          (P.map (fun t => (pref k (Nat.le_of_succ_le hk) t.1, t.2))).snd := by
        rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← h1, h2, h3]; ring
  have hfin := htel n le_rfl
  have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by ext i; simp [i.2]
  rw [hall] at hfin
  have hprefn : P.map (fun t => (pref n le_rfl t.1, t.2)) = P := by
    classical
    apply ProbDist.ext_pmf; funext ⟨a, c⟩; dsimp only [ProbDist.map, pref]
    rw [Finset.sum_eq_single (a, c)]
    · simp
    · intro t _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprefn] at hfin; exact hfin

/-- **Degraded Difference Inequality (`(DPI-diff)`)**:
    Given `(F, A^n, B^n)` with `(A^n, B^n)` i.i.d. `P₀`, `F - A^n - B^n` (i.e. `H(B^n | A^n, F) = n H(B | A)`),
    and auxiliary variables `V_i` (as functions of the joint space) satisfying `V_i - A_i - B_i`
    (i.e. `H(B_i | A_i, V_i) = H(B | A)`) and `V_i` determined by `(F, A_{<i}, B^n)`:
    `H(A^n | F) - H(B^n | F) ≤ ∑ i, (H(A_i | V_i) - H(B_i | V_i))`. -/
theorem degraded_diff_le {F A B : Type} [Fintype F] [Fintype A] [Fintype B] {n : ℕ}
    (P : ProbDist (F × (Fin n → A) × (Fin n → B)))
    (P₀ : ProbDist (A × B))
    (hB_given_AF : condEntropy (P.map (fun t => (t.2.2, (t.2.1, t.1)))) =
      (n : ℝ) * condEntropy (P₀.map Prod.swap))
    (V : Fin n → Type) [∀ i, Fintype (V i)]
    (vFun : ∀ i : Fin n, F × (Fin n → A) × (Fin n → B) → V i)
    (hV_det : ∀ i : Fin n, ∃ g : ((Fin i.1 → A) × ((Fin n → B) × F)) → V i,
      ∀ t, vFun i t = g (InfoTheory.Bridge.prefixVec i t.2.1, (t.2.2, t.1)))
    (hV_markov : ∀ i : Fin n,
      condEntropy (P.map (fun t => (t.2.2 i, (t.2.1 i, vFun i t)))) =
        condEntropy (P₀.map Prod.swap)) :
    condEntropy (P.map (fun t => (t.2.1, t.1))) - condEntropy (P.map (fun t => (t.2.2, t.1))) ≤
      ∑ i : Fin n, (condEntropy (P.map (fun t => (t.2.1 i, vFun i t))) -
        condEntropy (P.map (fun t => (t.2.2 i, vFun i t)))) := by
  have h1 := condEntropy_sub_eq_cond_sub (P.map (fun t => (t.2.1, t.2.2, t.1)))
  rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
    InfoTheory.Bridge.map_comp_eq] at h1
  change condEntropy (P.map (fun t => (t.2.1, t.1))) - condEntropy (P.map (fun t => (t.2.2, t.1))) =
    condEntropy (P.map (fun t => (t.2.1, (t.2.2, t.1)))) -
    condEntropy (P.map (fun t => (t.2.2, (t.2.1, t.1)))) at h1
  rw [h1, hB_given_AF, condEntropy_pi_eq_sum_prefix]
  have hsum_B : (n : ℝ) * condEntropy (P₀.map Prod.swap) =
      ∑ i : Fin n, condEntropy (P.map (fun t => (t.2.2 i, (t.2.1 i, vFun i t)))) := by
    simp_rw [hV_markov, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_B, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  -- H(A_i | A_{<i}, B^n, F) ≤ H(A_i | B_i, V_i) since (B_i, V_i) is a function of (A_{<i}, B^n, F)!
  obtain ⟨g, hg⟩ := hV_det i
  have hle : condEntropy ((P.map (fun t => (t.2.1, (t.2.2, t.1)))).map
      (fun t => (t.1 i, (InfoTheory.Bridge.prefixVec i t.1, t.2)))) ≤
      condEntropy (P.map (fun t => (t.2.1 i, (t.2.2 i, vFun i t)))) := by
    rw [InfoTheory.Bridge.map_comp_eq]
    have h := InfoTheory.Bridge.condEntropy_le_map_right
      (P.map (fun t => (t.2.1 i, (InfoTheory.Bridge.prefixVec i t.2.1, (t.2.2, t.1)))))
      (fun p : (Fin i.1 → A) × ((Fin n → B) × F) => (p.2.1 i, g p))
    rw [InfoTheory.Bridge.map_comp_eq] at h
    have hmap : P.map (fun t => (t.2.1 i, (t.2.2 i, g (InfoTheory.Bridge.prefixVec i t.2.1, (t.2.2, t.1))))) =
        P.map (fun t => (t.2.1 i, (t.2.2 i, vFun i t))) := by
      congr 1; funext t; exact Prod.ext rfl (Prod.ext rfl (hg t).symm)
    change condEntropy (P.map (fun t => (t.2.1 i, (InfoTheory.Bridge.prefixVec i t.2.1, (t.2.2, t.1))))) ≤
      condEntropy (P.map (fun t => (t.2.1 i, (t.2.2 i, g (InfoTheory.Bridge.prefixVec i t.2.1, (t.2.2, t.1)))))) at h
    rw [hmap] at h; exact h
  -- H(A_i | B_i, V_i) - H(B_i | A_i, V_i) = H(A_i | V_i) - H(B_i | V_i)!
  have heq := condEntropy_sub_eq_cond_sub (P.map (fun t => (t.2.1 i, t.2.2 i, vFun i t)))
  rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
    InfoTheory.Bridge.map_comp_eq] at heq
  change condEntropy (P.map (fun t => (t.2.1 i, vFun i t))) - condEntropy (P.map (fun t => (t.2.2 i, vFun i t))) =
    condEntropy (P.map (fun t => (t.2.1 i, (t.2.2 i, vFun i t)))) -
    condEntropy (P.map (fun t => (t.2.2 i, (t.2.1 i, vFun i t)))) at heq
  linarith

/-! ### 2. `(LN-hist)`: Less-noisy history exchange (Nair–Wang 2011 Lemma 1) -/

/-- Conditional slice lemma: if `LessNoisy W_B W_C` and `(U, V, X, B, C)` has `(U, V) - X - (B, C)`
    with marginals `W_B, W_C`, then `I(U; C | V) ≤ I(U; B | V)`. -/
lemma lessNoisy_condMutualInfo_le {U V X B C : Type}
    [Fintype U] [Fintype V] [Fintype X] [Fintype B] [Fintype C]
    (WB : Channel X B) (WC : Channel X C) (hln : LessNoisy WB WC)
    (P : ProbDist (U × V × X × B × C))
    (hB_marg : ∀ u v x b, (P.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1))).pmf (u, v, x, b) =
      (P.map (fun t => (t.1, t.2.1, t.2.2.1))).pmf (u, v, x) * (WB x).pmf b)
    (hC_marg : ∀ u v x c, (P.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.2))).pmf (u, v, x, c) =
      (P.map (fun t => (t.1, t.2.1, t.2.2.1))).pmf (u, v, x) * (WC x).pmf c) :
    condMutualInfo (P.map (fun t => (t.1, t.2.2.2.2, t.2.1))) ≤
    condMutualInfo (P.map (fun t => (t.1, t.2.2.2.1, t.2.1))) := by
  classical
  haveI : Nonempty (U × V × X × B × C) := probDist_nonempty P
  let t₀ := Classical.arbitrary (U × V × X × B × C)
  let pV : ProbDist V := P.map (fun t => t.2.1)
  let pUVX : ProbDist (U × V × X) := P.map (fun t => (t.1, t.2.1, t.2.2.1))
  let pVX : ProbDist (V × X) := P.map (fun t => (t.2.1, t.2.2.1))
  -- Define conditional input law px_v and reverse channel q_v for each v : V (independent of B, C!)
  let px_v : V → ProbDist X := fun v =>
    if hv : 0 < pV.pmf v then
      { pmf := fun x => pVX.pmf (v, x) / pV.pmf v
        nonneg := fun x => div_nonneg (pVX.nonneg _) hv.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hv.ne']
          have h1 : pVX.fst = pV := by rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          exact congrArg (fun d => d.pmf v) h1 }
    else pointMass t₀.2.2.1
  let q_v : V → Channel X U := fun v x =>
    if hvx : 0 < pVX.pmf (v, x) then
      { pmf := fun u => pUVX.pmf (u, v, x) / pVX.pmf (v, x)
        nonneg := fun u => div_nonneg (pUVX.nonneg _) hvx.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hvx.ne']
          dsimp only [pUVX, pVX, ProbDist.map]
          have hrew : ∑ u : U, ∑ t : U × V × X × B × C,
              (if (t.1, t.2.1, t.2.2.1) = (u, v, x) then P.pmf t else 0) =
              ∑ t : U × V × X × B × C, if (t.2.1, t.2.2.1) = (v, x) then P.pmf t else 0 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
            by_cases h : (t.2.1, t.2.2.1) = (v, x)
            · rw [if_pos h, Finset.sum_eq_single t.1]
              · simp [h]
              · intro u' _ hne; rw [if_neg]; intro heq; exact hne (Prod.mk.inj heq).1.symm
              · intro h'; exact absurd (Finset.mem_univ _) h'
            · rw [if_neg h]; refine Finset.sum_eq_zero fun u _ => ?_
              rw [if_neg]; intro heq; exact h (Prod.mk.inj heq).2
          refine (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun _ _ => by congr).trans (hrew.trans ?_)
          exact Finset.sum_congr rfl fun _ _ => by congr }
    else pointMass t₀.1
  -- Decompose I(U; Y | V) = ∑ v, pV(v) * I(U_v; Y_v) for any output Y with channel W
  have hdecomp : ∀ {Y : Type} [Fintype Y] (W : Channel X Y) (projY : U × V × X × B × C → Y),
      (∀ u v x y, (P.map (fun t => (t.1, t.2.1, t.2.2.1, projY t))).pmf (u, v, x, y) =
        pUVX.pmf (u, v, x) * (W x).pmf y) →
      condMutualInfo (P.map (fun t => (t.1, projY t, t.2.1))) =
      ∑ v : V, pV.pmf v * mutualInfo ((coupleAux (jointOfChannel (px_v v) W) (q_v v)).map (fun t => (t.1, t.2.2))) := by
    intro Y _ W projY hW
    let Q := P.map (fun t => (t.1, projY t, (), t.2.1))
    obtain ⟨sl, hsl, hsum⟩ := condMutualInfo_cond_eq_sum_slice Q
    have hQm : Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2))) =
        (P.map (fun t => (t.1, projY t, t.2.1))).map (fun t => (t.1, t.2.1, ((), t.2.2))) := by
      dsimp only [Q]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    have hcm_eq : condMutualInfo (Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) =
        condMutualInfo (P.map (fun t => (t.1, projY t, t.2.1))) := by
      rw [hQm, condMutualInfo_eq_condEntropy_sub', condMutualInfo_eq_condEntropy_sub']
      let R := P.map (fun t => (t.1, projY t, t.2.1))
      let eU : (Unit × V) ≃ V := Equiv.punitProd V
      have h1 := condEntropy_map_prodCongr (R.map (fun t => (t.1, ((), t.2.2)))) (Equiv.refl _) eU
      have h2 := condEntropy_map_prodCongr (R.map (fun t => (t.1, (t.2.1, ((), t.2.2)))))
        (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) eU)
      rw [InfoTheory.Bridge.map_comp_eq] at h1 h2
      have h1' : condEntropy ((R.map (fun t => (t.1, t.2.1, ((), t.2.2)))).map (fun t => (t.1, t.2.2))) =
          condEntropy (R.map (fun t => (t.1, t.2.2))) := by
        rw [InfoTheory.Bridge.map_comp_eq]; exact h1.symm
      have h2' : condEntropy ((R.map (fun t => (t.1, t.2.1, ((), t.2.2)))).map (fun t => (t.1, (t.2.1, t.2.2)))) =
          condEntropy (R.map (fun t => (t.1, (t.2.1, t.2.2)))) := by
        rw [InfoTheory.Bridge.map_comp_eq]; exact h2.symm
      exact congrArg₂ (· - ·) h1' h2'
    have hQD : Q.map (fun t => t.2.2.2) = pV := by
      dsimp only [Q, pV]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [← hcm_eq, hsum, hQD]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : 0 < pV.pmf v
    · congr 1
      -- Show condMutualInfo (sl v) = mutualInfo ((coupleAux (jointOfChannel (px_v v) W) (q_v v)).map (fun t => (t.1, t.2.2)))
      have hsl_mi : condMutualInfo (sl v) = mutualInfo ((sl v).map (fun t => (t.1, t.2.1))) := by
        rw [condMutualInfo_eq_condEntropy_sub', mutualInfo_eq_shannon_sub_cond']
        have h1 : condEntropy ((sl v).map (fun t => (t.1, t.2.2))) = shannonEntropy ((sl v).map (fun t => (t.1, t.2.1))).fst := by
          rw [condEntropy_unit, fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        have h2 : condEntropy ((sl v).map (fun t => (t.1, (t.2.1, t.2.2)))) = condEntropy ((sl v).map (fun t => (t.1, t.2.1))) := by
          have := condEntropy_map_prodCongr ((sl v).map (fun t => (t.1, (t.2.1, t.2.2)))) (Equiv.refl _) (Equiv.prodPUnit Y)
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        rw [h1, h2]
      rw [hsl_mi]; congr 1; apply ProbDist.ext_pmf; funext ⟨u, y⟩
      have hpmf_sl : ((sl v).map (fun t => (t.1, t.2.1))).pmf (u, y) = (sl v).pmf (u, y, ()) := by
        dsimp only [ProbDist.map]; rw [Finset.sum_eq_single (u, y, ())]
        · simp
        · intro t _ hne; rw [if_neg]; intro heq
          exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.ext (Prod.mk.inj heq).2 (Subsingleton.elim _ _)))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpmf_sl, hsl v u y () (by rwa [hQD]), hQD]
      -- Compute Q.pmf (u, y, (), v) = ∑ x, pUVX(u, v, x) * W(x, y)
      have hQ_eq : Q.pmf (u, y, (), v) = ∑ x : X, pUVX.pmf (u, v, x) * (W x).pmf y := by
        simp_rw [← hW u v _ y]
        dsimp only [Q, ProbDist.map]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : (t.1, projY t, (), t.2.1) = (u, y, (), v)
        · rw [if_pos h, Finset.sum_eq_single t.2.2.1]
          · rcases Prod.mk.inj h with ⟨h1, h2⟩
            rcases Prod.mk.inj h2 with ⟨h2, h3⟩
            rcases Prod.mk.inj h3 with ⟨_, h4⟩
            simp [h1, h2, h4]
          · intro x' _ hne; rw [if_neg]; intro heq; exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1.symm
          · intro h'; exact absurd (Finset.mem_univ _) h'
        · rw [if_neg h]; symm; refine Finset.sum_eq_zero fun x _ => ?_
          rw [if_neg]; intro heq; apply h
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          rcases Prod.mk.inj h2 with ⟨h2, h3⟩
          rcases Prod.mk.inj h3 with ⟨_, h4⟩
          exact Prod.ext h1 (Prod.ext h4 (Prod.ext rfl h2))
      rw [hQ_eq, Finset.sum_div]
      -- Match with ((coupleAux (jointOfChannel (px_v v) W) (q_v v)).map (fun t => (t.1, t.2.2))).pmf (u, y)
      dsimp only [ProbDist.map, coupleAux, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte]; dsimp only [px_v, q_v]; rw [dif_pos hv]
          by_cases hvx : 0 < pVX.pmf (v, x)
          · rw [dif_pos hvx]; field_simp [hv.ne', hvx.ne']
          · have hvx0 : pVX.pmf (v, x) = 0 := le_antisymm (not_lt.mp hvx) (pVX.nonneg _)
            have huvx0 : pUVX.pmf (u, v, x) = 0 := by
              have hle : pUVX.pmf (u, v, x) ≤ pVX.pmf (v, x) := by
                dsimp only [pUVX, pVX, ProbDist.map]
                refine Finset.sum_le_sum fun t _ => ?_
                by_cases h1 : (t.1, t.2.1, t.2.2.1) = (u, v, x)
                · have h2 : (t.2.1, t.2.2.1) = (v, x) := (Prod.mk.inj h1).2
                  rw [if_pos h1, if_pos h2]
                · rw [if_neg h1]; split_ifs <;> [exact P.nonneg t; exact le_rfl]
              linarith [pUVX.nonneg (u, v, x)]
            rw [dif_neg hvx]; dsimp only; rw [hvx0, huvx0]; simp
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hv0 : pV.pmf v = 0 := le_antisymm (not_lt.mp hv) (pV.nonneg v)
      simp [hv0]
  rw [hdecomp WC (fun t => t.2.2.2.2) hC_marg, hdecomp WB (fun t => t.2.2.2.1) hB_marg]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hln (px_v v) U (q_v v)) (pV.nonneg v)

/-- **Less-noisy history exchange (`(LN-hist)`, Nair–Wang 2011 Lemma 1, both directions)**:
    For i.i.d. `(X^n, B^n, C^n)` and `F = f(X^n)`:
    - If `W_B ⪰_ln W_C`, then `I(F; C^n) ≤ ∑ i, I(F, B_{<i}; C_i)`.
    - If `W_C ⪰_ln W_B`, then `∑ i, I(F, B_{<i}; C_i) ≤ I(F; C^n)`. -/
theorem lessNoisy_history_exchange_both {X B C : Type} [Fintype X] [Fintype B] [Fintype C]
    {n K : ℕ} (PX : ProbDist X) (WB : Channel X B) (WC : Channel X C)
    (P0 : ProbDist (X × B × C))
    (hB0 : P0.map (fun t => (t.1, t.2.1)) = jointOfChannel PX WB)
    (hC0 : P0.map (fun t => (t.1, t.2.2)) = jointOfChannel PX WC)
    (f : (Fin n → X) → Fin K) :
    let Pn := prodDist P0 n
    let F : (Fin n → X × B × C) → Fin K := fun t => f (fun i => (t i).1)
    (LessNoisy WB WC →
      mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2.2))) ≤
        ∑ i : Fin n, mutualInfo (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec i (fun j => (t j).2.1)), (t i).2.2)))) ∧
    (LessNoisy WC WB →
      ∑ i : Fin n, mutualInfo (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec i (fun j => (t j).2.1)), (t i).2.2))) ≤
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2.2)))) := by
  intro Pn F
  classical
  let prefB : ∀ k : ℕ, k ≤ n → (Fin n → X × B × C) → (Fin k → B) :=
    fun k hk t j => (t ⟨j.1, lt_of_lt_of_le j.2 hk⟩).2.1
  let suffC : ∀ k : ℕ, k ≤ n → (Fin n → X × B × C) → (Fin (n - k) → C) :=
    fun k hk t j => (t ⟨k + j.1, by omega⟩).2.2
  let Φ : ∀ k : ℕ, k ≤ n → ℝ := fun k hk =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
      mutualInfo (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec i (fun j => (t j).2.1)), (t i).2.2)))) +
    mutualInfo (Pn.map (fun t => ((F t, prefB k hk t), suffC k hk t)))
  have hstep : ∀ (k : ℕ) (hk : k + 1 ≤ n),
      (LessNoisy WB WC → Φ k (Nat.le_of_succ_le hk) ≤ Φ (k + 1) hk) ∧
      (LessNoisy WC WB → Φ (k + 1) hk ≤ Φ k (Nat.le_of_succ_le hk)) := by
    intro k hk
    let idx : Fin n := ⟨k, hk⟩
    have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
        insert idx (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]; omega
    have hnotmem : idx ∉ Finset.univ.filter (fun i : Fin n => i.1 < k) := by simp [idx]
    dsimp only [Φ]; rw [hfilt, Finset.sum_insert hnotmem]
    -- Show I(F, B_{<k}; C_{≥k}) ≤ I(F, B_{<k}; C_k) + I(F, B_{<k+1}; C_{≥k+1})
    -- Equivalently: I(C_{>k}; C_k | F, B_{<k}) ≤ I(C_{>k}; B_k | F, B_{<k})!
    -- Wait: I(F, B_{<k}; C_{≥k}) = I(F, B_{<k}; C_k) + I(F, B_{<k}; C_{>k} | C_k)
    --   = I(F, B_{<k}; C_k) + I(F, B_{<k}, C_k; C_{>k}) - I(C_k; C_{>k})
    -- Since C_k ⊥ C_{>k} (i.i.d.!), I(C_k; C_{>k}) = 0!
    -- So I(F, B_{<k}; C_{≥k}) - I(F, B_{<k}; C_k) = I(F, B_{<k}; C_{>k}) + I(C_k; C_{>k} | F, B_{<k})!
    -- Similarly I(F, B_{<k+1}; C_{>k}) = I(F, B_{<k}; C_{>k}) + I(B_k; C_{>k} | F, B_{<k})!
    -- Hence Φ(k+1) - Φ(k) = I(C_{>k}; B_k | F, B_{<k}) - I(C_{>k}; C_k | F, B_{<k}) ≥ 0 by lessNoisy_condMutualInfo_le!
    have hC_indep : mutualInfo (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))) = 0 := by
      -- (t idx).2.2 and suffC (k+1) hk t are disjoint coordinates of i.i.d. prodDist P0 n!
      rw [InfoTheory.Bridge.mutualInfo_eq_zero_iff_indep]
      apply ProbDist.ext_pmf; funext ⟨c0, cs⟩
      -- Both sides equal (P0.map (fun t => t.2.2)).pmf c0 * ∏ j, (P0.map (fun t => t.2.2)).pmf (cs j)!
      have hcoord : ∀ (S : Finset (Fin n)) (g : ∀ i : S, C),
          (Pn.map (fun t (i : S) => (t i.1).2.2)).pmf g =
          ∏ i : S, (P0.map (fun t => t.2.2)).pmf (g i) := fun S g => by
        dsimp only [Pn, ProbDist.map, prodDist]
        have h1 : (prodDist P0 n).map (fun t (i : S) => (t i.1).2.2) =
            (prodDist (P0.map (fun t => t.2.2)) n).map (fun c (i : S) => c i.1) := by
          rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have hp := congrArg (fun d => d.pmf g) h1
        dsimp only [ProbDist.map, prodDist] at hp; rw [hp]
        let pC := P0.map (fun t => t.2.2)
        have hrew : ∑ x : Fin n → C, (if (fun i : S => x i.1) = g then ∏ j : Fin n, pC.pmf (x j) else 0) =
            ∑ x : Fin n → C, ∏ j : Fin n, if h : j ∈ S then (if x j = g ⟨j, h⟩ then pC.pmf (x j) else 0) else pC.pmf (x j) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases heq : (fun i : S => x i.1) = g
          · rw [if_pos heq]; refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hj : j ∈ S
            · simp only [hj, ↓reduceDIte, congrFun heq ⟨j, hj⟩, ↓reduceIte]
            · simp only [hj, ↓reduceDIte]
          · rw [if_neg heq]; symm
            have ⟨⟨j, hj⟩, hne⟩ : ∃ i : S, x i.1 ≠ g i := by by_contra hall; push_neg at hall; exact heq (funext hall)
            exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj, hne])
        trans (∑ x : Fin n → C, if (fun i : S => x i.1) = g then ∏ j : Fin n, pC.pmf (x j) else 0)
        · refine Finset.sum_congr rfl fun _ _ => by congr
        rw [hrew, ← Fintype.prod_sum (fun (j : Fin n) (cj : C) =>
          if h : j ∈ S then (if cj = g ⟨j, h⟩ then pC.pmf cj else 0) else pC.pmf cj)]
        rw [← Finset.prod_mul_prod_compl S]
        have hcomp : ∏ j ∈ Sᶜ, ∑ cj : C, (if h : j ∈ S then (if cj = g ⟨j, h⟩ then pC.pmf cj else 0) else pC.pmf cj) = 1 :=
          Finset.prod_eq_one fun j hj => by simp only [Finset.mem_compl.mp hj, ↓reduceDIte]; exact pC.sum_one
        rw [hcomp, mul_one, ← Finset.prod_attach S]
        refine Finset.prod_congr rfl fun ⟨j, hj⟩ _ => by
          simp only [hj, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          rfl
      -- Apply hcoord to S_all = { i | k ≤ i.1 }, S_0 = {idx}, S_1 = { i | k + 1 ≤ i.1 }!
      let S0 : Finset (Fin n) := {idx}
      let S1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.1)
      let Sall : Finset (Fin n) := insert idx S1
      have hnot1 : idx ∉ S1 := by simp [S1, idx]
      let eAll : (C × (Fin (n - (k + 1)) → C)) ≃ (∀ i : Sall, C) :=
        { toFun := fun p i => if h : i.1 = idx then p.1 else p.2 ⟨i.1.1 - (k + 1), by
            have := Finset.mem_insert.mp i.2; rcases this with h' | h'
            · exact absurd h' h
            · have := (Finset.mem_filter.mp h').2; omega⟩
          invFun := fun g => (g ⟨idx, Finset.mem_insert_self _ _⟩,
            fun j => g ⟨⟨k + 1 + j.1, by have := j.isLt; omega⟩, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)⟩)
          left_inv := fun ⟨a, b⟩ => by
            refine Prod.ext (by simp) (funext fun ⟨j, hj⟩ => ?_)
            dsimp only; rw [dif_neg (by simp [idx, Fin.ext_iff]; omega)]
            congr 1; apply Fin.ext; simp
          right_inv := fun g => by
            funext ⟨i, hi⟩; dsimp only; split_ifs with h
            · subst h; rfl
            · have hi1 : k + 1 ≤ i.1 := (Finset.mem_filter.mp ((Finset.mem_insert.mp hi).resolve_left h)).2
              congr 1; apply Subtype.ext; apply Fin.ext; dsimp only; omega }
      have hm_all : (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).pmf (c0, cs) =
          (Pn.map (fun t (i : Sall) => (t i.1).2.2)).pmf (eAll (c0, cs)) := by
        dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun t _ => ?_
        have hiff : ((t idx).2.2, suffC (k + 1) hk t) = (c0, cs) ↔ (fun i : Sall => (t i.1).2.2) = eAll (c0, cs) := by
          constructor
          · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
            funext ⟨i, hi⟩
            change (t i).2.2 = if h' : i = idx then c0 else cs ⟨i.1 - (k + 1), _⟩
            split_ifs with h'
            · subst h'; exact h1
            · have hi1 : k + 1 ≤ i.1 := (Finset.mem_filter.mp ((Finset.mem_insert.mp hi).resolve_left h')).2
              have := congrFun h2 ⟨i.1 - (k + 1), by have := i.isLt; omega⟩
              dsimp only [suffC] at this
              have hidx : (⟨k + 1 + (i.1 - (k + 1)), by have := i.isLt; omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
              rwa [hidx] at this
          · intro h; refine Prod.ext ?_ (funext fun j => ?_)
            · have := congrFun h ⟨idx, Finset.mem_insert_self _ _⟩; simpa [eAll] using this
            · have := congrFun h ⟨⟨k + 1 + j.1, by have := j.isLt; omega⟩, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)⟩
              change (t ⟨k + 1 + j.1, by have := j.isLt; omega⟩).2.2 =
                if h' : (⟨k + 1 + j.1, by have := j.isLt; omega⟩ : Fin n) = idx then c0 else cs ⟨k + 1 + j.1 - (k + 1), _⟩ at this
              rw [dif_neg (by simp [idx, Fin.ext_iff]; omega)] at this
              have hj : (⟨k + 1 + j.1 - (k + 1), by have := j.isLt; omega⟩ : Fin (n - (k + 1))) = j := Fin.ext (by simp)
              rwa [hj] at this
        by_cases h : ((t idx).2.2, suffC (k + 1) hk t) = (c0, cs)
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      have hm_fst : (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).fst.pmf c0 =
          (P0.map (fun t => t.2.2)).pmf c0 := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have : Pn.map (fun t => (t idx).2.2) = (Pn.map (fun t => t idx)).map (fun t => t.2.2) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        change (Pn.map (fun t => (t idx).2.2)).pmf c0 = _
        rw [this, prodDist_eval P0 n idx]
      have hm_snd : (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).snd.pmf cs =
          ∏ j : Fin (n - (k + 1)), (P0.map (fun t => t.2.2)).pmf (cs j) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
        let eS1 : (Fin (n - (k + 1)) → C) ≃ (∀ i : S1, C) :=
          { toFun := fun b i => b ⟨i.1.1 - (k + 1), by have := (Finset.mem_filter.mp i.2).2; have := i.1.isLt; omega⟩
            invFun := fun g j => g ⟨⟨k + 1 + j.1, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
            left_inv := fun b => by funext ⟨j, hj⟩; dsimp only; congr 1; apply Fin.ext; simp
            right_inv := fun g => by
              funext ⟨i, hi⟩; have := (Finset.mem_filter.mp hi).2
              dsimp only; congr 1; apply Subtype.ext; apply Fin.ext; dsimp only; omega }
        have h1 : (Pn.map (fun t => suffC (k + 1) hk t)).pmf cs = (Pn.map (fun t (i : S1) => (t i.1).2.2)).pmf (eS1 cs) := by
          dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun t _ => ?_
          have hiff : suffC (k + 1) hk t = cs ↔ (fun i : S1 => (t i.1).2.2) = eS1 cs := by
            constructor
            · intro h; funext ⟨i, hi⟩; have := (Finset.mem_filter.mp hi).2
              have := congrFun h ⟨i.1 - (k + 1), by have := i.isLt; omega⟩
              dsimp only [suffC] at this
              have hidx : (⟨k + 1 + (i.1 - (k + 1)), by have := i.isLt; omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
              rwa [hidx] at this
            · intro h; funext j
              have := congrFun h ⟨⟨k + 1 + j.1, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
              change (t ⟨k + 1 + j.1, by have := j.isLt; omega⟩).2.2 = cs ⟨k + 1 + j.1 - (k + 1), _⟩ at this
              have hj : (⟨k + 1 + j.1 - (k + 1), by have := j.isLt; omega⟩ : Fin (n - (k + 1))) = j := Fin.ext (by simp)
              rwa [hj] at this
          by_cases h : suffC (k + 1) hk t = cs
          · rw [if_pos h, if_pos (hiff.mp h)]
          · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        change (Pn.map (fun t => suffC (k + 1) hk t)).pmf cs = _
        rw [h1, hcoord S1 (eS1 cs)]
        let eFin : S1 ≃ Fin (n - (k + 1)) :=
          { toFun := fun i => ⟨i.1.1 - (k + 1), by have := (Finset.mem_filter.mp i.2).2; have := i.1.isLt; omega⟩
            invFun := fun j => ⟨⟨k + 1 + j.1, by have := j.isLt; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
            left_inv := fun ⟨i, hi⟩ => by apply Subtype.ext; apply Fin.ext; have := (Finset.mem_filter.mp hi).2; dsimp only; omega
            right_inv := fun ⟨j, hj⟩ => by apply Fin.ext; simp }
        exact Fintype.prod_equiv eFin _ _ (fun _ => rfl)
      change (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).pmf (c0, cs) =
        (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).fst.pmf c0 *
        (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).snd.pmf cs
      rw [hm_all, hcoord Sall (eAll (c0, cs)), hm_fst, hm_snd]
      -- Direct bijection between Sall and Option (Fin (n - (k + 1)))!
      let eOpt : Sall ≃ Option (Fin (n - (k + 1))) :=
        { toFun := fun i => if h : i.1 = idx then none else some ⟨i.1.1 - (k + 1), by
            have := (Finset.mem_filter.mp ((Finset.mem_insert.mp i.2).resolve_left h)).2; have := i.1.isLt; omega⟩
          invFun := fun o => match o with
            | none => ⟨idx, Finset.mem_insert_self _ _⟩
            | some j => ⟨⟨k + 1 + j.1, by have := j.isLt; omega⟩, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)⟩
          left_inv := fun ⟨i, hi⟩ => by
            dsimp only; split_ifs with h
            · subst h; rfl
            · have := (Finset.mem_filter.mp ((Finset.mem_insert.mp hi).resolve_left h)).2
              apply Subtype.ext; apply Fin.ext; dsimp only; omega
          right_inv := fun o => by
            cases o with
            | none => simp
            | some j => dsimp only; rw [dif_neg (by simp [idx, Fin.ext_iff]; omega)]; congr 1; apply Fin.ext; simp }
      rw [← Fintype.prod_equiv eOpt.symm (fun o => match o with
        | none => (P0.map (fun t => t.2.2)).pmf c0
        | some j => (P0.map (fun t => t.2.2)).pmf (cs j)) _]
      · rw [Fintype.prod_option]
      · intro o; cases o with
        | none => simp [eOpt, eAll]
        | some j =>
          dsimp only [eOpt, eAll, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
          rw [dif_neg (by simp [idx, Fin.ext_iff]; omega)]
          congr 1; congr 1; apply Fin.ext; simp
    -- Chain-rule identity for I(F, B_{<k}; C_{≥k}) - I(F, B_{<k}; C_k) = I(F, B_{<k}; C_{>k}) + I(C_{>k}; C_k | F, B_{<k}):
    have hL_id : mutualInfo (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC k (Nat.le_of_succ_le hk) t))) -
        mutualInfo (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec idx (fun j => (t j).2.1)), (t idx).2.2))) =
        mutualInfo (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))) +
        condMutualInfo (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.2, (F t, prefB k (Nat.le_of_succ_le hk) t)))) := by
      -- suffC k ≃ (C_k, suffC (k+1))
      let eSC : (Fin (n - k) → C) ≃ (C × (Fin (n - (k + 1)) → C)) :=
        { toFun := fun g => (g ⟨0, by omega⟩, fun j => g ⟨j.1 + 1, by omega⟩)
          invFun := fun p j => if h : j.1 = 0 then p.1 else p.2 ⟨j.1 - 1, by omega⟩
          left_inv := fun g => by
            funext ⟨j, hj⟩; dsimp only; split_ifs with h
            · subst h; rfl
            · congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp) }
      have hmi_eq : mutualInfo (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC k (Nat.le_of_succ_le hk) t))) =
          mutualInfo (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), ((t idx).2.2, suffC (k + 1) hk t)))) := by
        rw [mutualInfo_eq_shannon_sub_cond', mutualInfo_eq_shannon_sub_cond']
        have hfst : (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC k (Nat.le_of_succ_le hk) t))).fst =
            (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), ((t idx).2.2, suffC (k + 1) hk t)))).fst := by
          rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        have hc := condEntropy_map_prodCongr (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC k (Nat.le_of_succ_le hk) t)))
          (Equiv.refl _) eSC
        rw [InfoTheory.Bridge.map_comp_eq] at hc
        have hm : Pn.map ((fun ab => ((Equiv.refl _) ab.1, eSC ab.2)) ∘ fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC k (Nat.le_of_succ_le hk) t)) =
            Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), ((t idx).2.2, suffC (k + 1) hk t))) := by
          congr 1; funext t; refine Prod.ext rfl (Prod.ext ?_ (funext fun j => ?_))
          · change (t ⟨k + 0, _⟩).2.2 = (t idx).2.2
            have h0 : (⟨k + 0, by omega⟩ : Fin n) = idx := Fin.ext (by simp [idx])
            rw [h0]
          · change (t ⟨k + (j.1 + 1), _⟩).2.2 = (t ⟨k + 1 + j.1, _⟩).2.2
            have hj : (⟨k + (j.1 + 1), by have := j.isLt; omega⟩ : Fin n) = ⟨k + 1 + j.1, by have := j.isLt; omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hj]
        rw [hm] at hc; rw [hfst, hc]
      rw [hmi_eq]
      -- Expand everything in terms of shannonEntropy and use hC_indep!
      unfold mutualInfo at hC_indep ⊢
      unfold condMutualInfo; dsimp only
      have hs1 : shannonEntropy (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), ((t idx).2.2, suffC (k + 1) hk t)))) =
          shannonEntropy (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.2, (F t, prefB k (Nat.le_of_succ_le hk) t)))) :=
        (InfoTheory.Bridge.shannonEntropy_map_injective _
          (f := fun p : (Fin K × (Fin k → B)) × C × (Fin (n - (k + 1)) → C) => (p.2.2, p.2.1, p.1))
          (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2
            (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1))).symm.trans (by rw [InfoTheory.Bridge.map_comp_eq]; rfl)
      have hs2 : shannonEntropy (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), ((t idx).2.2, suffC (k + 1) hk t)))).snd =
          shannonEntropy (Pn.map (fun t => (t idx).2.2)) + shannonEntropy (Pn.map (fun t => suffC (k + 1) hk t)) := by
        have h1 : (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), ((t idx).2.2, suffC (k + 1) hk t)))).snd =
            Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t)) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have h2 : (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).fst = Pn.map (fun t => (t idx).2.2) := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have h3 : (Pn.map (fun t => ((t idx).2.2, suffC (k + 1) hk t))).snd = Pn.map (fun t => suffC (k + 1) hk t) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1]; rw [h2, h3] at hC_indep; linarith
      have hs3 : (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), ((t idx).2.2, suffC (k + 1) hk t)))).fst =
          Pn.map (fun t => (F t, prefB k (Nat.le_of_succ_le hk) t)) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs4 : (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec idx (fun j => (t j).2.1)), (t idx).2.2))).fst =
          Pn.map (fun t => (F t, prefB k (Nat.le_of_succ_le hk) t)) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs5 : (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec idx (fun j => (t j).2.1)), (t idx).2.2))).snd =
          Pn.map (fun t => (t idx).2.2) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs6 : (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))).fst =
          Pn.map (fun t => (F t, prefB k (Nat.le_of_succ_le hk) t)) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs7 : (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))).snd =
          Pn.map (fun t => suffC (k + 1) hk t) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hm1 : (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.2, (F t, prefB k (Nat.le_of_succ_le hk) t)))).map (fun x => (x.1, x.2.2)) =
          (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))).map Prod.swap := by
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      have hm2 : (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.2, (F t, prefB k (Nat.le_of_succ_le hk) t)))).map (fun x => (x.2.1, x.2.2)) =
          (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec idx (fun j => (t j).2.1)), (t idx).2.2))).map Prod.swap := by
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      have hm3 : (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.2, (F t, prefB k (Nat.le_of_succ_le hk) t)))).map (fun x => x.2.2) =
          Pn.map (fun t => (F t, prefB k (Nat.le_of_succ_le hk) t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hm1, hm2, hm3,
        InfoTheory.Bridge.shannonEntropy_map_injective _ (f := Prod.swap) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1),
        InfoTheory.Bridge.shannonEntropy_map_injective _ (f := Prod.swap) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)]
      ring
    have hR_id : mutualInfo (Pn.map (fun t => ((F t, prefB (k + 1) hk t), suffC (k + 1) hk t))) =
        mutualInfo (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))) +
        condMutualInfo (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.1, (F t, prefB k (Nat.le_of_succ_le hk) t)))) := by
      let ePB : (Fin (k + 1) → B) ≃ ((Fin k → B) × B) :=
        { toFun := fun g => (fun j => g ⟨j.1, Nat.lt_succ_of_lt j.2⟩, g ⟨k, Nat.lt_succ_self k⟩)
          invFun := fun p j => if h : j.1 < k then p.1 ⟨j.1, h⟩ else p.2
          left_inv := fun g => by
            funext ⟨j, hj⟩; dsimp only; split_ifs with h
            · rfl
            · have : j = k := by omega
              subst this; rfl
          right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun ⟨j, hj⟩ => by simp [hj]) (by simp) }
      have hmi_eq : mutualInfo (Pn.map (fun t => ((F t, prefB (k + 1) hk t), suffC (k + 1) hk t))) =
          mutualInfo (Pn.map (fun t => (((F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).2.1), suffC (k + 1) hk t))) := by
        rw [mutualInfo_comm', mutualInfo_comm' (Pn.map (fun t => (((F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).2.1), suffC (k + 1) hk t))),
          mutualInfo_eq_shannon_sub_cond', mutualInfo_eq_shannon_sub_cond',
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hfst : (Pn.map (Prod.swap ∘ fun t => ((F t, prefB (k + 1) hk t), suffC (k + 1) hk t))).fst =
            (Pn.map (Prod.swap ∘ fun t => (((F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).2.1), suffC (k + 1) hk t))).fst := by
          rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        let e2 : (Fin K × (Fin (k + 1) → B)) ≃ ((Fin K × (Fin k → B)) × B) :=
          (Equiv.prodCongr (Equiv.refl _) ePB).trans (Equiv.prodAssoc _ _ _).symm
        have hc := condEntropy_map_prodCongr (Pn.map (Prod.swap ∘ fun t => ((F t, prefB (k + 1) hk t), suffC (k + 1) hk t)))
          (Equiv.refl _) e2
        rw [InfoTheory.Bridge.map_comp_eq] at hc; rw [hfst, ← hc]; rfl
      rw [hmi_eq]
      unfold mutualInfo condMutualInfo; dsimp only
      have hs1 : shannonEntropy (Pn.map (fun t => (((F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).2.1), suffC (k + 1) hk t))) =
          shannonEntropy (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.1, (F t, prefB k (Nat.le_of_succ_le hk) t)))) :=
        (InfoTheory.Bridge.shannonEntropy_map_injective _
          (f := fun p : ((Fin K × (Fin k → B)) × B) × (Fin (n - (k + 1)) → C) => (p.2, p.1.2, p.1.1))
          (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).2 (Prod.mk.inj (Prod.mk.inj h).2).1)
            (Prod.mk.inj h).1)).symm.trans (by rw [InfoTheory.Bridge.map_comp_eq]; rfl)
      have hs2 : (Pn.map (fun t => (((F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).2.1), suffC (k + 1) hk t))).fst =
          ((Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.1, (F t, prefB k (Nat.le_of_succ_le hk) t)))).map (fun x => (x.2.1, x.2.2))).map Prod.swap := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs3 : (Pn.map (fun t => (((F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).2.1), suffC (k + 1) hk t))).snd =
          Pn.map (fun t => suffC (k + 1) hk t) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs4 : (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))).fst =
          Pn.map (fun t => (F t, prefB k (Nat.le_of_succ_le hk) t)) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hs5 : (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))).snd =
          Pn.map (fun t => suffC (k + 1) hk t) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hm1 : (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.1, (F t, prefB k (Nat.le_of_succ_le hk) t)))).map (fun x => (x.1, x.2.2)) =
          (Pn.map (fun t => ((F t, prefB k (Nat.le_of_succ_le hk) t), suffC (k + 1) hk t))).map Prod.swap := by
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      have hm3 : (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.1, (F t, prefB k (Nat.le_of_succ_le hk) t)))).map (fun x => x.2.2) =
          Pn.map (fun t => (F t, prefB k (Nat.le_of_succ_le hk) t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hs1, hs2, hs3, hs4, hs5, hm1, hm3,
        InfoTheory.Bridge.shannonEntropy_map_injective _ (f := Prod.swap) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1),
        InfoTheory.Bridge.shannonEntropy_map_injective _ (f := Prod.swap) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)]
      ring
    -- Apply lessNoisy_condMutualInfo_le to (U = suffC (k+1), V = (F, prefB k), X_k, B_k, C_k)!
    have hln_step :
        (LessNoisy WB WC →
          condMutualInfo (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.2, (F t, prefB k (Nat.le_of_succ_le hk) t)))) ≤
          condMutualInfo (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.1, (F t, prefB k (Nat.le_of_succ_le hk) t))))) ∧
        (LessNoisy WC WB →
          condMutualInfo (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.1, (F t, prefB k (Nat.le_of_succ_le hk) t)))) ≤
          condMutualInfo (Pn.map (fun t => (suffC (k + 1) hk t, (t idx).2.2, (F t, prefB k (Nat.le_of_succ_le hk) t))))) := by
      let Q5 := Pn.map (fun t => (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t),
        (t idx).1, (t idx).2.1, (t idx).2.2))
      have hmarg_gen : ∀ {Y : Type} [Fintype Y] (W : Channel X Y) (proj : X × B × C → Y),
          P0.map (fun s => (s.1, proj s)) = jointOfChannel PX W →
          ∀ u v x y, (Q5.map (fun t => (t.1, t.2.1, t.2.2.1, proj (t.2.2.1, t.2.2.2.1, t.2.2.2.2)))).pmf (u, v, x, y) =
            (Q5.map (fun t => (t.1, t.2.1, t.2.2.1))).pmf (u, v, x) * (W x).pmf y := by
        intro Y _ W proj hW u v x y
        dsimp only [Q5]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        dsimp only [ProbDist.map, Pn, prodDist]
        let eI : (Fin n → X × B × C) ≃ (X × B × C) × ({j : Fin n // j ≠ idx} → X × B × C) :=
          { toFun := fun t => (t idx, fun j => t j.1)
            invFun := fun p j => if h : j = idx then p.1 else p.2 ⟨j, h⟩
            left_inv := fun t => by funext j; dsimp only; split_ifs with h <;> subst_vars <;> rfl
            right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
        have hind : ∀ (a₁ a₂ : X × B × C) (b : {j : Fin n // j ≠ idx} → X × B × C),
            a₁.1 = a₂.1 →
            (suffC (k + 1) hk (eI.symm (a₁, b)), (F (eI.symm (a₁, b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a₁, b)))) =
            (suffC (k + 1) hk (eI.symm (a₂, b)), (F (eI.symm (a₂, b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a₂, b)))) := by
          intro a₁ a₂ b ha
          refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ (funext fun j => ?_))
          · change (if h : (⟨k + 1 + j.1, _⟩ : Fin n) = idx then a₁ else b ⟨_, h⟩).2.2 =
              (if h : (⟨k + 1 + j.1, _⟩ : Fin n) = idx then a₂ else b ⟨_, h⟩).2.2
            rw [dif_neg (by simp [idx, Fin.ext_iff]; omega), dif_neg (by simp [idx, Fin.ext_iff]; omega)]
          · dsimp only [F]; congr 1; funext j
            change (if h : j = idx then a₁ else b ⟨j, h⟩).1 = (if h : j = idx then a₂ else b ⟨j, h⟩).1
            split_ifs with h
            · exact ha
            · rfl
          · change (if h : (⟨j.1, _⟩ : Fin n) = idx then a₁ else b ⟨_, h⟩).2.1 =
              (if h : (⟨j.1, _⟩ : Fin n) = idx then a₂ else b ⟨_, h⟩).2.1
            rw [dif_neg (by simp [idx, Fin.ext_iff]; have := j.isLt; omega),
              dif_neg (by simp [idx, Fin.ext_iff]; have := j.isLt; omega)]
        have hfac : ∀ (Pcond : (X × B × C) → Prop) [DecidablePred Pcond],
            ∑ t : Fin n → X × B × C,
              (if (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1) = (u, v, x) ∧ Pcond (t idx)
               then ∏ j : Fin n, P0.pmf (t j) else 0) =
            (∑ b : {j : Fin n // j ≠ idx} → X × B × C,
              if ∀ a : X × B × C, a.1 = x →
                  (suffC (k + 1) hk (eI.symm (a, b)), (F (eI.symm (a, b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a, b)))) = (u, v)
              then ∏ j : {j : Fin n // j ≠ idx}, P0.pmf (b j) else 0) *
            (∑ a : X × B × C, if a.1 = x ∧ Pcond a then P0.pmf a else 0) := by
          intro Pcond _
          rw [← Fintype.sum_equiv eI.symm (fun p : (X × B × C) × ({j : Fin n // j ≠ idx} → X × B × C) =>
            if (suffC (k + 1) hk (eI.symm p), (F (eI.symm p), prefB k (Nat.le_of_succ_le hk) (eI.symm p)), p.1.1) = (u, v, x) ∧ Pcond p.1
            then P0.pmf p.1 * ∏ j : {j : Fin n // j ≠ idx}, P0.pmf (p.2 j) else 0) _]
          · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hax : a.1 = x
            · by_cases hpc : Pcond a
              · by_cases huv : (suffC (k + 1) hk (eI.symm (a, b)), (F (eI.symm (a, b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a, b)))) = (u, v)
                · have hall : ∀ a' : X × B × C, a'.1 = x →
                      (suffC (k + 1) hk (eI.symm (a', b)), (F (eI.symm (a', b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a', b)))) = (u, v) :=
                    fun a' ha' => (hind a' a b (ha'.trans hax.symm)).trans huv
                  have hcond1 : (suffC (k + 1) hk (eI.symm (a, b)), (F (eI.symm (a, b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a, b))), a.1) = (u, v, x) ∧ Pcond a :=
                    ⟨Prod.ext (Prod.mk.inj huv).1 (Prod.ext (Prod.mk.inj huv).2 hax), hpc⟩
                  rw [if_pos hcond1, if_pos hall, if_pos ⟨hax, hpc⟩]; ring
                · have hnot : ¬ ∀ a' : X × B × C, a'.1 = x →
                      (suffC (k + 1) hk (eI.symm (a', b)), (F (eI.symm (a', b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a', b)))) = (u, v) :=
                    fun hall => huv (hall a hax)
                  have hcond1 : ¬ ((suffC (k + 1) hk (eI.symm (a, b)), (F (eI.symm (a, b)), prefB k (Nat.le_of_succ_le hk) (eI.symm (a, b))), a.1) = (u, v, x) ∧ Pcond a) := by
                    rintro ⟨heq, _⟩; exact huv (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
                  rw [if_neg hcond1, if_neg hnot, zero_mul]
              · simp [hax, hpc]
            · simp [hax]
          · intro ⟨a, b⟩
            have hprod : ∏ j : Fin n, P0.pmf (eI.symm (a, b) j) =
                P0.pmf a * ∏ j : {j : Fin n // j ≠ idx}, P0.pmf (b j) := by
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
              have ha_idx : eI.symm (a, b) idx = a := by
                change (if h : idx = idx then a else b ⟨idx, h⟩) = a; simp
              rw [ha_idx]; congr 1
              refine Finset.prod_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
                (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                (fun ⟨j, hj⟩ _ => ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩)
                (fun j hj => by
                  change P0.pmf (if h : j = idx then a else b ⟨j, h⟩) = P0.pmf (b ⟨j, Finset.ne_of_mem_erase hj⟩)
                  rw [dif_neg (Finset.ne_of_mem_erase hj)])
            have ha1 : (eI.symm (a, b) idx).1 = a.1 := by
              change (if h : idx = idx then a else b ⟨idx, h⟩).1 = a.1; simp
            have ha2 : eI.symm (a, b) idx = a := by
              change (if h : idx = idx then a else b ⟨idx, h⟩) = a; simp
            rw [hprod, ha1, ha2]
        have hL1 := hfac (fun a => proj a = y)
        have hR1 := hfac (fun _ => True)
        have hLHS_rew : ∑ t : Fin n → X × B × C,
            (if ((suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1, proj (t idx))) = (u, v, x, y)
             then ∏ j : Fin n, P0.pmf (t j) else 0) =
            ∑ t : Fin n → X × B × C,
            (if (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1) = (u, v, x) ∧ proj (t idx) = y
             then ∏ j : Fin n, P0.pmf (t j) else 0) :=
          Finset.sum_congr rfl fun t _ => by
            have hiff : (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1, proj (t idx)) = (u, v, x, y) ↔
                (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1) = (u, v, x) ∧ proj (t idx) = y := by
              constructor
              · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, h3⟩
                rcases Prod.mk.inj h3 with ⟨h3, h4⟩; exact ⟨Prod.ext h1 (Prod.ext h2 h3), h4⟩
              · rintro ⟨h1, h4⟩; rcases Prod.mk.inj h1 with ⟨h1, h2⟩; rcases Prod.mk.inj h2 with ⟨h2, h3⟩
                exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
            by_cases h : (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1, proj (t idx)) = (u, v, x, y)
            · rw [if_pos h, if_pos (hiff.mp h)]
            · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
        have hRHS_rew : ∑ t : Fin n → X × B × C,
            (if (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1) = (u, v, x)
             then ∏ j : Fin n, P0.pmf (t j) else 0) =
            ∑ t : Fin n → X × B × C,
            (if (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1) = (u, v, x) ∧ True
             then ∏ j : Fin n, P0.pmf (t j) else 0) := by simp
        have hW_xy : ∑ a : X × B × C, (if a.1 = x ∧ proj a = y then P0.pmf a else 0) = PX.pmf x * (W x).pmf y := by
          have := congrArg (fun d => d.pmf (x, y)) hW
          dsimp only [ProbDist.map, jointOfChannel] at this
          rw [← this]; refine Finset.sum_congr rfl fun a _ => by
            by_cases h1 : a.1 = x <;> by_cases h2 : proj a = y <;> simp [h1, h2]
        have hPX_x : ∑ a : X × B × C, (if a.1 = x ∧ True then P0.pmf a else 0) = PX.pmf x := by
          have hfst : P0.map Prod.fst = PX := by
            have := congrArg ProbDist.fst hW
            rw [jointOfChannel_fst] at this; rw [← this, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          have := congrArg (fun d => d.pmf x) hfst
          dsimp only [ProbDist.map] at this; rw [← this]
          refine Finset.sum_congr rfl fun a _ => by
            by_cases h1 : a.1 = x
            · rw [if_pos ⟨h1, trivial⟩, if_pos h1]
            · rw [if_neg (fun h => h1 h.1), if_neg h1]
        dsimp only [Q5, ProbDist.map, Pn, prodDist, Function.comp_def]
        trans (∑ t : Fin n → X × B × C,
            if (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1, proj (t idx)) = (u, v, x, y)
            then ∏ j : Fin n, P0.pmf (t j) else 0)
        · refine Finset.sum_congr rfl fun t _ => by congr
        rw [hLHS_rew, hL1, hW_xy]
        trans ((∑ t : Fin n → X × B × C,
            if (suffC (k + 1) hk t, (F t, prefB k (Nat.le_of_succ_le hk) t), (t idx).1) = (u, v, x)
            then ∏ j : Fin n, P0.pmf (t j) else 0) * (W x).pmf y)
        · rw [hRHS_rew, hR1, hPX_x]; ring
        · congr 1; refine Finset.sum_congr rfl fun t _ => by congr
      constructor
      · intro hln
        have hln' := lessNoisy_condMutualInfo_le WB WC hln Q5
          (hmarg_gen WB (fun s => s.2.1) hB0) (hmarg_gen WC (fun s => s.2.2) hC0)
        dsimp only [Q5] at hln'; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hln'; exact hln'
      · intro hln
        let Q5sw := Q5.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.2, t.2.2.2.1))
        have hln' := lessNoisy_condMutualInfo_le WC WB hln Q5sw
          (fun u v x c => by
            have hm1 : Q5sw.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1)) =
                Q5.map (fun t => (t.1, t.2.1, t.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2).2.2)) := by
              dsimp only [Q5sw]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
            have hm2 : Q5sw.map (fun t => (t.1, t.2.1, t.2.2.1)) = Q5.map (fun t => (t.1, t.2.1, t.2.2.1)) := by
              dsimp only [Q5sw]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hm1, hm2]; exact hmarg_gen WC (fun s => s.2.2) hC0 u v x c)
          (fun u v x b => by
            have hm1 : Q5sw.map (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.2)) =
                Q5.map (fun t => (t.1, t.2.1, t.2.2.1, (t.2.2.1, t.2.2.2.1, t.2.2.2.2).2.1)) := by
              dsimp only [Q5sw]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
            have hm2 : Q5sw.map (fun t => (t.1, t.2.1, t.2.2.1)) = Q5.map (fun t => (t.1, t.2.1, t.2.2.1)) := by
              dsimp only [Q5sw]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
            rw [hm1, hm2]; exact hmarg_gen WB (fun s => s.2.1) hB0 u v x b)
        dsimp only [Q5sw, Q5] at hln'; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hln'; exact hln'
    exact ⟨fun hln => by linarith [hln_step.1 hln], fun hln => by linarith [hln_step.2 hln]⟩
  have hΦ0 : Φ 0 (Nat.zero_le n) = mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2.2))) := by
    dsimp only [Φ]
    have hempty : Finset.univ.filter (fun i : Fin n => i.1 < 0) = ∅ := by ext i; simp
    rw [hempty, Finset.sum_empty, zero_add]
    let e0 : (Fin K × (Fin 0 → B)) ≃ Fin K :=
      { toFun := Prod.fst, invFun := fun k => (k, Fin.elim0),
        left_inv := fun ⟨k, g⟩ => Prod.ext rfl (funext fun i => i.elim0), right_inv := fun _ => rfl }
    let eN : (Fin (n - 0) → C) ≃ (Fin n → C) := Equiv.arrowCongr (finCongr (Nat.sub_zero n)) (Equiv.refl C)
    rw [mutualInfo_eq_shannon_sub_cond', mutualInfo_eq_shannon_sub_cond']
    have hc := condEntropy_map_prodCongr (Pn.map (fun t => ((F t, prefB 0 (Nat.zero_le n) t), suffC 0 (Nat.zero_le n) t))) e0 eN
    rw [InfoTheory.Bridge.map_comp_eq] at hc
    have hm : Pn.map ((fun p => (e0 p.1, eN p.2)) ∘ fun t => ((F t, prefB 0 (Nat.zero_le n) t), suffC 0 (Nat.zero_le n) t)) =
        Pn.map (fun t => (F t, fun i => (t i).2.2)) := by
      congr 1; funext t; refine Prod.ext rfl (funext fun i => ?_)
      dsimp only [eN, suffC, Equiv.arrowCongr, finCongr]; simp
    have hfst : shannonEntropy (Pn.map (fun t => ((F t, prefB 0 (Nat.zero_le n) t), suffC 0 (Nat.zero_le n) t))).fst =
        shannonEntropy (Pn.map (fun t => (F t, fun i => (t i).2.2))).fst := by
      rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      exact (InfoTheory.Bridge.shannonEntropy_map_injective _ e0.injective).symm.trans (by rw [InfoTheory.Bridge.map_comp_eq]; rfl)
    rw [hm] at hc; rw [hfst, hc]
  have hΦn : Φ n le_rfl = ∑ i : Fin n, mutualInfo (Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec i (fun j => (t j).2.1)), (t i).2.2))) := by
    dsimp only [Φ]
    have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by ext i; simp [i.2]
    have h0 : mutualInfo (Pn.map (fun t => ((F t, prefB n le_rfl t), suffC n le_rfl t))) = 0 := by
      apply le_antisymm _ (InfoTheory.Bridge.mutualInfo_nonneg _)
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hle : shannonEntropy ((Pn.map (fun t => ((F t, prefB n le_rfl t), suffC n le_rfl t))).map Prod.swap).fst ≤ 0 := by
        haveI : Nonempty (Fin (n - n) → C) := ⟨fun i => (Nat.not_lt_zero i.1 (by simpa using i.2)).elim⟩
        calc _ ≤ log2 (Fintype.card (Fin (n - n) → C) : ℝ) := InfoTheory.Bridge.shannonEntropy_le_log2_card _
          _ = 0 := by simp [log2]
      linarith [condEntropy_nonneg ((Pn.map (fun t => ((F t, prefB n le_rfl t), suffC n le_rfl t))).map Prod.swap)]
    rw [hall, h0, add_zero]
  constructor
  · intro hln
    have hmono : ∀ (k : ℕ) (hk : k ≤ n), Φ 0 (Nat.zero_le n) ≤ Φ k hk := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro hk; exact le_trans (ih (Nat.le_of_succ_le hk)) ((hstep k hk).1 hln)
    have h := hmono n le_rfl; rw [hΦ0, hΦn] at h; exact h
  · intro hln
    have hanti : ∀ (k : ℕ) (hk : k ≤ n), Φ k hk ≤ Φ 0 (Nat.zero_le n) := by
      intro k; induction k with
      | zero => intro _; exact le_rfl
      | succ k ih => intro hk; exact le_trans ((hstep k hk).2 hln) (ih (Nat.le_of_succ_le hk))
    have h := hanti n le_rfl; rw [hΦ0, hΦn] at h; exact h

/-! ### 3. Theorem 5(c): Less-noisy separator -/

theorem lessNoisy_separator_envelope_exact {m : ℕ} {X Z : Type} {Y : Fin m → Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (WZ : Channel X Z)
    (hsep0_neg : w 0 < 0 → LessNoisy WZ (detChannel id))
    (hsep_neg : ∀ j : Fin m, w j.succ < 0 → LessNoisy WZ (sourceChannel P j))
    (hsep_pos : ∀ j : Fin m, 0 < w j.succ → LessNoisy (sourceChannel P j) WZ) :
    kSourceSupport P w = concaveEnvelope (fun q : ProbDist X =>
      w 0 * shannonEntropy q + ∑ j : Fin m, w j.succ * shannonEntropy (pushforward q (sourceChannel P j))) P.fst ∧
    kSourceSupport P w = sSup { val : ℝ | ∃ v ∈ S1 P, val = dot w v } ∧
    ∃ (U : Type) (_ : Fintype U) (Q : Channel X U),
      Fintype.card U ≤ Fintype.card X + 1 ∧
      dot w (singleAuxPoint P Q) = kSourceSupport P w := by
  -- Define single-letter objective φ(q) = w 0 * H(q) + ∑ j, w j.succ * H(q W_j)
  let φ : ProbDist X → ℝ := fun q =>
    w 0 * shannonEntropy q + ∑ j : Fin m, w j.succ * shannonEntropy (pushforward q (sourceChannel P j))
  -- Show kSourceSupport P w ≤ concaveEnvelope φ P.fst!
  -- Couple Z independently of Y given X: P_ext on X × Z × (∀ j, Y j)
  let Pext : ProbDist (X × Z × (∀ j : Fin m, Y j)) :=
    { pmf := fun t => P.pmf (t.1, t.2.2) * (WZ t.1).pmf t.2.1
      nonneg := fun t => mul_nonneg (P.nonneg _) ((WZ _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ x : X, ∑ zy : Z × (∀ j : Fin m, Y j), P.pmf (x, zy.2) * (WZ x).pmf zy.1 = P.fst.pmf x := fun x => by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (WZ x).sum_one, mul_one]; rfl
        simp_rw [h1]; exact P.fst.sum_one }
  have hPext_XY : Pext.map (fun t => (t.1, t.2.2)) = P := by
    classical
    apply ProbDist.ext_pmf; funext ⟨x, ys⟩; dsimp only [ProbDist.map, Pext]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ys]
      · simp only [↓reduceIte, ← Finset.mul_sum, (WZ x).sum_one, mul_one]
      · intro ys' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPext_XZ : Pext.map (fun t => (t.1, t.2.1)) = jointOfChannel P.fst WZ := by
    classical
    apply ProbDist.ext_pmf; funext ⟨x, z⟩; dsimp only [ProbDist.map, Pext, jointOfChannel]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single z]
      · simp only [↓reduceIte, ← Finset.sum_mul]; rfl
      · intro z' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPext_XYj : ∀ j : Fin m, Pext.map (fun t => (t.1, t.2.2 j)) = jointOfChannel P.fst (sourceChannel P j) := fun j => by
    have h1 : Pext.map (fun t => (t.1, t.2.2 j)) = P.map (fun t => (t.1, t.2 j)) := by
      rw [← hPext_XY, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [h1]; exact sourceChannel_joint P j
  -- Converse: for every (n, K, f), dot w (kSourceTuple P n K f) ≤ concaveEnvelope φ P.fst
  have hconv : kSourceSupport P w ≤ concaveEnvelope φ P.fst := by
    rw [kSourceSupport_le_iff]
    have hset : ∀ v ∈ kSourceSet P, dot w v ≤ concaveEnvelope φ P.fst := by
      rintro _ ⟨n, K, f, hn, _, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      let Pn := prodDist Pext n
      let F : (Fin n → X × Z × (∀ j : Fin m, Y j)) → Fin K := fun t => f (fun i => (t i).1)
      -- Unified helper: for any observation Y_obs with channel W_obs and coefficient c,
      -- if (c < 0 → WZ ⪰_ln W_obs) and (0 < c → W_obs ⪰_ln WZ), then
      -- c * H(Y_obs^n | F) ≤ c * ∑ i, H(Y_{obs,i} | F, Z_{<i})!
      have hbound_obs : ∀ {Ω : Type} [Fintype Ω] (Wobs : Channel X Ω)
          (proj : X × Z × (∀ j : Fin m, Y j) → Ω) (c : ℝ),
          Pext.map (fun t => (t.1, proj t)) = jointOfChannel P.fst Wobs →
          (c < 0 → LessNoisy WZ Wobs) →
          (0 < c → LessNoisy Wobs WZ) →
          c * condEntropy (Pn.map (fun t => (fun i => proj (t i), F t))) ≤
            c * ∑ i : Fin n, condEntropy (Pn.map (fun t => (proj (t i), (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1))))) := by
        intro Ω _ Wobs proj c hWobs hneg hpos
        let P0 := Pext.map (fun t => (t.1, t.2.1, proj t))
        have hB0 : P0.map (fun s => (s.1, s.2.1)) = jointOfChannel P.fst WZ := by
          dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]; exact hPext_XZ
        have hC0 : P0.map (fun s => (s.1, s.2.2)) = jointOfChannel P.fst Wobs := by
          dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]; exact hWobs
        have hboth := lessNoisy_history_exchange_both P.fst WZ Wobs P0 hB0 hC0 f
        have hL : mutualInfo ((prodDist P0 n).map (fun t => (f (fun i => (t i).1), fun i => (t i).2.2))) =
            (n : ℝ) * shannonEntropy (Pext.map proj) - condEntropy (Pn.map (fun t => (fun i => proj (t i), F t))) := by
          dsimp only [P0]; rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq, mutualInfo_comm',
            mutualInfo_eq_shannon_sub_cond', InfoTheory.Bridge.map_comp_eq]
          have hfst : (Pn.map (Prod.swap ∘ (fun t => (f (fun i => (t i).1), fun i => (t i).2.2)) ∘
              fun t i => ((t i).1, (t i).2.1, proj (t i)))).fst = prodDist (Pext.map proj) n := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map]; rfl
          rw [hfst, shannonEntropy_prodDist]; rfl
        have hR : ∀ i : Fin n,
            mutualInfo ((prodDist P0 n).map (fun t => ((f (fun r => (t r).1), InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1)), (t i).2.2))) =
            shannonEntropy (Pext.map proj) - condEntropy (Pn.map (fun t => (proj (t i), (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1))))) := fun i => by
          dsimp only [P0]; rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq, mutualInfo_comm',
            mutualInfo_eq_shannon_sub_cond', InfoTheory.Bridge.map_comp_eq]
          have hfst : (Pn.map (Prod.swap ∘ (fun t => ((f (fun r => (t r).1), InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1)), (t i).2.2)) ∘
              fun t r => ((t r).1, (t r).2.1, proj (t r)))).fst = Pext.map proj := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            have : Pn.map (fun t => proj (t i)) = (Pn.map (fun t => t i)).map proj := by rw [InfoTheory.Bridge.map_comp_eq]; rfl
            change Pn.map (fun t => proj (t i)) = Pext.map proj
            rw [this, prodDist_eval Pext n i]
          rw [hfst]; rfl
        rcases lt_trichotomy c 0 with hlt | heq | hgt
        · have h1 := hboth.1 (hneg hlt)
          rw [hL] at h1; simp_rw [hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
          nlinarith
        · rw [heq, zero_mul, zero_mul]
        · have h1 := hboth.2 (hpos hgt)
          rw [hL] at h1; simp_rw [hR, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
          nlinarith
      -- Note: detChannel id is ALWAYS less noisy than any channel WZ!
      have hid_ln : LessNoisy (detChannel id) WZ := fun pX U _ Q => by
        classical
        have hX_eq : (coupleAux (jointOfChannel pX (detChannel id)) Q).map (fun t => (t.1, t.2.2)) =
            (coupleAux (jointOfChannel pX WZ) Q).map (fun t => (t.1, t.2.1)) := by
          apply ProbDist.ext_pmf; funext ⟨u, x⟩
          dsimp only [ProbDist.map, coupleAux, jointOfChannel, detChannel, pointMass]
          have hLHS : ∑ t : U × X × X,
              (if (t.1, t.2.2) = (u, x) then (pX.pmf t.2.1 * if t.2.2 = id t.2.1 then 1 else 0) * (Q t.2.1).pmf t.1 else 0) =
              pX.pmf x * (Q x).pmf u := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · rw [Finset.sum_eq_single x]
                · simp [id]
                · intro x' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x' _ hne; exact Finset.sum_eq_zero fun x'' _ => by
                  by_cases h : x'' = x
                  · subst h; simp [id, Ne.symm hne]
                  · simp [h]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hRHS : ∑ t : U × X × Z,
              (if (t.1, t.2.1) = (u, x) then (pX.pmf t.2.1 * (WZ t.2.1).pmf t.2.2) * (Q t.2.1).pmf t.1 else 0) =
              pX.pmf x * (Q x).pmf u := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (WZ x).sum_one, mul_one]
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          trans (∑ t : U × X × X,
              if (t.1, t.2.2) = (u, x) then (pX.pmf t.2.1 * if t.2.2 = id t.2.1 then 1 else 0) * (Q t.2.1).pmf t.1 else 0)
          · refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
          rw [hLHS, ← hRHS]
          refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
        rw [hX_eq]
        let Wd : DMC X Z :=
          { trans := fun x z => (WZ x).pmf z
            nonneg := fun x z => (WZ x).nonneg z
            sum_one := fun x => (WZ x).sum_one }
        have h1 := InfoTheory.Bridge.mutualInfo_channel_right_le
          ((coupleAux (jointOfChannel pX WZ) Q).map (fun t => (t.1, t.2.1))) Wd
        have hJ_eq : ((InfoTheory.Bridge.dmcLiftRight (α := U) Wd).joint
              ((coupleAux (jointOfChannel pX WZ) Q).map (fun t => (t.1, t.2.1)))).snd =
            (coupleAux (jointOfChannel pX WZ) Q).map (fun t => (t.1, t.2.2)) := by
          apply ProbDist.ext_pmf; funext ⟨u, z⟩
          simp only [InfoTheory.Bridge.dmcLiftRight, ProbDist.snd, DMC.joint, ProbDist.map,
            coupleAux, jointOfChannel, Wd]
          rw [Fintype.sum_prod_type]
          have hinner : ∀ u' : U, ∑ x : X,
              (∑ t : U × X × Z, if (t.1, t.2.1) = (u', x) then (pX.pmf t.2.1 * (WZ t.2.1).pmf t.2.2) * (Q t.2.1).pmf t.1 else 0) *
                (if u' = u then (WZ x).pmf z else 0) =
              if u' = u then ∑ x : X, (pX.pmf x * (WZ x).pmf z) * (Q x).pmf u else 0 := fun u' => by
            by_cases hu : u' = u
            · subst hu; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Fintype.sum_prod_type, Finset.sum_eq_single u']
              · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (WZ x).sum_one, mul_one]; ring
                · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u'' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [hu]
          trans (∑ u' : U, if u' = u then ∑ x : X, (pX.pmf x * (WZ x).pmf z) * (Q x).pmf u else 0)
          · refine Finset.sum_congr rfl fun u' _ => ?_
            refine (Finset.sum_congr rfl fun x _ => ?_).trans (hinner u')
            congr 1; refine Finset.sum_congr rfl fun _ _ => by congr
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          symm
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single z]
            · simp only [↓reduceIte]
            · intro z' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hJ_eq]; exact h1
      -- Apply hbound_obs to X and each Y_j!
      have hP0_id : Pext.map (fun t => (t.1, t.1)) = jointOfChannel P.fst (detChannel id) := by
        classical
        apply ProbDist.ext_pmf; funext ⟨x, x'⟩; dsimp only [ProbDist.map, jointOfChannel, detChannel, pointMass]
        by_cases h : x' = x
        · subst h; simp only [id, ↓reduceIte, mul_one]
          have h1 : Pext.map (fun t => t.1) = P.fst := by
            rw [← hPext_XY, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [← congrArg (fun d => d.pmf x') h1]; dsimp only [ProbDist.map]
          refine Finset.sum_congr rfl fun t _ => by by_cases h2 : t.1 = x' <;> simp [h2]
        · simp only [id, h, ↓reduceIte, mul_zero]; refine Finset.sum_eq_zero fun t _ => by
            rw [if_neg]; intro heq; exact h ((Prod.mk.inj heq).2.symm.trans (Prod.mk.inj heq).1)
      have hb0 := hbound_obs (detChannel id) (fun t => t.1) (w 0) hP0_id hsep0_neg (fun _ => hid_ln)
      have hbj : ∀ j : Fin m, w j.succ * condEntropy (Pn.map (fun t => (fun i => (t i).2.2 j, F t))) ≤
          w j.succ * ∑ i : Fin n, condEntropy (Pn.map (fun t => ((t i).2.2 j, (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1))))) :=
        fun j => hbound_obs (sourceChannel P j) (fun t => t.2.2 j) (w j.succ) (hPext_XYj j) (hsep_neg j) (hsep_pos j)
      -- For each i : Fin n, U_i = (F, Z_{<i}) satisfies U_i - X_i - Y_i, so the i-th summand ≤ concaveEnvelope φ P.fst!
      have hterm_le : ∀ i : Fin n,
          w 0 * condEntropy (Pn.map (fun t => ((t i).1, (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1))))) +
          ∑ j : Fin m, w j.succ * condEntropy (Pn.map (fun t => ((t i).2.2 j, (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1))))) ≤
          concaveEnvelope φ P.fst := by
        intro i
        classical
        let Ui := Fin K × (Fin i.1 → Z)
        let uOf : (Fin n → X × Z × (∀ j : Fin m, Y j)) → Ui :=
          fun t => (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1))
        let pU := Pn.map uOf
        let pXU := Pn.map (fun t => ((t i).1, uOf t))
        obtain ⟨slX, hslX, hH_X⟩ := condEntropy_eq_sum_slice_joint pXU
        have hpXU_snd : pXU.snd = pU := by
          dsimp only [pXU, pU]; rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpXU_snd] at hslX hH_X
        -- Key Markov factorization: uOf t does not depend on (t i).2.2, so Y_{j,i} | (X_i, U_i) ~ sourceChannel P j X_i!
        have hmarkov_j : ∀ (j : Fin m) (u : Ui) (x : X) (y : Y j),
            (Pn.map (fun t => (uOf t, (t i).1, (t i).2.2 j))).pmf (u, x, y) =
            pXU.pmf (x, u) * (sourceChannel P j x).pmf y := fun j u x y => by
          -- Split t : Fin n → X × Z × (∀ j, Y j) into (t i).2.2 and everything else!
          let eSplit : (Fin n → X × Z × (∀ j' : Fin m, Y j')) ≃
              ((∀ j' : Fin m, Y j') × ((Fin n → X × Z) × (∀ r : {r : Fin n // r ≠ i}, ∀ j' : Fin m, Y j'))) :=
            { toFun := fun t => ((t i).2.2, (fun r => ((t r).1, (t r).2.1), fun r => (t r.1).2.2))
              invFun := fun p r => ((p.2.1 r).1, (p.2.1 r).2, if h : r = i then p.1 else p.2.2 ⟨r, h⟩)
              left_inv := fun t => by funext r; dsimp only; split_ifs with h <;> [subst h; skip] <;> rfl
              right_inv := fun ⟨yi, xz, yr⟩ => by
                refine Prod.ext (by simp) (Prod.ext (funext fun r => rfl) (funext fun ⟨r, hr⟩ => by simp [hr])) }
          -- Notice uOf (eSplit.symm (yi, rest)) and (eSplit.symm (yi, rest) i).1 are independent of yi!
          have hu_indep : ∀ (yi : ∀ j' : Fin m, Y j') rest,
              uOf (eSplit.symm (yi, rest)) = (f (fun r => (rest.1 r).1), InfoTheory.Bridge.prefixVec i (fun r => (rest.1 r).2)) := by
            intro yi rest; rfl
          have hP_factor : ∀ (yi : ∀ j' : Fin m, Y j') rest,
              Pn.pmf (eSplit.symm (yi, rest)) =
              P.pmf ((rest.1 i).1, yi) * ((WZ (rest.1 i).1).pmf (rest.1 i).2 *
                ∏ r ∈ Finset.univ.erase i, Pext.pmf (eSplit.symm (yi, rest) r)) := by
            intro yi rest; dsimp only [Pn, prodDist]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hi_eq : eSplit.symm (yi, rest) i = ((rest.1 i).1, (rest.1 i).2, yi) := by
              change ((rest.1 i).1, (rest.1 i).2, if h : i = i then yi else _) = _; simp
            rw [hi_eq]; dsimp only [Pext]; ring
          have hrest_indep : ∀ (yi : ∀ j' : Fin m, Y j') rest (r : Fin n) (hr : r ≠ i),
              Pext.pmf (eSplit.symm (yi, rest) r) = Pext.pmf ((rest.1 r).1, (rest.1 r).2, rest.2 ⟨r, hr⟩) := by
            intro yi rest r hr
            change Pext.pmf ((rest.1 r).1, (rest.1 r).2, if h : r = i then yi else rest.2 ⟨r, h⟩) = _
            rw [dif_neg hr]
          -- Reindex both sums via eSplit.symm
          dsimp only [ProbDist.map, pXU]
          conv_lhs => rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
          conv_rhs => rw [← Fintype.sum_equiv eSplit.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_comm]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun rest _ => ?_
          have hprod_eq : ∀ yi, ∏ r ∈ Finset.univ.erase i, Pext.pmf (eSplit.symm (yi, rest) r) =
              ∏ r : {r : Fin n // r ≠ i}, Pext.pmf ((rest.1 r.1).1, (rest.1 r.1).2, rest.2 r) := fun yi => by
            rw [← Finset.prod_attach (Finset.univ.erase i)]
            refine Fintype.prod_equiv
              { toFun := fun r => ⟨r.1, (Finset.mem_erase.mp r.2).1⟩
                invFun := fun r => ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩⟩
                left_inv := fun _ => rfl, right_inv := fun _ => rfl } _ _ fun ⟨r, hr⟩ => hrest_indep yi rest r (Finset.mem_erase.mp hr).1
          let Wrest := (WZ (rest.1 i).1).pmf (rest.1 i).2 *
            ∏ r : {r : Fin n // r ≠ i}, Pext.pmf ((rest.1 r.1).1, (rest.1 r.1).2, rest.2 r)
          have hL : ∑ yi : ∀ j' : Fin m, Y j',
              (if (uOf (eSplit.symm (yi, rest)), (eSplit.symm (yi, rest) i).1, (eSplit.symm (yi, rest) i).2.2 j) = (u, x, y)
                then Pn.pmf (eSplit.symm (yi, rest)) else 0) =
              (if ((f (fun r => (rest.1 r).1), InfoTheory.Bridge.prefixVec i (fun r => (rest.1 r).2)), (rest.1 i).1) = (u, x)
                then (∑ yi : ∀ j' : Fin m, Y j', if yi j = y then P.pmf (x, yi) else 0) * Wrest else 0) := by
            by_cases hux : ((f (fun r => (rest.1 r).1), InfoTheory.Bridge.prefixVec i (fun r => (rest.1 r).2)), (rest.1 i).1) = (u, x)
            · rw [if_pos hux, Finset.sum_mul]
              rcases Prod.mk.inj hux with ⟨hu, hx⟩
              refine Finset.sum_congr rfl fun yi _ => ?_
              rw [hP_factor, hprod_eq, hu_indep]; dsimp only [eSplit]; simp only [hu, hx]
              by_cases hy : yi j = y <;> simp [hy, hx, Wrest]
            · rw [if_neg hux]; refine Finset.sum_eq_zero fun yi _ => ?_
              rw [if_neg]; intro heq; apply hux
              rcases Prod.mk.inj heq with ⟨h1, h2⟩
              exact Prod.ext h1 (Prod.mk.inj h2).1
          have hR : ∑ yi : ∀ j' : Fin m, Y j',
              (if ((eSplit.symm (yi, rest) i).1, uOf (eSplit.symm (yi, rest))) = (x, u)
                then Pn.pmf (eSplit.symm (yi, rest)) else 0) =
              (if ((f (fun r => (rest.1 r).1), InfoTheory.Bridge.prefixVec i (fun r => (rest.1 r).2)), (rest.1 i).1) = (u, x)
                then P.fst.pmf x * Wrest else 0) := by
            by_cases hux : ((f (fun r => (rest.1 r).1), InfoTheory.Bridge.prefixVec i (fun r => (rest.1 r).2)), (rest.1 i).1) = (u, x)
            · rw [if_pos hux]
              rcases Prod.mk.inj hux with ⟨hu, hx⟩
              have hsum : ∑ yi : ∀ j' : Fin m, Y j', P.pmf (x, yi) = P.fst.pmf x := rfl
              rw [← hsum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun yi _ => ?_
              rw [hP_factor, hprod_eq, hu_indep]
              have he1 : (eSplit.symm (yi, rest) i).1 = x := hx
              rw [he1]; simp only [hu, hx, Wrest, ↓reduceIte]
            · rw [if_neg hux]; refine Finset.sum_eq_zero fun yi _ => ?_
              rw [if_neg]; intro heq; apply hux
              rcases Prod.mk.inj heq with ⟨h1, h2⟩
              exact Prod.ext h2 h1
          trans (∑ yi : ∀ j' : Fin m, Y j',
              if (uOf (eSplit.symm (yi, rest)), (eSplit.symm (yi, rest) i).1, (eSplit.symm (yi, rest) i).2.2 j) = (u, x, y)
              then Pn.pmf (eSplit.symm (yi, rest)) else 0)
          · refine Finset.sum_congr rfl fun yi _ => ?_
            by_cases h : (uOf (eSplit.symm (yi, rest)), (eSplit.symm (yi, rest) i).1, (eSplit.symm (yi, rest) i).2.2 j) = (u, x, y)
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h]
          rw [hL]
          trans ((∑ yi : ∀ j' : Fin m, Y j',
              if ((eSplit.symm (yi, rest) i).1, uOf (eSplit.symm (yi, rest))) = (x, u)
              then Pn.pmf (eSplit.symm (yi, rest)) else 0) * (sourceChannel P j x).pmf y)
          · rw [hR]; split_ifs
            · have hj_joint := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
              dsimp only [jointOfChannel, ProbDist.map] at hj_joint
              have hsum_y : ∑ yi : ∀ j' : Fin m, Y j', (if yi j = y then P.pmf (x, yi) else 0) =
                  P.fst.pmf x * (sourceChannel P j x).pmf y := by
                rw [← hj_joint, Fintype.sum_prod_type, Finset.sum_eq_single x]
                · refine Finset.sum_congr rfl fun yi _ => by simp
                · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum_y]; ring
            · ring
          · congr 1; refine Finset.sum_congr rfl fun yi _ => ?_
            by_cases h : ((eSplit.symm (yi, rest) i).1, uOf (eSplit.symm (yi, rest))) = (x, u)
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h]
        -- Now compute H(Y_{j,i} | U_i) = ∑ u, pU(u) * H(pushforward (slX u) (sourceChannel P j))!
        have hH_Y : ∀ j : Fin m,
            condEntropy (Pn.map (fun t => ((t i).2.2 j, uOf t))) =
            ∑ u : Ui, pU.pmf u * shannonEntropy (pushforward (slX u) (sourceChannel P j)) := fun j => by
          obtain ⟨slY, hslY, hsumY⟩ := condEntropy_eq_sum_slice_joint (Pn.map (fun t => ((t i).2.2 j, uOf t)))
          have hsnd : (Pn.map (fun t => ((t i).2.2 j, uOf t))).snd = pU := by
            dsimp only [pU]; rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hsnd] at hslY hsumY; rw [hsumY]
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hu : 0 < pU.pmf u
          · congr 2; apply ProbDist.ext_pmf; funext y
            rw [hslY u y hu]
            have hpmf_Y : (Pn.map (fun t => ((t i).2.2 j, uOf t))).pmf (y, u) =
                ∑ x : X, (Pn.map (fun t => (uOf t, (t i).1, (t i).2.2 j))).pmf (u, x, y) := by
              dsimp only [ProbDist.map]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun t _ => ?_
              by_cases h : ((t i).2.2 j, uOf t) = (y, u)
              · rw [if_pos h, Finset.sum_eq_single (t i).1]
                · rcases Prod.mk.inj h with ⟨h1, h2⟩; simp [h1, h2]
                · intro x' _ hne; rw [if_neg]; intro heq; exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
                · intro h'; exact absurd (Finset.mem_univ _) h'
              · rw [if_neg h]; symm; refine Finset.sum_eq_zero fun x _ => ?_
                rw [if_neg]; intro heq; apply h
                rcases Prod.mk.inj heq with ⟨h1, h2⟩
                exact Prod.ext (Prod.mk.inj h2).2 h1
            rw [hpmf_Y]; simp_rw [hmarkov_j j u _ y]; rw [Finset.sum_div]
            dsimp only [pushforward, jointOfChannel]; refine Finset.sum_congr rfl fun x _ => ?_
            change _ = (slX u).pmf x * (sourceChannel P j x).pmf y
            rw [hslX u x hu]; ring
          · have hu0 : pU.pmf u = 0 := le_antisymm (not_lt.mp hu) (pU.nonneg u)
            simp [hu0]
        -- Combine into ∑ u, pU(u) * φ(slX u) ≤ concaveEnvelope φ P.fst!
        change w 0 * condEntropy pXU + ∑ j : Fin m, w j.succ * condEntropy (Pn.map (fun t => ((t i).2.2 j, uOf t))) ≤
          concaveEnvelope φ P.fst
        rw [hH_X]; simp_rw [hH_Y, Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        have hrew : ∑ u : Ui, (w 0 * (pU.pmf u * shannonEntropy (slX u)) +
            ∑ j : Fin m, w j.succ * (pU.pmf u * shannonEntropy (pushforward (slX u) (sourceChannel P j)))) =
            ∑ u : Ui, pU.pmf u * φ (slX u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [φ]; rw [mul_add, Finset.mul_sum]; congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        -- Show ∑ u, pU(u) * (slX u)(x) = P.fst(x) and apply le_csSup!
        have havg : ∀ x : X, ∑ u : Ui, pU.pmf u * (slX u).pmf x = P.fst.pmf x := fun x => by
          have h1 : ∑ u : Ui, pU.pmf u * (slX u).pmf x = pXU.fst.pmf x := by
            have hsum : ∑ u : Ui, pXU.pmf (x, u) = pXU.fst.pmf x := rfl
            rw [← hsum]; refine Finset.sum_congr rfl fun u _ => ?_
            by_cases hu : 0 < pU.pmf u
            · rw [hslX u x hu, mul_div_cancel₀ _ hu.ne']
            · have hu0 : pU.pmf u = 0 := le_antisymm (not_lt.mp hu) (pU.nonneg u)
              have hle : pXU.pmf (x, u) ≤ pU.pmf u := by
                rw [← hpXU_snd]; dsimp only [ProbDist.snd]
                exact Finset.single_le_sum (fun x' _ => pXU.nonneg (x', u)) (Finset.mem_univ x)
              have h0 : pXU.pmf (x, u) = 0 := le_antisymm (by linarith) (pXU.nonneg _)
              rw [hu0, h0, zero_mul]
          rw [h1]
          have hfst : pXU.fst = P.fst := by
            dsimp only [pXU, Pn]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            have : (prodDist Pext n).map (fun t => (t i).1) = ((prodDist Pext n).map (fun t => t i)).map Prod.fst := by
              rw [InfoTheory.Bridge.map_comp_eq]; rfl
            change (prodDist Pext n).map (fun t => (t i).1) = P.fst
            rw [this, prodDist_eval Pext n i, ← hPext_XY, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hfst]
        -- Bounded above for concaveEnvelope
        haveI : Nonempty X := ⟨(Classical.choice (probDist_nonempty P)).1⟩
        have hY_ne : ∀ j : Fin m, Nonempty (Y j) := fun j => ⟨(Classical.choice (probDist_nonempty P)).2 j⟩
        have hbdd : BddAbove { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
            (∀ x, P.fst.pmf x = ∑ u, μ.pmf u * (q u).pmf x) ∧ val = ∑ u, μ.pmf u * φ (q u) } := by
          let M := |w 0| * log2 (Fintype.card X : ℝ) + ∑ j : Fin m, |w j.succ| * log2 (Fintype.card (Y j) : ℝ)
          refine ⟨M, ?_⟩
          rintro _ ⟨U, _, μ, q, _, rfl⟩
          have hφ_le : ∀ r : ProbDist X, φ r ≤ M := fun r => by
            dsimp only [φ, M]
            have h0 : w 0 * shannonEntropy r ≤ |w 0| * log2 (Fintype.card X : ℝ) :=
              le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (shannonEntropy_nonneg r))
                (mul_le_mul_of_nonneg_left (shannonEntropy_le_log2_card r) (abs_nonneg _))
            have hj : ∀ j : Fin m, w j.succ * shannonEntropy (pushforward r (sourceChannel P j)) ≤
                |w j.succ| * log2 (Fintype.card (Y j) : ℝ) := fun j => by
              haveI := hY_ne j
              exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (shannonEntropy_nonneg _))
                (mul_le_mul_of_nonneg_left (shannonEntropy_le_log2_card _) (abs_nonneg _))
            exact add_le_add h0 (Finset.sum_le_sum fun j _ => hj j)
          calc ∑ u : U, μ.pmf u * φ (q u)
              ≤ ∑ u : U, μ.pmf u * M := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hφ_le (q u)) (μ.nonneg u)
            _ = M := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
        exact le_csSup hbdd ⟨Ui, inferInstance, pU, slX, fun x => (havg x).symm, rfl⟩
      -- Sum over i and divide by n!
      have hdot_le : (n : ℝ) * dot w (kSourceTuple P n K f) ≤ (n : ℝ) * concaveEnvelope φ P.fst := by
        have hPn_XY : Pn.map (fun t i => ((t i).1, (t i).2.2)) = prodDist P n := by
          dsimp only [Pn]; rw [← hPext_XY]
          exact prodDist_map Pext (fun t => (t.1, t.2.2)) n
        have h0_eq : condEntropy ((prodDist P n).map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) =
            condEntropy (Pn.map (fun t => (fun i => (t i).1, F t))) := by
          rw [← hPn_XY, InfoTheory.Bridge.map_comp_eq]; rfl
        have hj_eq : ∀ j : Fin m, condEntropy ((prodDist P n).map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) =
            condEntropy (Pn.map (fun t => (fun i => (t i).2.2 j, F t))) := fun j => by
          rw [← hPn_XY, InfoTheory.Bridge.map_comp_eq]; rfl
        have hmul : (n : ℝ) * dot w (kSourceTuple P n K f) =
            w 0 * condEntropy (Pn.map (fun t => (fun i => (t i).1, F t))) +
            ∑ j : Fin m, w j.succ * condEntropy (Pn.map (fun t => (fun i => (t i).2.2 j, F t))) := by
          unfold dot kSourceTuple; rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
          simp only [Fin.cases_zero, Fin.cases_succ, h0_eq, hj_eq]
          congr 1
          · field_simp [hn_pos.ne']
          · refine Finset.sum_congr rfl fun j _ => by field_simp [hn_pos.ne']
        rw [hmul]
        calc w 0 * condEntropy (Pn.map (fun t => (fun i => (t i).1, F t))) +
              ∑ j : Fin m, w j.succ * condEntropy (Pn.map (fun t => (fun i => (t i).2.2 j, F t)))
            ≤ w 0 * (∑ i : Fin n, condEntropy (Pn.map (fun t => ((t i).1, (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1)))))) +
              ∑ j : Fin m, w j.succ * (∑ i : Fin n, condEntropy (Pn.map (fun t => ((t i).2.2 j, (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1)))))) :=
              add_le_add hb0 (Finset.sum_le_sum fun j _ => hbj j)
          _ = ∑ i : Fin n, (w 0 * condEntropy (Pn.map (fun t => ((t i).1, (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1))))) +
              ∑ j : Fin m, w j.succ * condEntropy (Pn.map (fun t => ((t i).2.2 j, (F t, InfoTheory.Bridge.prefixVec i (fun r => (t r).2.1)))))) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          _ ≤ ∑ _i : Fin n, concaveEnvelope φ P.fst := Finset.sum_le_sum fun i _ => hterm_le i
          _ = (n : ℝ) * concaveEnvelope φ P.fst := by simp
      exact le_of_mul_le_mul_left hdot_le hn_pos
    have hcont : Continuous (fun v : Fin (m + 1) → ℝ => dot w v) := by
      unfold dot; fun_prop
    exact closure_minimal (fun v hv => hset v hv) (isClosed_le hcont continuous_const)
  -- Attainment of concaveEnvelope φ P.fst in S1 P with |U| ≤ |X| + 1 via Carathéodory + compactness!
  -- First, for any channel Q : Channel X U, dot w (singleAuxPoint P Q) = ∑ u, μ(u) * φ(post u)
  have hQ_eq : ∀ {U : Type} [Fintype U] (Q : Channel X U),
      ∃ (μ : ProbDist U) (post : U → ProbDist X),
        (∀ x, ∑ u, μ.pmf u * (post u).pmf x = P.fst.pmf x) ∧
        dot w (singleAuxPoint P Q) = ∑ u, μ.pmf u * φ (post u) := by
    intro U _ Q
    classical
    obtain ⟨μ, post, havg, hH0, hHj⟩ := source_posterior_decomp P Q
    refine ⟨μ, post, havg, ?_⟩
    unfold dot singleAuxPoint
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
    rw [hH0]; simp_rw [hHj, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [φ]; rw [mul_add, Finset.mul_sum]; congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  -- Second, for any (U, μ, q) decomposing P.fst, Carathéodory reduces to k ≤ |X| + 1 and pads to Fin (|X| + 1)!
  let N := Fintype.card X + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  haveI : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  have hdecomp_to_Q : ∀ {U : Type} [Fintype U] (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x, ∑ u, μ.pmf u * (q u).pmf x = P.fst.pmf x) →
      ∃ Q : Channel X (Fin N), dot w (singleAuxPoint P Q) = ∑ u, μ.pmf u * φ (q u) := by
    intro U _ μ q havg
    obtain ⟨k, hk_le, w', post', hw'_nn, hw'_sum, havg', hval'⟩ :=
      caratheodory_simplex_reduce φ P.fst μ.pmf μ.nonneg μ.sum_one q havg
    -- Pad (w', post') from Fin k to Fin N with 0 weights
    let wPad : Fin N → ℝ := fun i => if h : i.1 < k then w' ⟨i.1, h⟩ else 0
    let postPad : Fin N → ProbDist X := fun i => if h : i.1 < k then post' ⟨i.1, h⟩ else P.fst
    have hwPad_nn : ∀ i, 0 ≤ wPad i := fun i => by dsimp only [wPad]; split_ifs <;> [exact hw'_nn _; exact le_rfl]
    have hsum_pad : ∀ (g : Fin N → ℝ) (g' : Fin k → ℝ),
        (∀ (i : Fin N) (h : i.1 < k), g i = g' ⟨i.1, h⟩) →
        (∀ (i : Fin N), ¬ i.1 < k → g i = 0) →
        ∑ i : Fin N, g i = ∑ j : Fin k, g' j := fun g g' hlt hge => by
      have h1 : ∑ i : Fin N, g i = ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), g i := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
        exact hge i (by simpa using hi)
      rw [h1, ← Finset.sum_attach (Finset.univ.filter (fun i : Fin N => i.1 < k))]
      let eK : {i : Fin N // i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k)} ≃ Fin k :=
        { toFun := fun i => ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
          invFun := fun j => ⟨⟨j.1, lt_of_lt_of_le j.2 hk_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩
          left_inv := fun ⟨⟨i, hi⟩, h⟩ => rfl
          right_inv := fun ⟨j, hj⟩ => rfl }
      exact Fintype.sum_equiv eK _ _ fun ⟨i, hi⟩ => hlt i (Finset.mem_filter.mp hi).2
    have hwPad_sum : ∑ i : Fin N, wPad i = 1 :=
      (hsum_pad wPad w' (fun i h => dif_pos h) (fun i h => dif_neg h)).trans hw'_sum
    have havgPad : ∀ x : X, ∑ i : Fin N, wPad i * (postPad i).pmf x = P.fst.pmf x := fun x =>
      (hsum_pad (fun i => wPad i * (postPad i).pmf x) (fun j => w' j * (post' j).pmf x)
        (fun i h => by dsimp only [wPad, postPad]; rw [dif_pos h, dif_pos h])
        (fun i h => by dsimp only [wPad]; rw [dif_neg h, zero_mul])).trans (havg' x)
    obtain ⟨Q, hH0, hHj⟩ := exists_source_channel_of_convex_decomp P wPad hwPad_nn hwPad_sum postPad havgPad
    refine ⟨Q, ?_⟩
    unfold dot singleAuxPoint
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
    rw [hH0]; simp_rw [hHj, Finset.mul_sum]; rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    have hrew : ∑ i : Fin N, (w 0 * (wPad i * shannonEntropy (postPad i)) +
        ∑ j : Fin m, w j.succ * (wPad i * shannonEntropy (pushforward (postPad i) (sourceChannel P j)))) =
        ∑ i : Fin N, wPad i * φ (postPad i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [φ]; rw [mul_add, Finset.mul_sum]; congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew]
    exact (hsum_pad (fun i => wPad i * φ (postPad i)) (fun j => w' j * φ (post' j))
      (fun i h => by dsimp only [wPad, postPad]; rw [dif_pos h, dif_pos h])
      (fun i h => by dsimp only [wPad]; rw [dif_neg h, zero_mul])).trans hval'.symm
  -- Compactness on K_chan ⊆ (X → Fin N → ℝ): continuous objective attains its supremum!
  let Kchan : Set (X → Fin N → ℝ) :=
    { M | (∀ x i, 0 ≤ M x i) ∧ (∀ x, ∑ i : Fin N, M x i = 1) }
  have hK_compact : IsCompact Kchan := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : X => Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hsub : Kchan ⊆ Set.pi Set.univ fun _ : X => Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) 1 := by
      intro M ⟨hnn, hsum⟩ x _ i _
      refine ⟨hnn x i, ?_⟩
      calc M x i ≤ ∑ i' : Fin N, M x i' := Finset.single_le_sum (fun i' _ => hnn x i') (Finset.mem_univ i)
        _ = 1 := hsum x
    have hclosed : IsClosed Kchan := by
      have h1 : IsClosed { M : X → Fin N → ℝ | ∀ x i, 0 ≤ M x i } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun i =>
          isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply x))
      have h2 : IsClosed { M : X → Fin N → ℝ | ∀ x, ∑ i : Fin N, M x i = 1 } := by
        simp_rw [Set.setOf_forall]
        exact isClosed_iInter fun x =>
          isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    exact hbox.of_isClosed_subset hclosed hsub
  have hK_nonempty : Kchan.Nonempty :=
    ⟨fun _ i => if i = ⟨0, hN_pos⟩ then 1 else 0,
     ⟨fun _ i => by dsimp only; split_ifs <;> norm_num,
      fun _ => by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩⟩
  let toChan : ∀ M : X → Fin N → ℝ, M ∈ Kchan → Channel X (Fin N) :=
    fun M hM x => { pmf := M x, nonneg := hM.1 x, sum_one := hM.2 x }
  -- Express dot w (singleAuxPoint P (toChan M hM)) as a continuous function Fobj M on all of (X → Fin N → ℝ)!
  let negH : ℝ → ℝ := fun p => -(p * Real.log p / Real.log 2)
  have hnegH_cont : Continuous negH :=
    (Real.continuous_mul_log.div_const (Real.log 2)).neg
  let pU_of : (X → Fin N → ℝ) → Fin N → ℝ := fun M i => ∑ x : X, P.fst.pmf x * M x i
  let pXU_of : (X → Fin N → ℝ) → X × Fin N → ℝ := fun M xi => P.fst.pmf xi.1 * M xi.1 xi.2
  let pYU_of : (j : Fin m) → (X → Fin N → ℝ) → Y j × Fin N → ℝ :=
    fun j M yi => ∑ x : X, P.fst.pmf x * (sourceChannel P j x).pmf yi.1 * M x yi.2
  let Fobj : (X → Fin N → ℝ) → ℝ := fun M =>
    w 0 * ((∑ xi : X × Fin N, negH (pXU_of M xi)) - ∑ i : Fin N, negH (pU_of M i)) +
    ∑ j : Fin m, w j.succ * ((∑ yi : Y j × Fin N, negH (pYU_of j M yi)) - ∑ i : Fin N, negH (pU_of M i))
  have hFobj_cont : Continuous Fobj := by
    have hpU : ∀ i, Continuous (fun M => pU_of M i) := fun i => by dsimp only [pU_of]; fun_prop
    have hpXU : ∀ xi, Continuous (fun M => pXU_of M xi) := fun xi => by dsimp only [pXU_of]; fun_prop
    have hpYU : ∀ j yi, Continuous (fun M => pYU_of j M yi) := fun j yi => by dsimp only [pYU_of]; fun_prop
    dsimp only [Fobj]; fun_prop
  have hFobj_eq : ∀ (M : X → Fin N → ℝ) (hM : M ∈ Kchan),
      Fobj M = dot w (singleAuxPoint P (toChan M hM)) := by
    intro M hM
    classical
    let Q := toChan M hM
    have hH_formula : ∀ {α : Type} [Fintype α] (d : ProbDist α),
        shannonEntropy d = ∑ a : α, negH (d.pmf a) := fun d => by
      unfold shannonEntropy negH negPLogP log2; refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : d.pmf a ≤ 0
      · have h0 : d.pmf a = 0 := le_antisymm h (d.nonneg a)
        simp [h0]
      · simp [h, mul_div_assoc]
    have hXU_pmf : ∀ xi : X × Fin N,
        ((coupleAux P Q).map (fun t => (t.2.1, t.1))).pmf xi = pXU_of M xi := fun ⟨x, i⟩ => by
      dsimp only [ProbDist.map, coupleAux, pXU_of, Q, toChan]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp only [↓reduceIte, ← Finset.sum_mul]; rfl
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU_pmf : ∀ i : Fin N,
        ((coupleAux P Q).map (fun t => (t.2.1, t.1))).snd.pmf i = pU_of M i := fun i => by
      dsimp only [ProbDist.snd]; simp_rw [hXU_pmf]; rfl
    have hYU_pmf : ∀ (j : Fin m) (yi : Y j × Fin N),
        ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))).pmf yi = pYU_of j M yi := fun j ⟨y, i⟩ => by
      dsimp only [ProbDist.map, coupleAux, pYU_of, Q, toChan]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
        have hj := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
        dsimp only [jointOfChannel, ProbDist.map] at hj
        have hsum_y : ∑ ys : ∀ j' : Fin m, Y j', (if ys j = y then P.pmf (x, ys) else 0) =
            P.fst.pmf x * (sourceChannel P j x).pmf y := by
          rw [← hj, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun ys _ => by simp
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hrew : ∑ ys : ∀ j' : Fin m, Y j', (if (ys j, i) = (y, i) then P.pmf (x, ys) * M x i else 0) =
            M x i * ∑ ys : ∀ j' : Fin m, Y j', (if ys j = y then P.pmf (x, ys) else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => by
            by_cases hy : ys j = y <;> simp [hy, mul_comm]
        dsimp only
        trans (∑ ys : ∀ j' : Fin m, Y j', if (ys j, i) = (y, i) then P.pmf (x, ys) * M x i else 0)
        · refine Finset.sum_congr rfl fun _ _ => by congr
        rw [hrew, hsum_y]; ring
      · intro i' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hYU_snd : ∀ j : Fin m,
        ((coupleAux P Q).map (fun t => (t.2.2 j, t.1))).snd = ((coupleAux P Q).map (fun t => (t.2.1, t.1))).snd := fun j => by
      rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    change Fobj M = dot w (singleAuxPoint P Q)
    unfold dot singleAuxPoint
    rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ]
    dsimp only [Fobj, condEntropy]
    congr 1
    · congr 1; rw [hH_formula, hH_formula]; simp only [hXU_pmf, hU_pmf]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; rw [hYU_snd j, hH_formula, hH_formula]; simp only [hYU_pmf, hU_pmf]
  -- Extract maximizer M* ∈ Kchan of Fobj!
  obtain ⟨Mstar, hMstar, hMstar_max⟩ := hK_compact.exists_isMaxOn hK_nonempty hFobj_cont.continuousOn
  let Qstar := toChan Mstar hMstar
  have hQstar_mem : singleAuxPoint P Qstar ∈ S1 P :=
    subset_convexHull ℝ (S1Raw P) ⟨Fin N, inferInstance, Qstar, rfl⟩
  have hQstar_in_R : singleAuxPoint P Qstar ∈ kSourceRegion P := S1_subset_kSourceRegion P hQstar_mem
  have hbdd_supp : BddAbove { val : ℝ | ∃ v ∈ kSourceRegion P, val = dot w v } :=
    ⟨concaveEnvelope φ P.fst, fun _ ⟨v, hv, hveq⟩ => by rw [hveq]; exact (kSourceSupport_le_iff P w _).mp hconv v hv⟩
  have hQstar_le_supp : dot w (singleAuxPoint P Qstar) ≤ kSourceSupport P w :=
    le_csSup hbdd_supp ⟨singleAuxPoint P Qstar, hQstar_in_R, rfl⟩
  have hconc_le_Qstar : concaveEnvelope φ P.fst ≤ dot w (singleAuxPoint P Qstar) := by
    unfold concaveEnvelope
    refine csSup_le ?_ ?_
    · exact ⟨φ P.fst, Unit, inferInstance, pointMass (), fun _ => P.fst, fun x => by simp [pointMass], by simp [pointMass]⟩
    · rintro _ ⟨U, _, μ, q, havg, rfl⟩
      obtain ⟨Q, hQ⟩ := hdecomp_to_Q μ q (fun x => (havg x).symm)
      rw [← hQ]
      let MQ : X → Fin N → ℝ := fun x i => (Q x).pmf i
      have hMQ : MQ ∈ Kchan := ⟨fun x i => (Q x).nonneg i, fun x => (Q x).sum_one⟩
      have hMQ_eq : toChan MQ hMQ = Q := by funext x; apply ProbDist.ext_pmf; rfl
      rw [← hMQ_eq, ← hFobj_eq MQ hMQ, ← hFobj_eq Mstar hMstar]
      exact hMstar_max hMQ
  have hsupp_eq : kSourceSupport P w = dot w (singleAuxPoint P Qstar) :=
    le_antisymm (le_trans hconv hconc_le_Qstar) hQstar_le_supp
  have hS1_eq : sSup { val : ℝ | ∃ v ∈ S1 P, val = dot w v } = dot w (singleAuxPoint P Qstar) := by
    apply le_antisymm
    · refine csSup_le ⟨dot w (singleAuxPoint P Qstar), singleAuxPoint P Qstar, hQstar_mem, rfl⟩ ?_
      rintro _ ⟨v, hv, rfl⟩
      exact le_trans (le_csSup hbdd_supp ⟨v, S1_subset_kSourceRegion P hv, rfl⟩) hsupp_eq.le
    · refine le_csSup ?_ ⟨singleAuxPoint P Qstar, hQstar_mem, rfl⟩
      obtain ⟨M, hM⟩ := hbdd_supp
      exact ⟨M, fun _ ⟨v, hv, hveq⟩ => hM ⟨v, S1_subset_kSourceRegion P hv, hveq⟩⟩
  exact ⟨le_antisymm hconv (hconc_le_Qstar.trans hQstar_le_supp),
    hsupp_eq.trans hS1_eq.symm, Fin N, inferInstance, Qstar, by simp [N], hsupp_eq.symm⟩

/-- **Theorem 5(c) (`thm:degraded` part (c))**:
    If a finite channel `W_Z : Channel X Z` satisfies `W_Z ⪰_ln W_j` whenever `w_j < 0` and
    `W_j ⪰_ln W_Z` whenever `w_j > 0` (with `W_0 = id`), then
    `kSourceSupport P w = sSup { dot w v | v ∈ S1 P }`, attained with `|U| ≤ |X| + 1`. -/
theorem lessNoisy_separator_exact {m : ℕ} {X Z : Type} {Y : Fin m → Type}
    [Fintype X] [DecidableEq X] [Fintype Z] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (w : Fin (m + 1) → ℝ)
    (WZ : Channel X Z)
    (hsep0_neg : w 0 < 0 → LessNoisy WZ (detChannel id))
    (hsep_neg : ∀ j : Fin m, w j.succ < 0 → LessNoisy WZ (sourceChannel P j))
    (hsep_pos : ∀ j : Fin m, 0 < w j.succ → LessNoisy (sourceChannel P j) WZ) :
    kSourceSupport P w = sSup { val : ℝ | ∃ v ∈ S1 P, val = dot w v } ∧
    ∃ (U : Type) (_ : Fintype U) (Q : Channel X U),
      Fintype.card U ≤ Fintype.card X + 1 ∧
      dot w (singleAuxPoint P Q) = kSourceSupport P w := by
  exact (lessNoisy_separator_envelope_exact P w WZ hsep0_neg hsep_neg hsep_pos).2

end InfoTheory.PaperProofs.FourSourceEntropyBinning
