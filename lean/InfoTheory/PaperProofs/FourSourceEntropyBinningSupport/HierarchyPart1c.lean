import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.OneStageCompact
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2b

/-!
# Theorem 3(b)(i) (`thm:hierarchy`): Binary `w₀ = 0` Separation `conv R₁(P) ⊊ conv R₂(P)`
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private abbrev Y_b1 : Fin 3 → Type := Fin3Out (Option Bool) Bool Bool

private noncomputable def W_b1 : Channel Bool (∀ j : Fin 3, Y_b1 j) := fun x =>
  ((erasureChannel (1 / 2) (by norm_num) (by norm_num) x).prod
    ((bscChannel (4 / 5) (by norm_num) (by norm_num) x).prod
     (bscChannel (3 / 4) (by norm_num) (by norm_num) x))).map
    (fin3OutEquiv (Option Bool) Bool Bool)

private noncomputable def P_b1 : ProbDist (Bool × (∀ j : Fin 3, Y_b1 j)) :=
  jointOfChannel (ProbDist.uniform (α := Bool)) W_b1

private def w_b1 : Fin 4 → ℝ := ![0, 2, -1, -1]

private noncomputable def c0_b1 : ℝ :=
  2 * sourceHY P_b1 0 - sourceHY P_b1 1 - sourceHY P_b1 2

private lemma prod_map_fst {α β : Type} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    (P.prod Q).map Prod.fst = P := by
  classical
  apply ProbDist.ext_pmf; funext a; dsimp only [ProbDist.map, ProbDist.prod]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp only [↓reduceIte]; rw [← Finset.mul_sum, Q.sum_one, mul_one]
  · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma prod_map_snd {α β : Type} [Fintype α] [Fintype β] (P : ProbDist α) (Q : ProbDist β) :
    (P.prod Q).map Prod.snd = Q := by
  classical
  apply ProbDist.ext_pmf; funext b; dsimp only [ProbDist.map, ProbDist.prod]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single b]
  · simp only [↓reduceIte]; rw [← Finset.sum_mul, P.sum_one, one_mul]
  · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hP_b1_marg_gen {β : Type} [Fintype β] (proj : (∀ j : Fin 3, Y_b1 j) → β)
    (Wj : Channel Bool β) (hW : ∀ x, (W_b1 x).map proj = Wj x) :
    P_b1.map (fun t => (t.1, proj t.2)) = jointOfChannel (ProbDist.uniform (α := Bool)) Wj := by
  classical
  apply ProbDist.ext_pmf; funext ⟨x, y⟩
  dsimp only [P_b1, ProbDist.map, jointOfChannel]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · trans (ProbDist.uniform (α := Bool)).pmf x * ((W_b1 x).map proj).pmf y
    · dsimp only [ProbDist.map]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
      by_cases h : proj ys = y
      · subst h; simp
      · simp [h]
    · rw [hW x]
  · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hP_b1_marg0 :
    P_b1.map (fun t => (t.1, t.2 0)) =
      jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel (1 / 2) (by norm_num) (by norm_num)) :=
  hP_b1_marg_gen (fun f => f 0) _ fun x => by
    dsimp only [W_b1]; rw [InfoTheory.Bridge.map_comp_eq]
    change (((erasureChannel (1 / 2) (by norm_num) (by norm_num) x).prod
        ((bscChannel (4 / 5) (by norm_num) (by norm_num) x).prod
         (bscChannel (3 / 4) (by norm_num) (by norm_num) x))).map Prod.fst) = _
    exact prod_map_fst _ _

private lemma hP_b1_marg1 :
    P_b1.map (fun t => (t.1, t.2 1)) =
      jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel (4 / 5) (by norm_num) (by norm_num)) :=
  hP_b1_marg_gen (fun f => f 1) _ fun x => by
    dsimp only [W_b1]; rw [InfoTheory.Bridge.map_comp_eq]
    change (((erasureChannel (1 / 2) (by norm_num) (by norm_num) x).prod
        ((bscChannel (4 / 5) (by norm_num) (by norm_num) x).prod
         (bscChannel (3 / 4) (by norm_num) (by norm_num) x))).map (Prod.fst ∘ Prod.snd)) = _
    rw [← InfoTheory.Bridge.map_comp_eq, prod_map_snd, prod_map_fst]

private lemma hP_b1_marg2 :
    P_b1.map (fun t => (t.1, t.2 2)) =
      jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel (3 / 4) (by norm_num) (by norm_num)) :=
  hP_b1_marg_gen (fun f => f 2) _ fun x => by
    dsimp only [W_b1]; rw [InfoTheory.Bridge.map_comp_eq]
    change (((erasureChannel (1 / 2) (by norm_num) (by norm_num) x).prod
        ((bscChannel (4 / 5) (by norm_num) (by norm_num) x).prod
         (bscChannel (3 / 4) (by norm_num) (by norm_num) x))).map (Prod.snd ∘ Prod.snd)) = _
    rw [← InfoTheory.Bridge.map_comp_eq, prod_map_snd, prod_map_snd]

private lemma hP_b1_proj {U β : Type} [Fintype U] [Fintype β] (Q : Channel Bool U)
    (proj : (∀ j : Fin 3, Y_b1 j) → β) (Wj : Channel Bool β)
    (hm : P_b1.map (fun t => (t.1, proj t.2)) = jointOfChannel (ProbDist.uniform (α := Bool)) Wj) :
    (coupleAux P_b1 Q).map (fun t => (t.1, t.2.1, proj t.2.2)) =
      { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) Wj).pmf (t.2.1, t.2.2) * (Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one } := by
  classical
  apply ProbDist.ext_pmf; funext ⟨u, x, y⟩
  rw [← hm]; dsimp only [ProbDist.map, coupleAux]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun ys _ => by by_cases h : proj ys = y <;> simp [h]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma hP_b1_aux_diff {z34 z45 : ℝ}
    (hmax34 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z34 → Jfunc ((3 / 4) * z) - (1 / 2) * Jfunc z < Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34)
    (hmax45 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z45 → Jfunc ((4 / 5) * z) - (1 / 2) * Jfunc z < Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45)
    {U : Type} [Fintype U] (Q : Channel Bool U) :
    let J := coupleAux P_b1 Q
    mutualInfo (J.map (fun t => (t.1, t.2.2 0))) = (1 / 2) * mutualInfo (J.map (fun t => (t.1, t.2.1))) ∧
    mutualInfo (J.map (fun t => (t.1, t.2.2 1))) - mutualInfo (J.map (fun t => (t.1, t.2.2 0))) ≤
      Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45 ∧
    mutualInfo (J.map (fun t => (t.1, t.2.2 2))) - mutualInfo (J.map (fun t => (t.1, t.2.2 0))) ≤
      Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34 := by
  intro J
  have h0 := binary_erasure_mutualInfo (q := 1 / 2) (by norm_num) (by norm_num) Q
  have hp0 := hP_b1_proj Q (fun f => f 0) _ hP_b1_marg0
  have hI0 : mutualInfo (J.map (fun t => (t.1, t.2.2 0))) = (1 / 2) * mutualInfo (J.map (fun t => (t.1, t.2.1))) := by
    have h1 : J.map (fun t => (t.1, t.2.2 0)) = (J.map (fun t => (t.1, t.2.1, t.2.2 0))).map (fun t => (t.1, t.2.2)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have h2 : J.map (fun t => (t.1, t.2.1)) = (J.map (fun t => (t.1, t.2.1, t.2.2 0))).map (fun t => (t.1, t.2.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [h1, h2, hp0]; exact h0
  have hbd_bsc : ∀ (proj : (∀ j : Fin 3, Y_b1 j) → Bool) (r zStar : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
      (hm : P_b1.map (fun t => (t.1, proj t.2)) = jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel r hr0 hr1))
      (hmax : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ zStar → Jfunc (r * z) - (1 / 2) * Jfunc z < Jfunc (r * zStar) - (1 / 2) * Jfunc zStar),
      mutualInfo (J.map (fun t => (t.1, proj t.2.2))) - (1 / 2) * mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤
        Jfunc (r * zStar) - (1 / 2) * Jfunc zStar := by
    intro proj r zStar hr0 hr1 hm hmax
    obtain ⟨post, _, hIX, hIY⟩ := binary_bsc_mutualInfo hr0 hr1 Q
    have hpj := hP_b1_proj Q proj _ hm
    have h1 : J.map (fun t => (t.1, proj t.2.2)) = (J.map (fun t => (t.1, t.2.1, proj t.2.2))).map (fun t => (t.1, t.2.2)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have h2 : J.map (fun t => (t.1, t.2.1)) = (J.map (fun t => (t.1, t.2.1, proj t.2.2))).map (fun t => (t.1, t.2.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [h1, h2, hpj, hIX, hIY, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc ∑ u : U, (_ * Jfunc (r * |2 * (post u).pmf true - 1|) - (1 / 2) * (_ * Jfunc |2 * (post u).pmf true - 1|))
        = ∑ u : U, ((J.map (fun t => (t.1, t.2.1, proj t.2.2))).map Prod.fst).pmf u *
            (Jfunc (r * |2 * (post u).pmf true - 1|) - (1 / 2) * Jfunc |2 * (post u).pmf true - 1|) := by
          rw [hpj]; refine Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ∑ u : U, ((J.map (fun t => (t.1, t.2.1, proj t.2.2))).map Prod.fst).pmf u * (Jfunc (r * zStar) - (1 / 2) * Jfunc zStar) := by
          refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ((ProbDist.map _ _).nonneg u)
          have h0 := (post u).nonneg true
          have h1 : (post u).pmf true ≤ 1 := by
            have hs := (post u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(post u).nonneg false]
          have hz_mem : |2 * (post u).pmf true - 1| ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
          by_cases heq : |2 * (post u).pmf true - 1| = zStar
          · rw [heq]
          · exact (hmax _ hz_mem heq).le
      _ = Jfunc (r * zStar) - (1 / 2) * Jfunc zStar := by
          rw [← Finset.sum_mul, (ProbDist.map _ _).sum_one, one_mul]
  exact ⟨hI0, by rw [hI0]; exact hbd_bsc (fun f => f 1) (4 / 5) z45 (by norm_num) (by norm_num) hP_b1_marg1 hmax45,
    by rw [hI0]; exact hbd_bsc (fun f => f 2) (3 / 4) z34 (by norm_num) (by norm_num) hP_b1_marg2 hmax34⟩

private lemma hP_b1_conv {z34 z45 : ℝ}
    (hmax34 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z34 → Jfunc ((3 / 4) * z) - (1 / 2) * Jfunc z < Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34)
    (hmax45 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z45 → Jfunc ((4 / 5) * z) - (1 / 2) * Jfunc z < Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45) :
    kSourceSupport P_b1 w_b1 ≤
      c0_b1 + (Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45) + (Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34) := by
  classical
  let d34 : ℝ := Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34
  let d45 : ℝ := Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45
  rw [kSourceSupport_le_iff]
  have hset : ∀ v ∈ kSourceSet P_b1, dot w_b1 v ≤ c0_b1 + d45 + d34 := by
    rintro _ ⟨n, K, f, hn, _, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let Pn := prodDist P_b1 n
    let F : (Fin n → Bool × (∀ j : Fin 3, Y_b1 j)) → Fin K := fun t => f (fun i => (t i).1)
    have hpair_bd : ∀ (j : Fin 3) (dj : ℝ),
        (∀ (U : Type) [Fintype U] (Q : Channel Bool U),
          mutualInfo ((coupleAux P_b1 Q).map (fun t => (t.1, t.2.2 j))) -
          mutualInfo ((coupleAux P_b1 Q).map (fun t => (t.1, t.2.2 0))) ≤ dj) →
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 j))) -
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0))) ≤ (n : ℝ) * dj := by
      intro j dj hdj
      let Qall : ProbDist (Fin K × (Fin n → Y_b1 j) × (Fin n → Y_b1 0)) :=
        Pn.map (fun t => (F t, (fun i => (t i).2 j), (fun i => (t i).2 0)))
      let P0_j0 : ProbDist (Y_b1 j × Y_b1 0) := P_b1.map (fun t => (t.2 j, t.2 0))
      have hiid : Qall.map (fun t => fun i => (t.2.1 i, t.2.2 i)) = prodDist P0_j0 n := by
        dsimp only [Qall, P0_j0, Pn]; rw [InfoTheory.Bridge.map_comp_eq, ← prodDist_map P_b1 _ n]; rfl
      have hcsi := mutualInfo_diff_csiszar Qall P0_j0 hiid
      have hQ1 : Qall.map (fun t => (t.1, t.2.1)) = Pn.map (fun t => (F t, fun i => (t i).2 j)) := by
        dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hQ0 : Qall.map (fun t => (t.1, t.2.2)) = Pn.map (fun t => (F t, fun i => (t i).2 0)) := by
        dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← hQ1, ← hQ0, hcsi]
      calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, dj := Finset.sum_le_sum fun i _ => by
            let Vi := Fin K × (Fin i.1 → Y_b1 j) × (Fin (n - 1 - i.1) → Y_b1 0)
            let restDist : ProbDist ({k : Fin n // k ≠ i} → Bool × (∀ l : Fin 3, Y_b1 l)) :=
              { pmf := fun g => ∏ k : {k : Fin n // k ≠ i}, P_b1.pmf (g k)
                nonneg := fun g => Finset.prod_nonneg fun k _ => P_b1.nonneg _
                sum_one := by
                  rw [← Fintype.prod_sum (fun (_ : {k : Fin n // k ≠ i}) xy => P_b1.pmf xy)]
                  exact Finset.prod_eq_one fun _ _ => P_b1.sum_one }
            let mkVi : Bool → ({k : Fin n // k ≠ i} → Bool × (∀ l : Fin 3, Y_b1 l)) → Vi := fun x g =>
              (f (fun k => if h : k = i then x else (g ⟨k, h⟩).1),
               fun k => (g ⟨⟨k.1, lt_trans k.2 i.2⟩, by intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; have := k.2; omega⟩).2 j,
               fun k => (g ⟨⟨i.1 + 1 + k.1, by have := k.2; omega⟩, by intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega⟩).2 0)
            let Qi : Channel Bool Vi := fun x => restDist.map (mkVi x)
            have hQi : coupleAux P_b1 Qi = Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec i (fun k => (t k).2 j),
                InfoTheory.Bridge.suffixVec i (fun k => (t k).2 0)), ((t i).1, (t i).2))) := by
              let eI : (Fin n → Bool × (∀ l : Fin 3, Y_b1 l)) ≃
                  ((Bool × (∀ l : Fin 3, Y_b1 l)) × ({k : Fin n // k ≠ i} → Bool × (∀ l : Fin 3, Y_b1 l))) :=
                { toFun := fun t => (t i, fun k => t k.1)
                  invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
                  left_inv := fun t => by funext k; dsimp only; split_ifs with h <;> subst_vars <;> rfl
                  right_inv := fun ⟨a', g⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
              apply ProbDist.ext_pmf; funext ⟨v, x, y⟩
              dsimp only [coupleAux, Qi, ProbDist.map]
              rw [Finset.mul_sum]; symm
              rw [← Fintype.sum_equiv eI.symm (fun p =>
                if (mkVi p.1.1 p.2, p.1) = (v, (x, y)) then P_b1.pmf p.1 * restDist.pmf p.2 else 0) _]
              · rw [Fintype.sum_prod_type, Finset.sum_eq_single (x, y)]
                · refine Finset.sum_congr rfl fun g _ => by by_cases h : mkVi x g = v <;> simp [h]
                · intro xy' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro ⟨xy', g⟩
                have hpmf : Pn.pmf (eI.symm (xy', g)) = P_b1.pmf xy' * restDist.pmf g := by
                  dsimp only [Pn, prodDist, restDist, eI, Equiv.coe_fn_symm_mk]
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
                  simp only [↓reduceDIte]; congr 1
                  refine Finset.prod_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
                    (fun k hk => by simp [Finset.ne_of_mem_erase hk])
                have hval : ((F (eI.symm (xy', g)),
                    InfoTheory.Bridge.prefixVec i (fun k => (eI.symm (xy', g) k).2 j),
                    InfoTheory.Bridge.suffixVec i (fun k => (eI.symm (xy', g) k).2 0)),
                    ((eI.symm (xy', g) i).1, (eI.symm (xy', g) i).2)) = (mkVi xy'.1 g, xy') := by
                  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (by simp [eI])
                  · dsimp only [F, mkVi, eI, Equiv.coe_fn_symm_mk]; congr 1; funext k; split_ifs <;> rfl
                  · funext k; dsimp only [InfoTheory.Bridge.prefixVec, mkVi, eI, Equiv.coe_fn_symm_mk]
                    rw [dif_neg (by intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; have := k.2; omega)]
                  · funext k; dsimp only [InfoTheory.Bridge.suffixVec, mkVi, eI, Equiv.coe_fn_symm_mk]
                    rw [dif_neg (by intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega)]
                by_cases h : (mkVi xy'.1 g, xy') = (v, (x, y))
                · rw [if_pos h, if_pos (hval.trans h), hpmf]
                · rw [if_neg h, if_neg (fun h' => h (hval.symm.trans h'))]
            have hle := hdj Vi Qi
            rw [hQi, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hle
            dsimp only [Qall]
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
            exact hle
        _ = (n : ℝ) * dj := by simp [Finset.sum_const, nsmul_eq_mul]
    have h1 := hpair_bd 1 d45 (fun U _ Q => (hP_b1_aux_diff hmax34 hmax45 Q).2.1)
    have h2 := hpair_bd 2 d34 (fun U _ Q => (hP_b1_aux_diff hmax34 hmax45 Q).2.2)
    have hI_j : ∀ j : Fin 3,
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 j))) =
        (n : ℝ) * sourceHY P_b1 j - condEntropy (Pn.map (fun t => (fun i => (t i).2 j, F t))) := by
      intro j
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (Pn.map (fun t => (F t, fun i => (t i).2 j))).map Prod.swap = Pn.map (fun t => (fun i => (t i).2 j, F t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (Pn.map (fun t => (fun i => (t i).2 j, F t))).fst = prodDist (P_b1.map (fun t => t.2 j)) n := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map P_b1 (fun t => t.2 j) n]; rfl
      rw [hsw, hfst, shannonEntropy_prodDist]; rfl
    have hdot_eq : (n : ℝ) * dot w_b1 (kSourceTuple P_b1 n K f) =
        (n : ℝ) * c0_b1 +
        (mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 1))) - mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0)))) +
        (mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 2))) - mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0)))) := by
      rw [hI_j 0, hI_j 1, hI_j 2]
      unfold dot kSourceTuple w_b1 c0_b1; rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, zero_mul, zero_add, Fin.cases_succ]
      change (n : ℝ) * (2 * (condEntropy (Pn.map (fun t => (fun i => (t i).2 0, F t))) / (n : ℝ)) +
        (-1) * (condEntropy (Pn.map (fun t => (fun i => (t i).2 1, F t))) / (n : ℝ)) +
        (-1) * (condEntropy (Pn.map (fun t => (fun i => (t i).2 2, F t))) / (n : ℝ))) = _
      field_simp [hn_pos.ne']; ring
    nlinarith
  have hcont : Continuous (fun v : Fin 4 → ℝ => dot w_b1 v) := by
    unfold dot; fun_prop
  exact closure_minimal (fun v hv => hset v hv) (isClosed_le hcont continuous_const)

private lemma hP_b1_J_bsc_sym {z34 z45 : ℝ}
    (hmax34 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z34 → Jfunc ((3 / 4) * z) - (1 / 2) * Jfunc z < Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34)
    (hmax45 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z45 → Jfunc ((4 / 5) * z) - (1 / 2) * Jfunc z < Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    let J := coupleAux P_b1 (bscChannel z hz0 hz1)
    mutualInfo (J.map (fun t => (t.1, t.2.1))) = Jfunc z ∧
    mutualInfo (J.map (fun t => (t.1, t.2.2 0))) = (1 / 2) * Jfunc z ∧
    (∀ (proj : (∀ j : Fin 3, Y_b1 j) → Bool) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
      (hm : P_b1.map (fun t => (t.1, proj t.2)) = jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel r hr0 hr1)),
      mutualInfo (J.map (fun t => (t.1, proj t.2.2))) = Jfunc (r * z)) := by
  intro J
  have h0 := (hP_b1_aux_diff hmax34 hmax45 (bscChannel z hz0 hz1)).1
  have hpost_bias : ∀ (proj : (∀ j : Fin 3, Y_b1 j) → Bool) (rj : ℝ) (hrj0 : 0 ≤ rj) (hrj1 : rj ≤ 1)
      (hm : P_b1.map (fun t => (t.1, proj t.2)) = jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel rj hrj0 hrj1)),
      mutualInfo (J.map (fun t => (t.1, t.2.1))) = Jfunc z ∧
      mutualInfo (J.map (fun t => (t.1, proj t.2.2))) = Jfunc (rj * z) := by
    intro proj rj hrj0 hrj1 hm
    obtain ⟨post, hpost, hIX, hIY⟩ := binary_bsc_mutualInfo hrj0 hrj1 (bscChannel z hz0 hz1)
    have hpj := hP_b1_proj (bscChannel z hz0 hz1) proj _ hm
    have h1 : J.map (fun t => (t.1, proj t.2.2)) = (J.map (fun t => (t.1, t.2.1, proj t.2.2))).map (fun t => (t.1, t.2.2)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have h2 : J.map (fun t => (t.1, t.2.1)) = (J.map (fun t => (t.1, t.2.1, proj t.2.2))).map (fun t => (t.1, t.2.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hbias : ∀ u : Bool, |2 * (post u).pmf true - 1| = z := by
      intro u
      have hpU : ((J.map (fun t => (t.1, t.2.1, proj t.2.2))).map Prod.fst).pmf u = 1 / 2 := by
        rw [hpj]; dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform, bscChannel, bscProbChannel]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · simp only [↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool]
          cases u <;> simp <;> ring
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hu : 0 < ((J.map (fun t => (t.1, t.2.1, proj t.2.2))).map Prod.fst).pmf u := by rw [hpU]; norm_num
      have hpu := hpost u true (by rwa [← hpj])
      have hnum : ((J.map (fun t => (t.1, t.2.1, proj t.2.2))).map (fun t => (t.2.1, t.1))).pmf (true, u) =
          if u = true then (1 + z) / 4 else (1 - z) / 4 := by
        rw [hpj]; dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform, bscChannel, bscProbChannel]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single true]
          · simp only [↓reduceIte, Fintype.sum_bool]; cases u <;> simp <;> ring
          · intro x _ hx; exact Finset.sum_eq_zero fun _ _ => by simp [hx]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpu, ← hpj, hpU, hnum]
      cases u
      · rw [if_neg (by decide), show 2 * ((1 - z) / 4 / (1 / 2)) - 1 = -z by ring, abs_neg, abs_of_nonneg hz0]
      · rw [if_pos rfl, show 2 * ((1 + z) / 4 / (1 / 2)) - 1 = z by ring, abs_of_nonneg hz0]
    rw [h1, h2, hpj, hIX, hIY]
    simp_rw [hbias, ← Finset.sum_mul, (ProbDist.map _ _).sum_one, one_mul]
    exact ⟨trivial, trivial⟩
  have hIX := (hpost_bias (fun f => f 1) (4 / 5) (by norm_num) (by norm_num) hP_b1_marg1).1
  exact ⟨hIX, by rw [h0, hIX], fun proj r hr0 hr1 hm => (hpost_bias proj r hr0 hr1 hm).2⟩

private lemma hP_b1_HX1 : sourceHX P_b1 = 1 := by
  unfold sourceHX
  have hPfst : P_b1.fst = ProbDist.uniform (α := Bool) := by
    apply ProbDist.ext_pmf; funext x; dsimp only [P_b1, jointOfChannel]
    change ∑ y : ∀ j : Fin 3, Y_b1 j, (ProbDist.uniform (α := Bool)).pmf x * (W_b1 x).pmf y = _
    rw [← Finset.mul_sum, (W_b1 x).sum_one, mul_one]
  rw [hPfst]; unfold shannonEntropy ProbDist.uniform
  simp only [Fintype.card_bool, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold negPLogP log2
  rw [if_neg (by norm_num : ¬ ((1 : ℝ) / 2 ≤ 0)), Real.log_div (by norm_num) (by norm_num), Real.log_one]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring

set_option maxHeartbeats 600000 in
private lemma hP_b1_ach {z34 z45 : ℝ}
    (hz34 : z34 ∈ Set.Ioo (0 : ℝ) 1) (hz45 : z45 ∈ Set.Ioo (0 : ℝ) 1) (hz_lt : z34 < z45)
    (hmax34 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z34 → Jfunc ((3 / 4) * z) - (1 / 2) * Jfunc z < Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34)
    (hmax45 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z45 → Jfunc ((4 / 5) * z) - (1 / 2) * Jfunc z < Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45) :
    ∃ v ∈ Rm P_b1 2,
      c0_b1 + (Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45) + (Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34) ≤ dot w_b1 v := by
  classical
  let d34 : ℝ := Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34
  let d45 : ℝ := Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45
  have hz_ratio_0 : 0 ≤ z34 / z45 := div_nonneg hz34.1.le hz45.1.le
  have hz_ratio_1 : z34 / z45 ≤ 1 := (div_le_one hz45.1).mpr hz_lt.le
  let Q2 : Channel Bool Bool := bscChannel z45 hz45.1.le hz45.2.le
  let Q12 : Channel Bool Bool := bscChannel (z34 / z45) hz_ratio_0 hz_ratio_1
  let joint2 : ProbDist ((Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) :=
    { pmf := fun t => P_b1.pmf (t.2.1, t.2.2) * (Q2 t.2.1).pmf (t.1 1) * (Q12 (t.1 1)).pmf (t.1 0)
      nonneg := fun t => mul_nonneg (mul_nonneg (P_b1.nonneg _) ((Q2 _).nonneg _)) ((Q12 _).nonneg _)
      sum_one := by
        let e : ((Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) ≃ ((Bool × (∀ j : Fin 3, Y_b1 j)) × Bool × Bool) :=
          { toFun := fun t => ((t.2.1, t.2.2), t.1 1, t.1 0)
            invFun := fun p => (fun i => if i = 0 then p.2.2 else p.2.1, p.1.1, p.1.2)
            left_inv := fun ⟨u, x, y⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
            right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
        rw [Fintype.sum_equiv e (fun a => P_b1.pmf (a.2.1, a.2.2) * (Q2 a.2.1).pmf (a.1 1) * (Q12 (a.1 1)).pmf (a.1 0))
          (fun p => P_b1.pmf p.1 * (Q2 p.1.1).pmf p.2.1 * (Q12 p.2.1).pmf p.2.2) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        have hinner : ∀ xy : Bool × (∀ j : Fin 3, Y_b1 j),
            ∑ u21 : Bool × Bool, P_b1.pmf xy * (Q2 xy.1).pmf u21.1 * (Q12 u21.1).pmf u21.2 = P_b1.pmf xy := fun xy => by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.mul_sum, (Q12 _).sum_one, mul_one, ← Finset.mul_sum, (Q2 _).sum_one, mul_one]
        simp_rw [hinner]; exact P_b1.sum_one }
  let Q12_pair : Channel Bool (Fin 2 → Bool) := fun x =>
    { pmf := fun u => (Q2 x).pmf (u 1) * (Q12 (u 1)).pmf (u 0)
      nonneg := fun u => mul_nonneg ((Q2 x).nonneg _) ((Q12 _).nonneg _)
      sum_one := by
        let e : (Fin 2 → Bool) ≃ Bool × Bool :=
          { toFun := fun u => (u 1, u 0), invFun := fun p i => if i = 0 then p.2 else p.1
            left_inv := fun u => funext fun i => by fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ => rfl }
        rw [Fintype.sum_equiv e (fun a => (Q2 x).pmf (a 1) * (Q12 (a 1)).pmf (a 0))
          (fun p => (Q2 x).pmf p.1 * (Q12 p.1).pmf p.2) (fun _ => rfl)]
        rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (Q12 _).sum_one, mul_one]; exact (Q2 x).sum_one }
  have hjoint2_eq : joint2 = coupleAux P_b1 Q12_pair := by
    apply ProbDist.ext_pmf; funext ⟨u, x, y⟩; dsimp only [joint2, coupleAux, Q12_pair]; ring
  let C2 : NestedChain P_b1 2 :=
    { U := fun _ => Bool, instFin := fun _ => inferInstance, joint := joint2
      margXY := by rw [hjoint2_eq]; exact coupleAux_marg P_b1 Q12_pair
      markovY := by
        have hmap : joint2.map (fun t => (t.1, t.2.1, t.2.2)) = joint2 := by
          apply ProbDist.ext_pmf; funext t; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single t]
          · simp
          · intro t' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmap, hjoint2_eq]; exact coupleAux_isMarkovChain P_b1 Q12_pair
      markovStep := by
        intro s; fin_cases s
        · unfold IsMarkovChain
          rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          haveI : Unique (∀ k : {k : Fin 2 // k.1 < 0}, Bool) :=
            ⟨⟨fun k => absurd k.2 (Nat.not_lt_zero _)⟩, fun f => funext fun k => absurd k.2 (Nat.not_lt_zero _)⟩
          have h0 : ∀ {β : Type} [Fintype β] (R : ProbDist ((∀ k : {k : Fin 2 // k.1 < 0}, Bool) × β)), condEntropy R = 0 := by
            intro β _ R; apply le_antisymm _ (condEntropy_nonneg _)
            calc condEntropy R ≤ shannonEntropy R.fst := condEntropy_le_shannonEntropy R
              _ ≤ log2 (Fintype.card (∀ k : {k : Fin 2 // k.1 < 0}, Bool) : ℝ) := shannonEntropy_le_log2_card _
              _ = 0 := by rw [Fintype.card_unique]; simp [log2]
          rw [h0, h0, sub_zero]
        · unfold IsMarkovChain
          rw [InfoTheory.Bridge.map_comp_eq]
          let e0 : (∀ k : {k : Fin 2 // k.1 < 1}, Bool) ≃ Bool :=
            { toFun := fun f => f ⟨0, by decide⟩, invFun := fun b _ => b
              left_inv := fun f => funext fun ⟨k, hk⟩ => by
                fin_cases k
                · rfl
                · exact absurd hk (by decide)
              right_inv := fun _ => rfl }
          let e2 : ((∀ k : {k : Fin 2 // 1 < k.1}, Bool) × Bool) ≃ Bool :=
            { toFun := fun p => p.2, invFun := fun x => (fun k => absurd k.2 (by omega), x)
              left_inv := fun ⟨g, x⟩ => Prod.ext (funext fun ⟨k, hk⟩ => absurd hk (by omega)) rfl
              right_inv := fun _ => rfl }
          have hmc : condMutualInfo (joint2.map (fun t => (t.1 0, t.2.1, t.1 1))) = 0 := by
            let Pux : ProbDist (Bool × (∀ _ : Fin 1, Bool)) := joint2.map (fun t => (t.1 1, fun _ => t.2.1))
            have hcp : (coupleAux Pux Q12).map (fun t => (t.1, t.2.2 0, t.2.1)) =
                joint2.map (fun t => (t.1 0, t.2.1, t.1 1)) := by
              apply ProbDist.ext_pmf; funext ⟨u0, x, u1⟩
              dsimp only [ProbDist.map, coupleAux, Pux, joint2]
              have hPx : ∑ y : ∀ j : Fin 3, Y_b1 j, P_b1.pmf (x, y) = 1 / 2 := by
                change P_b1.fst.pmf x = 1 / 2
                dsimp only [P_b1, jointOfChannel]
                change ∑ y : ∀ j : Fin 3, Y_b1 j, (ProbDist.uniform (α := Bool)).pmf x * (W_b1 x).pmf y = 1 / 2
                rw [← Finset.mul_sum, (W_b1 x).sum_one, mul_one]; simp [ProbDist.uniform]
              have hLHS : ∑ t : Bool × Bool × (Fin 1 → Bool),
                  (if (t.1, t.2.2 0, t.2.1) = (u0, x, u1) then
                    (∑ w : (Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j),
                      if (w.1 1, fun _ : Fin 1 => w.2.1) = (t.2.1, t.2.2) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0) *
                    (Q12 t.2.1).pmf t.1 else 0) =
                  (1 / 2 : ℝ) * (Q2 x).pmf u1 * (Q12 u1).pmf u0 := by
                rw [Fintype.sum_prod_type, Finset.sum_eq_single u0]
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single u1]
                  · let e1 : (Fin 1 → Bool) ≃ Bool :=
                      { toFun := fun f => f 0, invFun := fun b _ => b
                        left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
                    rw [Fintype.sum_equiv e1 _ (fun b => if (u0, b, u1) = (u0, x, u1) then
                      (∑ w : (Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j),
                        if (w.1 1, fun _ : Fin 1 => w.2.1) = (u1, fun _ => b) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0) *
                      (Q12 u1).pmf u0 else 0) (fun f => by
                        have hf : (fun _ : Fin 1 => f 0) = f := funext fun i => by fin_cases i; rfl
                        simp only [e1, Equiv.coe_fn_mk, hf])]
                    rw [Finset.sum_eq_single x]
                    · simp only [↓reduceIte]
                      refine congrArg (· * (Q12 u1).pmf u0) ?_
                      let eW : ((Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) ≃ ((Bool × Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) :=
                        { toFun := fun w => ((w.1 0, w.1 1), w.2.1, w.2.2)
                          invFun := fun p => (fun i => if i = 0 then p.1.1 else p.1.2, p.2.1, p.2.2)
                          left_inv := fun ⟨u, x', y'⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
                          right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
                      rw [Fintype.sum_equiv eW
                        (fun w => if (w.1 1, fun _ : Fin 1 => w.2.1) = (u1, fun _ => x) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0)
                        (fun p => if p.1.2 = u1 ∧ p.2.1 = x then P_b1.pmf p.2 * (Q2 p.2.1).pmf p.1.2 * (Q12 p.1.2).pmf p.1.1 else 0)]
                      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
                        rw [Finset.sum_eq_single u1]
                        · have hinner : ∀ u0' : Bool, ∑ xy : Bool × (∀ j : Fin 3, Y_b1 j),
                              (if u1 = u1 ∧ xy.1 = x then P_b1.pmf xy * (Q2 xy.1).pmf u1 * (Q12 u1).pmf u0' else 0) =
                              (1 / 2 : ℝ) * (Q2 x).pmf u1 * (Q12 u1).pmf u0' := fun u0' => by
                            rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                            · simp only [and_self, ↓reduceIte, ← Finset.sum_mul]; rw [hPx]
                            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                            · intro h; exact absurd (Finset.mem_univ _) h
                          rw [Finset.sum_congr rfl fun u0' _ => hinner u0', ← Finset.mul_sum, (Q12 u1).sum_one, mul_one]
                        · intro u1' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                        · intro h; exact absurd (Finset.mem_univ _) h
                      · intro w
                        have hiff : ((w.1 1, fun _ : Fin 1 => w.2.1) = (u1, fun _ => x)) ↔ (w.1 1 = u1 ∧ w.2.1 = x) := by
                          constructor
                          · intro h; exact ⟨(Prod.mk.inj h).1, congrFun (Prod.mk.inj h).2 0⟩
                          · rintro ⟨h1, h2⟩; exact Prod.ext h1 (funext fun _ => h2)
                        simp only [eW, Equiv.coe_fn_mk]
                        by_cases h : (w.1 1, fun _ : Fin 1 => w.2.1) = (u1, fun _ => x)
                        · rw [if_pos h, if_pos (hiff.mp h)]
                        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
                    · intro b _ hb; simp [hb]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro u1' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro u0' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hRHS : ∑ w : (Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j),
                  (if (w.1 0, w.2.1, w.1 1) = (u0, x, u1) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0) =
                  (1 / 2 : ℝ) * (Q2 x).pmf u1 * (Q12 u1).pmf u0 := by
                let eW : ((Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) ≃ ((Bool × Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) :=
                  { toFun := fun w => ((w.1 0, w.1 1), w.2.1, w.2.2)
                    invFun := fun p => (fun i => if i = 0 then p.1.1 else p.1.2, p.2.1, p.2.2)
                    left_inv := fun ⟨u, x', y'⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
                    right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
                rw [Fintype.sum_equiv eW
                  (fun w => if (w.1 0, w.2.1, w.1 1) = (u0, x, u1) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0)
                  (fun p => if (p.1.1, p.2.1, p.1.2) = (u0, x, u1) then P_b1.pmf p.2 * (Q2 p.2.1).pmf p.1.2 * (Q12 p.1.2).pmf p.1.1 else 0) (fun _ => rfl)]
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u0]
                · rw [Finset.sum_eq_single u1]
                  · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                    · simp only [↓reduceIte, ← Finset.sum_mul]; rw [hPx]
                    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro u1' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro u0' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              trans (1 / 2 : ℝ) * (Q2 x).pmf u1 * (Q12 u1).pmf u0
              · trans (∑ t : Bool × Bool × (Fin 1 → Bool),
                  if (t.1, t.2.2 0, t.2.1) = (u0, x, u1) then
                    (∑ w : (Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j),
                      if (w.1 1, fun _ : Fin 1 => w.2.1) = (t.2.1, t.2.2) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0) *
                    (Q12 t.2.1).pmf t.1 else 0)
                · refine Finset.sum_congr rfl fun a _ => ?_
                  by_cases h : (a.1, a.2.2 0, a.2.1) = (u0, x, u1)
                  · rw [if_pos h, if_pos h]
                    have hsum : Pux.pmf (a.2.1, a.2.2) = ∑ w : (Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j),
                        if (w.1 1, fun _ : Fin 1 => w.2.1) = (a.2.1, a.2.2) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0 := by
                      dsimp only [Pux, ProbDist.map, joint2]
                      refine Finset.sum_congr rfl fun w _ => ?_
                      by_cases hw : (w.1 1, fun _ : Fin 1 => w.2.1) = (a.2.1, a.2.2)
                      · rw [if_pos hw, if_pos hw]
                      · rw [if_neg hw, if_neg hw]
                    exact congrArg (· * (Q12 a.2.1).pmf a.1) hsum
                  · simp only [h, ↓reduceIte]
                · exact hLHS
              · symm
                trans (∑ w : (Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j),
                  if (w.1 0, w.2.1, w.1 1) = (u0, x, u1) then P_b1.pmf (w.2.1, w.2.2) * (Q2 w.2.1).pmf (w.1 1) * (Q12 (w.1 1)).pmf (w.1 0) else 0)
                · refine Finset.sum_congr rfl fun w _ => by by_cases h : (w.1 0, w.2.1, w.1 1) = (u0, x, u1) <;> simp [h]
                · exact hRHS
            have hm := coupleAux_isMarkovChain Pux Q12
            unfold IsMarkovChain at hm
            rw [← hcp]
            apply le_antisymm _ (InfoTheory.Bridge.condMutualInfo_nonneg _)
            have hle := condMutualInfo_map_snd_le'
              ((coupleAux Pux Q12).map (fun t => (t.1, t.2.2, t.2.1))) (fun f => f 0)
            rw [InfoTheory.Bridge.map_comp_eq] at hle
            dsimp only [Function.comp_def] at hle
            linarith
          rw [← hmc, condMutualInfo_eq_condEntropy_sub',
            condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have ha := condEntropy_map_prodCongr (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) e0 (Equiv.refl Bool)
          have hb := condEntropy_map_prodCongr (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))))
            e0 (Equiv.prodCongr e2 (Equiv.refl Bool))
          rw [InfoTheory.Bridge.map_comp_eq] at ha hb
          dsimp only [Function.comp_def, e0, e2] at ha hb ⊢
          have h1eq : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
          simp only [h1eq]
          rw [← ha, ← hb]; rfl }
  have hQ1_comp : compChannel Q2 Q12 = bscChannel z34 hz34.1.le hz34.2.le := by
    funext x; apply ProbDist.ext_pmf; funext u
    dsimp only [compChannel, pushforward, ProbDist.snd, jointOfChannel, Q2, Q12, bscChannel, bscProbChannel]
    rw [Fintype.sum_bool]
    have hne : z45 ≠ 0 := hz45.1.ne'
    cases x <;> cases u <;> simp <;> field_simp [hne] <;> ring
  let c2 : Fin 4 → ℝ := ![0, (1 / 2) * Jfunc z34, (1 / 2) * Jfunc z45, 1 / 2]
  have hJ_inc : MonotoneOn Jfunc (Set.Icc (0 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) Jfunc_continuous.continuousOn
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (Jfunc_hasDerivAt (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        rw [(Jfunc_hasDerivAt (by linarith [hx.1]) hx.2).deriv]
        exact div_nonneg (myAtanh_pos hx.1 hx.2).le (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
  have hJ_mono : Jfunc z34 ≤ Jfunc z45 ∧ Jfunc z45 ≤ 1 := by
    have hJ1 : Jfunc 1 = 1 := by unfold Jfunc binaryEntropy negPLogP log2; norm_num
    exact ⟨hJ_inc ⟨hz34.1.le, hz34.2.le⟩ ⟨hz45.1.le, hz45.2.le⟩ hz_lt.le,
      by rw [← hJ1]; exact hJ_inc ⟨hz45.1.le, hz45.2.le⟩ ⟨zero_le_one, le_rfl⟩ hz45.2.le⟩
  have hJ_nn : 0 ≤ Jfunc z34 := by
    have h0 : Jfunc 0 = 0 := by
      unfold Jfunc binaryEntropy negPLogP log2
      rw [if_neg (by norm_num), if_neg (by norm_num)]
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
      rw [show (1 : ℝ) - (1 + 0) / 2 = 1 / 2 by norm_num,
        show ((1 : ℝ) + 0) / 2 = 1 / 2 by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_one]
      field_simp [hlog2_ne]; ring
    rw [← h0]; exact hJ_inc ⟨le_rfl, zero_le_one⟩ ⟨hz34.1.le, hz34.2.le⟩ hz34.1.le
  have hC2_U1 : joint2.map (fun t => (t.1 0, t.2.1, t.2.2)) = coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le) := by
    rw [← hQ1_comp]
    apply ProbDist.ext_pmf; funext ⟨u0, x, y⟩
    dsimp only [ProbDist.map, joint2, coupleAux, compChannel, pushforward, ProbDist.snd, jointOfChannel]
    let eW : ((Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) ≃ ((Bool × Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) :=
      { toFun := fun w => ((w.1 0, w.1 1), w.2.1, w.2.2)
        invFun := fun p => (fun i => if i = 0 then p.1.1 else p.1.2, p.2.1, p.2.2)
        left_inv := fun ⟨u, x', y'⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
        right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
    rw [Fintype.sum_equiv eW _
      (fun p => if (p.1.1, p.2.1, p.2.2) = (u0, x, y) then P_b1.pmf (p.2.1, p.2.2) * (Q2 p.2.1).pmf p.1.2 * (Q12 p.1.2).pmf p.1.1 else 0) (fun _ => by dsimp only [eW, Equiv.coe_fn_mk]; split_ifs <;> rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single u0]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u1 _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp [mul_assoc]
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u0' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC2_U2 : joint2.map (fun t => (t.1 1, t.2.1, t.2.2)) = coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le) := by
    apply ProbDist.ext_pmf; funext ⟨u1, x, y⟩
    dsimp only [ProbDist.map, joint2, coupleAux, Q2]
    let eW : ((Fin 2 → Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) ≃ ((Bool × Bool) × Bool × (∀ j : Fin 3, Y_b1 j)) :=
      { toFun := fun w => ((w.1 0, w.1 1), w.2.1, w.2.2)
        invFun := fun p => (fun i => if i = 0 then p.1.1 else p.1.2, p.2.1, p.2.2)
        left_inv := fun ⟨u, x', y'⟩ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl
        right_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl }
    rw [Fintype.sum_equiv eW _
      (fun p => if (p.1.2, p.2.1, p.2.2) = (u1, x, y) then P_b1.pmf (p.2.1, p.2.2) * (bscChannel z45 hz45.1.le hz45.2.le p.2.1).pmf p.1.2 * (Q12 p.1.2).pmf p.1.1 else 0) (fun _ => by dsimp only [eW, Equiv.coe_fn_mk]; split_ifs <;> rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single u1]
    · have hinner : ∀ u0 : Bool, ∑ xy : Bool × (∀ j : Fin 3, Y_b1 j),
          (if (u1, xy.1, xy.2) = (u1, x, y) then P_b1.pmf xy * (bscChannel z45 hz45.1.le hz45.2.le xy.1).pmf u1 * (Q12 u1).pmf u0 else 0) =
          P_b1.pmf (x, y) * (bscChannel z45 hz45.1.le hz45.2.le x).pmf u1 * (Q12 u1).pmf u0 := fun u0 => by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner, ← Finset.mul_sum, (Q12 u1).sum_one, mul_one]
    · intro u1' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hC2_feas : C2.FeasibleCosts c2 := by
    have hI1 := (hP_b1_J_bsc_sym hmax34 hmax45 z34 hz34.1.le hz34.2.le).1
    have hI2 := (hP_b1_J_bsc_sym hmax34 hmax45 z45 hz45.1.le hz45.2.le).1
    have hstep_eq : ∀ s : Fin 3, C2.stageStepInfo s =
        condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal s.castSucc t))) -
        condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal s.succ t))) := by
      intro s
      unfold NestedChain.stageStepInfo
      rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      congr 1
      fin_cases s
      · change condEntropy (C2.joint.map (fun t => (t.2.1, (C2.stageVal 1 t, C2.stageVal 0 t)))) =
          condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 1 t)))
        let eU : C2.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.1, (C2.stageVal 1 t, C2.stageVal 0 t))))
          (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _) eU).trans (Equiv.prodPUnit _))
        rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]; rfl
      · change condEntropy (C2.joint.map (fun t => (t.2.1, (C2.stageVal 2 t, C2.stageVal 1 t)))) =
          condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 2 t)))
        have hm1 := C2.markovStep 1
        unfold IsMarkovChain at hm1
        rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub',
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hm1
        dsimp only [Function.comp_def] at hm1
        let e0 : (∀ k : {k : Fin 2 // k.1 < 1}, C2.U k.1) ≃ C2.stageType 1 :=
          { toFun := fun f => Equiv.cast (by unfold NestedChain.stageType C2; simp) (f ⟨0, by decide⟩)
            invFun := fun u _ => (Equiv.cast (by unfold NestedChain.stageType C2; simp)).symm u
            left_inv := fun f => funext fun ⟨k, hk⟩ => by
              fin_cases k
              · exact (Equiv.cast _).symm_apply_apply _
              · exact absurd hk (by decide)
            right_inv := fun u => (Equiv.cast _).apply_symm_apply u }
        let e1 : C2.U 1 ≃ C2.stageType 2 := Equiv.cast (by unfold NestedChain.stageType C2; simp)
        let e2 : ((∀ k : {k : Fin 2 // 1 < k.1}, C2.U k.1) × Bool) ≃ Bool :=
          { toFun := fun p => p.2
            invFun := fun x => (fun k => False.elim (Nat.not_lt.mpr (Nat.le_of_lt_succ k.1.2) k.2), x)
            left_inv := fun p => Prod.ext (funext fun k => False.elim (Nat.not_lt.mpr (Nat.le_of_lt_succ k.1.2) k.2)) rfl
            right_inv := fun _ => rfl }
        have ha := condEntropy_map_prodCongr (C2.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))) e2 e1
        have hb := condEntropy_map_prodCongr (C2.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))))
          e2 ((Equiv.prodCongr e0 e1).trans (Equiv.prodComm _ _))
        rw [InfoTheory.Bridge.map_comp_eq] at ha hb
        have ha' : condEntropy (C2.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))) =
            condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 2 t))) := by
          rw [← ha]; rfl
        have hb' : condEntropy (C2.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1)))) =
            condEntropy (C2.joint.map (fun t => (t.2.1, (C2.stageVal 2 t, C2.stageVal 1 t)))) := by
          rw [← hb]; rfl
        have hm1' : condEntropy (C2.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1))) -
            condEntropy (C2.joint.map (fun t => (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1)))) = 0 := hm1
        rw [ha', hb'] at hm1'; linarith
      · change condEntropy (C2.joint.map (fun t => (t.2.1, (C2.stageVal 3 t, C2.stageVal 2 t)))) =
          condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 3 t)))
        have hX3 : condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 3 t))) = 0 := by
          apply le_antisymm _ (condEntropy_nonneg _)
          let eX : C2.stageType 3 → Bool := fun x => (show C2.stageType 3 = Bool by unfold NestedChain.stageType; simp) ▸ x
          unfold condEntropy
          have hs := InfoTheory.Bridge.shannonEntropy_map_injective (C2.joint.map (fun t => C2.stageVal 3 t))
            (f := fun u => (eX u, u)) (fun _ _ h => (Prod.mk.inj h).2)
          rw [InfoTheory.Bridge.map_comp_eq] at hs
          have hfun : (fun u => (eX u, u)) ∘ (fun t => C2.stageVal 3 t) = (fun t => (t.2.1, C2.stageVal 3 t)) := by
            funext t; refine Prod.ext ?_ rfl; dsimp only [eX, NestedChain.stageVal]; rfl
          rw [hfun] at hs
          have hsd : (C2.joint.map (fun t => (t.2.1, C2.stageVal 3 t))).snd = C2.joint.map (fun t => C2.stageVal 3 t) := by
            rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hs, hsd, sub_self]
        apply le_antisymm
        · have hle := InfoTheory.Bridge.condEntropy_le_map_right
            (C2.joint.map (fun t => (t.2.1, (C2.stageVal 3 t, C2.stageVal 2 t)))) Prod.fst
          rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
        · rw [hX3]; exact condEntropy_nonneg _
    have hHX_0 : condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 0 t))) = 1 := by
      let eU : C2.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.1, C2.stageVal 0 t))) (Equiv.refl _) eU
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      rw [← h]
      change shannonEntropy (C2.joint.map (fun t => t.2.1)) = 1
      have hm : C2.joint.map (fun t => t.2.1) = P_b1.fst := by
        rw [fst_eq_map]; trans (C2.joint.map Prod.snd).map Prod.fst
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [C2.margXY]
      rw [hm]; exact hP_b1_HX1
    have hHX_1 : condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 1 t))) = 1 - Jfunc z34 := by
      let eB : C2.stageType 1 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType C2; simp)
      have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.1, C2.stageVal 1 t))) (Equiv.refl _) eB
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      have hm : C2.joint.map ((fun p => ((Equiv.refl Bool) p.1, eB p.2)) ∘ fun t => (t.2.1, C2.stageVal 1 t)) =
          (coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.1, t.1)) := by
        rw [← hC2_U1, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm]
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI1
      have hsw : ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.1, t.2.1))).map Prod.swap =
          (coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.1, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.1, t.1))).fst = P_b1.fst := by
        rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        trans ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map Prod.snd).map Prod.fst
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [coupleAux_marg]
      rw [hsw, hfst] at hI1; change sourceHX P_b1 - _ = _ at hI1; linarith [hP_b1_HX1]
    have hHX_2 : condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 2 t))) = 1 - Jfunc z45 := by
      let eB : C2.stageType 2 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType C2; simp)
      have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.1, C2.stageVal 2 t))) (Equiv.refl _) eB
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      have hm : C2.joint.map ((fun p => ((Equiv.refl Bool) p.1, eB p.2)) ∘ fun t => (t.2.1, C2.stageVal 2 t)) =
          (coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.1, t.1)) := by
        rw [← hC2_U2, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm]
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI2
      have hsw : ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.1, t.2.1))).map Prod.swap =
          (coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.1, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.1, t.1))).fst = P_b1.fst := by
        rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        trans ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map Prod.snd).map Prod.fst
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [coupleAux_marg]
      rw [hsw, hfst] at hI2; change sourceHX P_b1 - _ = _ at hI2; linarith [hP_b1_HX1]
    have hHX_3 : condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 3 t))) = 0 := by
      apply le_antisymm _ (condEntropy_nonneg _)
      let eX : C2.stageType 3 → Bool := fun x => (show C2.stageType 3 = Bool by unfold NestedChain.stageType; simp) ▸ x
      unfold condEntropy
      have hs := InfoTheory.Bridge.shannonEntropy_map_injective (C2.joint.map (fun t => C2.stageVal 3 t))
        (f := fun u => (eX u, u)) (fun a b h => (Prod.mk.inj h).2)
      rw [InfoTheory.Bridge.map_comp_eq] at hs
      have hfun : (fun u => (eX u, u)) ∘ (fun t => C2.stageVal 3 t) = (fun t => (t.2.1, C2.stageVal 3 t)) := by
        funext t; refine Prod.ext ?_ rfl; dsimp only [eX, NestedChain.stageVal]; rfl
      rw [hfun] at hs
      have hsd : (C2.joint.map (fun t => (t.2.1, C2.stageVal 3 t))).snd = C2.joint.map (fun t => C2.stageVal 3 t) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hs, hsd, sub_self]
    refine ⟨rfl, fun s => ?_⟩
    rw [hstep_eq s]
    fin_cases s
    · change 0 ≤ c2 1 - c2 0 ∧ c2 1 - c2 0 ≤ condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 0 t))) -
        condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 1 t)))
      rw [hHX_0, hHX_1]; simp only [c2, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, sub_zero]
      constructor <;> linarith
    · change 0 ≤ c2 2 - c2 1 ∧ c2 2 - c2 1 ≤ condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 1 t))) -
        condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 2 t)))
      rw [hHX_1, hHX_2]; simp only [c2, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      constructor <;> linarith
    · change 0 ≤ c2 3 - c2 2 ∧ c2 3 - c2 2 ≤ condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 2 t))) -
        condEntropy (C2.joint.map (fun t => (t.2.1, C2.stageVal 3 t)))
      rw [hHX_2, hHX_3]; simp only [c2, Matrix.cons_val_three, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons]
      constructor <;> linarith
  have hC2_ge : c0_b1 + d45 + d34 ≤ dot w_b1 (C2.tuple c2) := by
    have hY0 : C2.tuple c2 1 = sourceHY P_b1 0 := by
      change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
        condEntropy (C2.joint.map (fun t => (t.2.2 0, C2.stageVal s t))) + c2 s) = sourceHY P_b1 0
      have hall : ∀ s : Fin 4, condEntropy (C2.joint.map (fun t => (t.2.2 0, C2.stageVal s t))) + c2 s = sourceHY P_b1 0 := by
        intro s; fin_cases s
        · change condEntropy (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 0 t))) + c2 0 = sourceHY P_b1 0
          let eU : C2.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
          have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 0 t))) (Equiv.refl _) eU
          rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
          rw [← h]
          change shannonEntropy (C2.joint.map (fun t => t.2.2 0)) + c2 0 = sourceHY P_b1 0
          have hm : C2.joint.map (fun t => t.2.2 0) = P_b1.map (fun t => t.2 0) := by
            trans (C2.joint.map Prod.snd).map (fun t => t.2 0)
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [C2.margXY]
          rw [hm]; simp [c2, sourceHY]
        · change condEntropy (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 1 t))) + c2 1 = sourceHY P_b1 0
          let eB : C2.stageType 1 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType C2; simp)
          have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 1 t))) (Equiv.refl _) eB
          rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
          have hm : C2.joint.map ((fun p => ((Equiv.refl _) p.1, eB p.2)) ∘ fun t => (t.2.2 0, C2.stageVal 1 t)) =
              (coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.2 0, t.1)) := by
            rw [← hC2_U1, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hm]
          have hI := (hP_b1_J_bsc_sym hmax34 hmax45 z34 hz34.1.le hz34.2.le).2.1
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI
          have hsw : ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.1, t.2.2 0))).map Prod.swap =
              (coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.2 0, t.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hfst : ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.2 0, t.1))).fst = P_b1.map (fun t => t.2 0) := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            trans ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map Prod.snd).map (fun t => t.2 0)
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [coupleAux_marg]
          rw [hsw, hfst] at hI; change sourceHY P_b1 0 - _ = _ at hI; simp [c2]; linarith
        · change condEntropy (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 2 t))) + c2 2 = sourceHY P_b1 0
          let eB : C2.stageType 2 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType C2; simp)
          have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 2 t))) (Equiv.refl _) eB
          rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
          have hm : C2.joint.map ((fun p => ((Equiv.refl _) p.1, eB p.2)) ∘ fun t => (t.2.2 0, C2.stageVal 2 t)) =
              (coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.2 0, t.1)) := by
            rw [← hC2_U2, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hm]
          have hI := (hP_b1_J_bsc_sym hmax34 hmax45 z45 hz45.1.le hz45.2.le).2.1
          rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI
          have hsw : ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.1, t.2.2 0))).map Prod.swap =
              (coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.2 0, t.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hfst : ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.2 0, t.1))).fst = P_b1.map (fun t => t.2 0) := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
            trans ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map Prod.snd).map (fun t => t.2 0)
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [coupleAux_marg]
          rw [hsw, hfst] at hI; change sourceHY P_b1 0 - _ = _ at hI; simp [c2]; linarith
        · change condEntropy (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 3 t))) + c2 3 = sourceHY P_b1 0
          let eX : C2.stageType 3 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType; simp)
          have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.2 0, C2.stageVal 3 t))) (Equiv.refl _) eX
          rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
          have hm : C2.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 0, C2.stageVal 3 t)) =
              P_b1.map (fun t => (t.2 0, t.1)) := by
            trans (C2.joint.map Prod.snd).map (fun t => (t.2 0, t.1))
            · rw [InfoTheory.Bridge.map_comp_eq]; rfl
            · rw [C2.margXY]
          rw [hm]
          have hI1 := (hP_b1_J_bsc_sym hmax34 hmax45 1 zero_le_one le_rfl).2.1
          have hJ1 : Jfunc 1 = 1 := by unfold Jfunc binaryEntropy negPLogP log2; norm_num
          have hcp : (coupleAux P_b1 (bscChannel 1 zero_le_one le_rfl)).map (fun t => (t.1, t.2.2 0)) = P_b1.map (fun t => (t.1, t.2 0)) := by
            apply ProbDist.ext_pmf; funext ⟨x, y0⟩
            dsimp only [ProbDist.map, coupleAux, bscChannel, bscProbChannel]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · simp only [↓reduceIte, sub_self, zero_div, sub_zero, mul_one]
                rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
                · refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys 0 = y0 <;> simp [h]
                · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne, Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hcp, hJ1, mul_one, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI1
          have hsw : (P_b1.map (fun t => (t.1, t.2 0))).map Prod.swap = P_b1.map (fun t => (t.2 0, t.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hfst : (P_b1.map (fun t => (t.2 0, t.1))).fst = P_b1.map (fun t => t.2 0) := by
            rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hsw, hfst] at hI1; change sourceHY P_b1 0 - _ = _ at hI1; simp [c2]; linarith
      apply le_antisymm
      · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 4))) (le_of_eq (hall 0))
      · rw [Finset.le_inf'_iff]; intro s _; exact le_of_eq (hall s).symm
    have hY1 : C2.tuple c2 2 ≤ sourceHY P_b1 1 - d45 := by
      change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
        condEntropy (C2.joint.map (fun t => (t.2.2 1, C2.stageVal s t))) + c2 s) ≤ _
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ (2 : Fin 4))) (le_of_eq ?_)
      let eB : C2.stageType 2 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType C2; simp)
      have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.2 1, C2.stageVal 2 t))) (Equiv.refl _) eB
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      have hm : C2.joint.map ((fun p => ((Equiv.refl _) p.1, eB p.2)) ∘ fun t => (t.2.2 1, C2.stageVal 2 t)) =
          (coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.2 1, t.1)) := by
        rw [← hC2_U2, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm]
      have hI := (hP_b1_J_bsc_sym hmax34 hmax45 z45 hz45.1.le hz45.2.le).2.2 (fun f => f 1) (4 / 5) (by norm_num) (by norm_num) hP_b1_marg1
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI
      have hsw : ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.1, (t.2.2 1 : Bool)))).map Prod.swap =
          (coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => ((t.2.2 1 : Bool), t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => ((t.2.2 1 : Bool), t.1))).fst = P_b1.map (fun t => (t.2 1 : Bool)) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have h := congrArg (fun d => d.map (fun t : Bool × (∀ j, Y_b1 j) => (t.2 1 : Bool)))
          (coupleAux_marg P_b1 (bscChannel z45 hz45.1.le hz45.2.le))
        rw [InfoTheory.Bridge.map_comp_eq] at h; exact h
      rw [hsw, hfst] at hI; change sourceHY P_b1 1 - condEntropy ((coupleAux P_b1 (bscChannel z45 hz45.1.le hz45.2.le)).map (fun t => (t.2.2 1, t.1))) = _ at hI
      simp only [c2, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, d45]
      linarith
    have hY2 : C2.tuple c2 3 ≤ sourceHY P_b1 2 - d34 := by
      change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 4 =>
        condEntropy (C2.joint.map (fun t => (t.2.2 2, C2.stageVal s t))) + c2 s) ≤ _
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 4))) (le_of_eq ?_)
      let eB : C2.stageType 1 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType C2; simp)
      have h := condEntropy_map_prodCongr (C2.joint.map (fun t => (t.2.2 2, C2.stageVal 1 t))) (Equiv.refl _) eB
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      have hm : C2.joint.map ((fun p => ((Equiv.refl _) p.1, eB p.2)) ∘ fun t => (t.2.2 2, C2.stageVal 1 t)) =
          (coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.2 2, t.1)) := by
        rw [← hC2_U1, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm]
      have hI := (hP_b1_J_bsc_sym hmax34 hmax45 z34 hz34.1.le hz34.2.le).2.2 (fun f => f 2) (3 / 4) (by norm_num) (by norm_num) hP_b1_marg2
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI
      have hsw : ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.1, (t.2.2 2 : Bool)))).map Prod.swap =
          (coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => ((t.2.2 2 : Bool), t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => ((t.2.2 2 : Bool), t.1))).fst = P_b1.map (fun t => (t.2 2 : Bool)) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have h := congrArg (fun d => d.map (fun t : Bool × (∀ j, Y_b1 j) => (t.2 2 : Bool)))
          (coupleAux_marg P_b1 (bscChannel z34 hz34.1.le hz34.2.le))
        rw [InfoTheory.Bridge.map_comp_eq] at h; exact h
      rw [hsw, hfst] at hI; change sourceHY P_b1 2 - condEntropy ((coupleAux P_b1 (bscChannel z34 hz34.1.le hz34.2.le)).map (fun t => (t.2.2 2, t.1))) = _ at hI
      simp only [c2, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, d34]
      linarith
    unfold dot w_b1; rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    dsimp only [c0_b1]; linarith
  exact ⟨C2.tuple c2, ⟨C2, c2, hC2_feas, rfl⟩, hC2_ge⟩

set_option maxHeartbeats 600000 in
private lemma hP_b1_gap {z34 z45 : ℝ}
    (hz34 : z34 ∈ Set.Ioo (0 : ℝ) 1) (hz45 : z45 ∈ Set.Ioo (0 : ℝ) 1) (hz_lt : z34 < z45)
    (hd34_pos : 0 < Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34)
    (hd45_pos : 0 < Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45)
    (hmax34 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z34 → Jfunc ((3 / 4) * z) - (1 / 2) * Jfunc z < Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34)
    (hmax45 : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ z45 → Jfunc ((4 / 5) * z) - (1 / 2) * Jfunc z < Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45)
    (hsup_eq : kSourceSupport P_b1 w_b1 =
      c0_b1 + (Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45) + (Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ convexHull ℝ (Rm P_b1 1), dot w_b1 v ≤ kSourceSupport P_b1 w_b1 - δ := by
  classical
  let d34 : ℝ := Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34
  let d45 : ℝ := Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45
  let M : ℝ := (z34 + z45) / 2
  have hM_gt : z34 < M := by dsimp [M]; linarith
  have hM_lt : M < z45 := by dsimp [M]; linarith
  let ψ45 : ℝ → ℝ := fun z => Jfunc ((4 / 5) * z) - (1 / 2) * Jfunc z
  let ψ34 : ℝ → ℝ := fun z => Jfunc ((3 / 4) * z) - (1 / 2) * Jfunc z
  have hψ45_cont : Continuous ψ45 := (Jfunc_continuous.comp (continuous_const.mul continuous_id)).sub (Jfunc_continuous.const_mul _)
  have hψ34_cont : Continuous ψ34 := (Jfunc_continuous.comp (continuous_const.mul continuous_id)).sub (Jfunc_continuous.const_mul _)
  obtain ⟨zL, hzL_mem, hzL_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (show (0 : ℝ) ≤ M by linarith [hz34.1])) hψ45_cont.continuousOn
  obtain ⟨zR, hzR_mem, hzR_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (show M ≤ 1 by linarith [hz45.2])) hψ34_cont.continuousOn
  have hgapL : 0 < d45 - ψ45 zL := by
    have hlt := hmax45 zL ⟨hzL_mem.1, by linarith [hzL_mem.2, hz45.2]⟩ (by linarith [hzL_mem.2])
    dsimp only [d45, ψ45]; linarith
  have hgapR : 0 < d34 - ψ34 zR := by
    have hlt := hmax34 zR ⟨by linarith [hz34.1, hzR_mem.1], hzR_mem.2⟩ (by linarith [hzR_mem.1])
    dsimp only [d34, ψ34]; linarith
  have hgap45_1 : 0 < d45 - ψ45 1 := by
    have hlt := hmax45 1 ⟨zero_le_one, le_rfl⟩ (ne_of_gt hz45.2)
    dsimp only [d45, ψ45]; linarith
  have hgap34_1 : 0 < d34 - ψ34 1 := by
    have hlt := hmax34 1 ⟨zero_le_one, le_rfl⟩ (ne_of_gt hz34.2)
    dsimp only [d34, ψ34]; linarith
  let δ : ℝ := min (min (d45 - ψ45 zL) (d34 - ψ34 zR)) (min (min d45 (d45 - ψ45 1)) (min d34 (d34 - ψ34 1)))
  have hδ_pos : 0 < δ := lt_min (lt_min hgapL hgapR) (lt_min (lt_min hd45_pos hgap45_1) (lt_min hd34_pos hgap34_1))
  have hpt_sum : ∀ z ∈ Set.Icc (0 : ℝ) 1, ψ45 z + ψ34 z ≤ d45 + d34 - δ := by
    intro z hz
    have h45_le : ψ45 z ≤ d45 := by
      by_cases heq : z = z45
      · subst heq; exact le_rfl
      · exact (hmax45 z hz heq).le
    have h34_le : ψ34 z ≤ d34 := by
      by_cases heq : z = z34
      · subst heq; exact le_rfl
      · exact (hmax34 z hz heq).le
    rcases le_total z M with h | h
    · have h1 : ψ45 z ≤ ψ45 zL := hzL_max ⟨hz.1, h⟩
      have hδ1 : δ ≤ d45 - ψ45 zL := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
    · have h1 : ψ34 z ≤ ψ34 zR := hzR_max ⟨h, hz.2⟩
      have hδ2 : δ ≤ d34 - ψ34 zR := le_trans (min_le_left _ _) (min_le_right _ _)
      linarith
  have hR1_le : ∀ v ∈ Rm P_b1 1, dot w_b1 v ≤ kSourceSupport P_b1 w_b1 - δ := by
    rintro _ ⟨C, c, _, rfl⟩
    rw [hsup_eq]
    have hmark : IsMarkovChain C.joint := by
      have hm := C.markovY
      have hmap : C.joint.map (fun t => (t.1, t.2.1, t.2.2)) = C.joint := by
        apply ProbDist.ext_pmf; funext t; dsimp only [ProbDist.map]
        rw [Finset.sum_eq_single t]
        · simp
        · intro t' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rwa [hmap] at hm
    obtain ⟨QU, hQU⟩ := exists_channel_of_markov P_b1 C.joint C.margXY hmark
    obtain ⟨s1, _, hs1⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + c s)
    obtain ⟨s2, _, hs2⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun s : Fin 3 => condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + c s)
    have hv0_le : ∀ s : Fin 3, C.tuple c 1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + c s := fun s => by
      change (Finset.univ.inf' Finset.univ_nonempty fun s' : Fin 3 =>
        condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s' t))) + c s') ≤ _
      exact Finset.inf'_le _ (Finset.mem_univ s)
    have hdot_le : dot w_b1 (C.tuple c) ≤ c0_b1 +
        ((sourceHY P_b1 1 - condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s1 t)))) -
         (sourceHY P_b1 0 - condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s1 t))))) +
        ((sourceHY P_b1 2 - condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s2 t)))) -
         (sourceHY P_b1 0 - condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s2 t))))) := by
      unfold dot w_b1; rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
      have h1 : C.tuple c 2 = condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s1 t))) + c s1 := by
        change (Finset.univ.inf' Finset.univ_nonempty fun s' : Fin 3 =>
          condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s' t))) + c s') = _
        exact hs1
      have h2 : C.tuple c 3 = condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s2 t))) + c s2 := by
        change (Finset.univ.inf' Finset.univ_nonempty fun s' : Fin 3 =>
          condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s' t))) + c s') = _
        exact hs2
      have h0a := hv0_le s1; have h0b := hv0_le s2
      dsimp only [c0_b1]; linarith
    have hstage_val : ∀ (j : Fin 3) (s : Fin 3),
        sourceHY P_b1 j - condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) =
        mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 j))) := by
      intro j s
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (C.joint.map (fun t => (C.stageVal s t, t.2.2 j))).map Prod.swap =
          C.joint.map (fun t => (t.2.2 j, C.stageVal s t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))).fst = P_b1.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        trans (C.joint.map Prod.snd).map (fun t => t.2 j)
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [C.margXY]
      rw [hsw, hfst]; rfl
    rw [hstage_val 1 s1, hstage_val 0 s1, hstage_val 2 s2, hstage_val 0 s2] at hdot_le
    have hdiff_s0 : ∀ j : Fin 3, mutualInfo (C.joint.map (fun t => (C.stageVal 0 t, t.2.2 j))) = 0 := by
      intro j; apply le_antisymm _ (InfoTheory.Bridge.mutualInfo_nonneg _)
      rw [mutualInfo_eq_shannon_sub_cond']
      haveI : Unique (C.stageType 0) := by unfold NestedChain.stageType; simp; infer_instance
      have h1 : shannonEntropy (C.joint.map (fun t => (C.stageVal 0 t, t.2.2 j))).fst = 0 := by
        apply le_antisymm _ (InfoTheory.Bridge.shannonEntropy_nonneg _)
        calc _ ≤ log2 (Fintype.card (C.stageType 0) : ℝ) := shannonEntropy_le_log2_card _
          _ = 0 := by rw [Fintype.card_unique]; simp [log2]
      linarith [condEntropy_nonneg (C.joint.map (fun t => (C.stageVal 0 t, t.2.2 j)))]
    have hdiff_s2 : ∀ (proj : (∀ j : Fin 3, Y_b1 j) → Bool) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
        (hm : P_b1.map (fun t => (t.1, proj t.2)) = jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel r hr0 hr1)),
        mutualInfo (C.joint.map (fun t => (C.stageVal 2 t, proj t.2.2))) -
        mutualInfo (C.joint.map (fun t => (C.stageVal 2 t, t.2.2 0))) = Jfunc r - (1 / 2) * Jfunc 1 := by
      intro proj r hr0 hr1 hm
      let eX : C.stageType 2 ≃ Bool := Equiv.cast (by unfold NestedChain.stageType; simp)
      have hmi_eq : ∀ {β : Type} [Fintype β] (p : (∀ j : Fin 3, Y_b1 j) → β),
          mutualInfo (C.joint.map (fun t => (C.stageVal 2 t, p t.2.2))) =
          mutualInfo ((coupleAux P_b1 (bscChannel 1 zero_le_one le_rfl)).map (fun t => (t.1, p t.2.2))) := by
        intro β _ p
        have h1 : C.joint.map (fun t => (C.stageVal 2 t, p t.2.2)) =
            (P_b1.map (fun t => (t.1, p t.2))).map (fun q => (eX.symm q.1, q.2)) := by
          trans ((C.joint.map Prod.snd).map (fun t => (t.1, p t.2))).map (fun q => (eX.symm q.1, q.2))
          · rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
          · rw [C.margXY]
        have h2 : (coupleAux P_b1 (bscChannel 1 zero_le_one le_rfl)).map (fun t => (t.1, p t.2.2)) = P_b1.map (fun t => (t.1, p t.2)) := by
          apply ProbDist.ext_pmf; funext ⟨x, yl⟩
          dsimp only [ProbDist.map, coupleAux, bscChannel, bscProbChannel]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · simp only [↓reduceIte, sub_self, zero_div, sub_zero, mul_one]
              rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · refine Finset.sum_congr rfl fun ys _ => by by_cases h : p ys = yl <;> simp [h]
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne, Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne, Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
          mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : ((P_b1.map (fun t => (t.1, p t.2))).map (fun q => (eX.symm q.1, q.2))).map Prod.swap =
            ((P_b1.map (fun t => (t.1, p t.2))).map Prod.swap).map (fun q => (q.1, eX.symm q.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; symm; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hce := condEntropy_map_prodCongr ((P_b1.map (fun t => (t.1, p t.2))).map Prod.swap) (Equiv.refl _) eX.symm
        dsimp only [Equiv.refl_apply] at hce
        rw [hsw, hce]
        congr 1; rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hmi_eq proj, hmi_eq (fun f => f 0)]
      have hJ := hP_b1_J_bsc_sym hmax34 hmax45 1 zero_le_one le_rfl
      rw [hJ.2.2 proj r hr0 hr1 hm, hJ.2.1, mul_one]
    have hdiff_s1 :
        (mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 1))) -
         mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 0)))) ≤ d45 ∧
        (mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 2))) -
         mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 0)))) ≤ d34 ∧
        (mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 1))) -
         mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 0)))) +
        (mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 2))) -
         mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 0)))) ≤ d45 + d34 - δ := by
      let eU1 : C.stageType 1 ≃ (∀ k : Fin 1, C.U k) :=
        (Equiv.cast (by unfold NestedChain.stageType; simp)).trans
          { toFun := fun u k => (show C.U 0 = C.U k by fin_cases k; rfl) ▸ u
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => funext fun k => by fin_cases k; rfl }
      have hmi_eq : ∀ l : Fin 3,
          mutualInfo (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 l))) =
          mutualInfo ((coupleAux P_b1 QU).map (fun t => (t.1, t.2.2 l))) := by
        intro l
        have h1 : (coupleAux P_b1 QU).map (fun t => (t.1, t.2.2 l)) =
            (C.joint.map (fun t => (C.stageVal 1 t, t.2.2 l))).map (fun p => (eU1 p.1, p.2)) := by
          rw [hQU, InfoTheory.Bridge.map_comp_eq]; congr 1; funext t
          refine Prod.ext ?_ rfl; funext k; fin_cases k
          dsimp only [eU1, NestedChain.stageVal]
          simp only [Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.cast_apply, eqRec_eq_cast, cast_cast, cast_eq]; rfl
        rw [h1, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
          mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : ((C.joint.map (fun t => (C.stageVal 1 t, t.2.2 l))).map (fun p => (eU1 p.1, p.2))).map Prod.swap =
            ((C.joint.map (fun t => (C.stageVal 1 t, t.2.2 l))).map Prod.swap).map (fun p => (p.1, eU1 p.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; symm; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hce := condEntropy_map_prodCongr ((C.joint.map (fun t => (C.stageVal 1 t, t.2.2 l))).map Prod.swap) (Equiv.refl _) eU1
        dsimp only [Equiv.refl_apply] at hce
        rw [hsw, hce]
        congr 1; rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; symm
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hmi_eq 0, hmi_eq 1, hmi_eq 2]
      have hd := hP_b1_aux_diff hmax34 hmax45 QU
      refine ⟨hd.2.1, hd.2.2, ?_⟩
      rw [hd.1]
      obtain ⟨post1, hpost1, hIX1, hIY1⟩ := binary_bsc_mutualInfo (r := 4 / 5) (by norm_num) (by norm_num) QU
      obtain ⟨post2, hpost2, _, hIY2⟩ := binary_bsc_mutualInfo (r := 3 / 4) (by norm_num) (by norm_num) QU
      have hp1 := hP_b1_proj QU (fun f => f 1) _ hP_b1_marg1
      have hp2 := hP_b1_proj QU (fun f => f 2) _ hP_b1_marg2
      have hm1 : (coupleAux P_b1 QU).map (fun t => (t.1, t.2.2 1)) = ((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map (fun t => (t.1, t.2.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hm2 : (coupleAux P_b1 QU).map (fun t => (t.1, t.2.2 2)) = ((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 2))).map (fun t => (t.1, t.2.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hmX1 : (coupleAux P_b1 QU).map (fun t => (t.1, t.2.1)) = ((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map (fun t => (t.1, t.2.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hpU_eq : (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst) =
          (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 2))).map Prod.fst) := by
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      have hpost_eq : ∀ u, 0 < (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u →
          (post2 u).pmf true = (post1 u).pmf true := by
        intro u hu
        have hu1 := hp1 ▸ hu
        have hu2 := hp2 ▸ (hpU_eq ▸ hu)
        rw [hpost2 u true hu2, hpost1 u true hu1]
        have hnum : (ProbDist.map (fun t => (t.2.1, t.1)) (ProbDist.map (fun t => (t.1, t.2.1, t.2.2 2)) (coupleAux P_b1 QU))) =
            (ProbDist.map (fun t => (t.2.1, t.1)) (ProbDist.map (fun t => (t.1, t.2.1, t.2.2 1)) (coupleAux P_b1 QU))) := by
          rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        erw [← hp1, ← hp2, hnum, hpU_eq]
        rfl
      have hIY1' : mutualInfo ((coupleAux P_b1 QU).map (fun t => (t.1, t.2.2 1))) =
          ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u *
            Jfunc ((4 / 5) * |2 * (post1 u).pmf true - 1|) := by
        rw [hm1, hp1]; exact hIY1
      have hIY2' : mutualInfo ((coupleAux P_b1 QU).map (fun t => (t.1, t.2.2 2))) =
          ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 2))).map Prod.fst).pmf u *
            Jfunc ((3 / 4) * |2 * (post2 u).pmf true - 1|) := by
        rw [hm2, hp2]; exact hIY2
      have hIX1' : mutualInfo ((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1))) =
          ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u *
            Jfunc |2 * (post1 u).pmf true - 1| := by
        rw [hmX1, hp1]; exact hIX1
      rw [hIY1', hIY2', hIX1']
      have hsum_all : (∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u *
            Jfunc ((4 / 5) * |2 * (post1 u).pmf true - 1|) -
          (1 / 2) * ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u *
            Jfunc |2 * (post1 u).pmf true - 1|) +
          (∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 2))).map Prod.fst).pmf u *
            Jfunc ((3 / 4) * |2 * (post2 u).pmf true - 1|) -
          (1 / 2) * ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u *
            Jfunc |2 * (post1 u).pmf true - 1|) =
          ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u *
            (ψ45 |2 * (post1 u).pmf true - 1| + ψ34 |2 * (post1 u).pmf true - 1|) := by
        rw [← hpU_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : 0 < (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u
        · rw [hpost_eq u hu]; dsimp only [ψ45, ψ34]; ring
        · have hu0 : (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u = 0 :=
            le_antisymm (not_lt.mp hu) ((ProbDist.map _ _).nonneg u)
          simp [hu0]
      rw [hsum_all]
      calc ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u *
              (ψ45 |2 * (post1 u).pmf true - 1| + ψ34 |2 * (post1 u).pmf true - 1|)
          ≤ ∑ u, (((coupleAux P_b1 QU).map (fun t => (t.1, t.2.1, t.2.2 1))).map Prod.fst).pmf u * (d45 + d34 - δ) := by
            refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hpt_sum _ ?_) ((ProbDist.map _ _).nonneg u)
            have h0 := (post1 u).nonneg true
            have h1 : (post1 u).pmf true ≤ 1 := by
              have hs := (post1 u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(post1 u).nonneg false]
            exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        _ = d45 + d34 - δ := by rw [← Finset.sum_mul, (ProbDist.map _ _).sum_one, one_mul]
    have hδ_0a : δ ≤ d45 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
    have hδ_0b : δ ≤ d34 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_1a : δ ≤ d45 - ψ45 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδ_1b : δ ≤ d34 - ψ34 1 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hψ45_1 : ψ45 1 ≤ d45 - δ := by linarith
    have hψ34_1 : ψ34 1 ≤ d34 - δ := by linarith
    have hmi_congr : ∀ {s1 s2 : Fin 3}, s1 = s2 → ∀ j : Fin 3,
        mutualInfo (C.joint.map (fun t => (C.stageVal s1 t, t.2.2 j))) =
        mutualInfo (C.joint.map (fun t => (C.stageVal s2 t, t.2.2 j))) := by
      rintro s1 _ rfl _; rfl
    have hf0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
    have hf1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have hf2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    have hdiff_s2_1 : mutualInfo (C.joint.map (fun t => (C.stageVal 2 t, t.2.2 1))) -
        mutualInfo (C.joint.map (fun t => (C.stageVal 2 t, t.2.2 0))) = Jfunc (4 / 5) - 1 / 2 * Jfunc 1 :=
      hdiff_s2 (fun f => f 1) (4 / 5) (by norm_num) (by norm_num) hP_b1_marg1
    have hdiff_s2_2 : mutualInfo (C.joint.map (fun t => (C.stageVal 2 t, t.2.2 2))) -
        mutualInfo (C.joint.map (fun t => (C.stageVal 2 t, t.2.2 0))) = Jfunc (3 / 4) - 1 / 2 * Jfunc 1 :=
      hdiff_s2 (fun f => f 2) (3 / 4) (by norm_num) (by norm_num) hP_b1_marg2
    dsimp only [d45, d34, ψ45, ψ34] at hδ_0a hδ_0b hψ45_1 hψ34_1 hdiff_s1
    rw [mul_one] at hψ45_1 hψ34_1
    fin_cases s1 <;> fin_cases s2 <;> dsimp only at hdot_le
    · rw [hmi_congr hf0, hmi_congr hf0, hmi_congr hf0, hdiff_s0, hdiff_s0, hdiff_s0] at hdot_le; linarith
    · rw [hmi_congr hf0, hmi_congr hf0, hmi_congr hf1, hmi_congr hf1, hdiff_s0, hdiff_s0] at hdot_le; linarith [hdiff_s1.2.1]
    · rw [hmi_congr hf0, hmi_congr hf0, hmi_congr hf2, hmi_congr hf2, hdiff_s0, hdiff_s0, hdiff_s2_2] at hdot_le; linarith
    · rw [hmi_congr hf1, hmi_congr hf1, hmi_congr hf0, hmi_congr hf0, hdiff_s0, hdiff_s0] at hdot_le; linarith [hdiff_s1.1]
    · rw [hmi_congr hf1, hmi_congr hf1, hmi_congr hf1] at hdot_le; linarith [hdiff_s1.2.2]
    · rw [hmi_congr hf1, hmi_congr hf1, hmi_congr hf2, hmi_congr hf2, hdiff_s2_2] at hdot_le; linarith [hdiff_s1.1]
    · rw [hmi_congr hf2, hmi_congr hf2, hmi_congr hf0, hmi_congr hf0, hdiff_s2_1, hdiff_s0, hdiff_s0] at hdot_le; linarith
    · rw [hmi_congr hf2, hmi_congr hf2, hmi_congr hf1, hmi_congr hf1, hdiff_s2_1] at hdot_le; linarith [hdiff_s1.2.1]
    · rw [hmi_congr hf2, hmi_congr hf2, hmi_congr hf2, hdiff_s2_1, hdiff_s2_2] at hdot_le; linarith
  have hcvx : Convex ℝ { v : Fin 4 → ℝ | dot w_b1 v ≤ kSourceSupport P_b1 w_b1 - δ } := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    change dot w_b1 (a • u₁ + b • u₂) ≤ kSourceSupport P_b1 w_b1 - δ
    have hlin : dot w_b1 (a • u₁ + b • u₂) = a * dot w_b1 u₁ + b * dot w_b1 u₂ := by
      unfold dot
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring) (Finset.sum_congr rfl fun _ _ => by ring)
    have h1 : dot w_b1 u₁ ≤ kSourceSupport P_b1 w_b1 - δ := hu₁
    have h2 : dot w_b1 u₂ ≤ kSourceSupport P_b1 w_b1 - δ := hu₂
    rw [hlin]
    calc a * dot w_b1 u₁ + b * dot w_b1 u₂
        ≤ a * (kSourceSupport P_b1 w_b1 - δ) + b * (kSourceSupport P_b1 w_b1 - δ) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      _ = kSourceSupport P_b1 w_b1 - δ := by rw [← add_mul, hab, one_mul]
  exact ⟨δ, hδ_pos, fun v hv => convexHull_min (fun u hu => hR1_le u hu) hcvx hv⟩

/-- **Theorem 3(b)(i) (`thm:hierarchy`)**: Binary-input `w₀ = 0` strict separation
    `conv R₁(P) ⊊ conv R₂(P)` on `X ~ Bern(1/2)`, `Y₁ = E_{1/2}(X)`, `Y₂ = B_{4/5}(X)`, `Y₃ = B_{3/4}(X)`,
    `w = ![0, 2, -1, -1]`. -/
theorem hierarchy_part_b_i :
    let Y : Fin 3 → Type := Fin3Out (Option Bool) Bool Bool
    let W : Channel Bool (∀ j : Fin 3, Y j) := fun x =>
      ((erasureChannel (1 / 2) (by norm_num) (by norm_num) x).prod
        ((bscChannel (4 / 5) (by norm_num) (by norm_num) x).prod
         (bscChannel (3 / 4) (by norm_num) (by norm_num) x))).map
        (fin3OutEquiv (Option Bool) Bool Bool)
    let P : ProbDist (Bool × (∀ j : Fin 3, Y j)) := jointOfChannel (ProbDist.uniform (α := Bool)) W
    let w : Fin 4 → ℝ := ![0, 2, -1, -1]
    (∃ v ∈ Rm P 2, dot w v = kSourceSupport P w) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ convexHull ℝ (Rm P 1), dot w v ≤ kSourceSupport P w - δ) := by
  intro Y W P w
  change (∃ v ∈ Rm P_b1 2, dot w_b1 v = kSourceSupport P_b1 w_b1) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ convexHull ℝ (Rm P_b1 1), dot w_b1 v ≤ kSourceSupport P_b1 w_b1 - δ)
  obtain ⟨z34, hz34, hd34_pos, hstat34, hmax34⟩ :=
    j_erasure_unique_max (r := 3 / 4) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z45, hz45, hd45_pos, hstat45, hmax45⟩ :=
    j_erasure_unique_max (r := 4 / 5) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz_lt : z34 < z45 :=
    j_erasure_max_strictMono (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hz34 hz45 hstat34 hstat45 hmax45
  have hconv := hP_b1_conv hmax34 hmax45
  obtain ⟨v, hv_mem, hv_ge⟩ := hP_b1_ach hz34 hz45 hz_lt hmax34 hmax45
  have hv_reg : v ∈ kSourceRegion P_b1 :=
    RparStoch_clconv_subset_kSourceRegion P_b1 (subset_closure (subset_convexHull ℝ _ (Rm_subset_RparStoch P_b1 2 hv_mem)))
  have hsup_eq : kSourceSupport P_b1 w_b1 =
      c0_b1 + (Jfunc ((4 / 5) * z45) - (1 / 2) * Jfunc z45) + (Jfunc ((3 / 4) * z34) - (1 / 2) * Jfunc z34) :=
    le_antisymm hconv (le_trans hv_ge (dot_le_kSourceSupport P_b1 w_b1 hv_reg))
  exact ⟨⟨v, hv_mem, le_antisymm (dot_le_kSourceSupport P_b1 w_b1 hv_reg) (by linarith)⟩,
    hP_b1_gap hz34 hz45 hz_lt hd34_pos hd45_pos hmax34 hmax45 hsup_eq⟩

/-- The unbinned class is strictly contained in the one-stage convex hull for the binary
two-source witness in Theorem 3(a). -/
theorem hierarchy_part_a_strict :
    let P : ProbDist (Bool × (∀ _ : Fin 1, Bool)) :=
      (jointOfChannel (ProbDist.uniform (α := Bool)) (bscProbChannel (1 / 5) (by norm_num) (by norm_num))).map
        (fun xy => (xy.1, fun _ => xy.2))
    S1 P ⊂ convexHull ℝ (Rm P 1) := by
  intro P
  obtain ⟨hS1, _, _, _, _, hLower, ⟨v, hv, hVal⟩⟩ := hierarchy_part_a
  apply (Set.ssubset_iff_of_subset (S1_subset_convexHull_Rm1 P)).mpr
  refine ⟨v, subset_convexHull ℝ _ hv, fun hvS => ?_⟩
  have h := hS1 v hvS
  linarith only [h, hVal, hLower]

/-- A strict score separation between one-stage and two-stage points yields strict inclusion. -/
theorem hierarchy_stage_strict_of_score {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (w : Fin (k + 1) → ℝ) {s : ℝ}
    (hUpper : ∀ v ∈ convexHull ℝ (Rm P 1), dot w v < s)
    (hAtt : ∃ v ∈ Rm P 2, dot w v = s) :
    convexHull ℝ (Rm P 1) ⊂ convexHull ℝ (Rm P 2) := by
  have hSub : Rm P 1 ⊆ Rm P 2 := by
    intro v hv
    rw [Rm_one_eq_bounded] at hv
    obtain ⟨C, c, _, hFeasible, hEq⟩ :=
      RmBounded_mono_stages (M := 2) P (by decide) (by omega) hv
    exact ⟨C, c, hFeasible, hEq⟩
  apply (Set.ssubset_iff_of_subset (convexHull_mono hSub)).mpr
  obtain ⟨v, hv, hVal⟩ := hAtt
  refine ⟨v, subset_convexHull ℝ _ hv, fun hvOne => ?_⟩
  exact (ne_of_lt (hUpper v hvOne)) hVal

/-- The printed binary hierarchy comparison, including the attained one-stage maximum. -/
theorem hierarchy_part_b_i_attainment :
    ∃ a, IsGreatest (dot w_b1 '' convexHull ℝ (Rm P_b1 1)) a ∧ a < kSourceSupport P_b1 w_b1 ∧
      convexHull ℝ (Rm P_b1 1) ⊂ convexHull ℝ (Rm P_b1 2) := by
  obtain ⟨a, ha⟩ := Rm_one_score_attains P_b1 w_b1
  obtain ⟨hAtt, δ, hδ, hbound⟩ := hierarchy_part_b_i
  have hUpper (v : Fin 4 → ℝ) (hv : v ∈ convexHull ℝ (Rm P_b1 1)) :
      dot w_b1 v < kSourceSupport P_b1 w_b1 :=
    (show dot w_b1 v ≤ kSourceSupport P_b1 w_b1 - δ from hbound v hv).trans_lt
      (sub_lt_self _ hδ)
  obtain ⟨v, hv, hscore⟩ := ha.1
  exact ⟨a, ha, hscore ▸ hUpper v hv, hierarchy_stage_strict_of_score P_b1 w_b1 hUpper hAtt⟩

end InfoTheory.PaperProofs.FourSourceEntropyBinning
