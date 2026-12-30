import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.ReturnBounds
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.PlantedCircuit

/-!
# Odd-Circuit Obstruction for Single-Hyperplane Expurgation (Theorem 4)

Formalizes Theorem 4 (`thm:odd-circuit-barrier`):
- Deterministic parity obstruction: an odd binary circuit `C ⊆ S(G)` rules out any avoiding
  hyperplane `H = ker ψ` (`ψ ≠ 0`).
- Second-moment proof on ordered linearly independent even-`j`-tuples `(v_1, ..., v_j)` with
  `v_i, ∑ v_i ∈ S(G)` showing that when `t_n / n → δ ∈ (0, 1/2)` and `D_n = log λ_n` satisfies
  `D_n / √(n log n) → ∞`, `S(G)` contains an odd circuit w.h.p., and hence no avoiding
  hyperplane exists w.h.p.
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

open scoped BigOperators Classical
open Finset Filter Topology

noncomputable local instance instFintypeLinMap2Odd {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] :
    Fintype (V →ₗ[ZMod 2] W) :=
  haveI : Finite (V →ₗ[ZMod 2] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Fintype.ofFinite _

private lemma binReturnProb_eq_card_odd (n t j : ℕ) :
    binReturnProb n t j =
      ((Finset.univ.filter (fun U : Fin j → ↥(hammingBall (ZMod 2) n t) =>
        (∑ i : Fin j, (U i).1) ∈ hammingBall (ZMod 2) n t)).card : ℝ) /
        ((hammingBall (ZMod 2) n t).card : ℝ) ^ j := by
  unfold binReturnProb returnProbQ
  congr 1; norm_cast; congr 1; ext U; simp

private lemma exists_linMap_on_indep {ι : Type*} {m n : ℕ}
    {v : ι → Fin m → ZMod 2} (hv : LinearIndependent (ZMod 2) v)
    (Z : ι → Fin n → ZMod 2) :
    ∃ G : BinGen m n, ∀ i : ι, G (v i) = Z i := by
  let bas := Module.Basis.span hv
  let f : Submodule.span (ZMod 2) (Set.range v) →ₗ[ZMod 2] (Fin n → ZMod 2) := bas.constr (ZMod 2) Z
  obtain ⟨G, hG⟩ := f.exists_extend
  refine ⟨G, fun i => ?_⟩
  have hmem : v i ∈ Submodule.span (ZMod 2) (Set.range v) := Submodule.subset_span ⟨i, rfl⟩
  have h1 : G (v i) = f ⟨v i, hmem⟩ := by simpa using LinearMap.congr_fun hG ⟨v i, hmem⟩
  rw [h1, (Module.Basis.span_apply hv i).symm, Module.Basis.constr_basis]

section ParityObstruction

/-- **Theorem 4 parity obstruction:** If `S ⊆ 𝔽_2^m \ {0}` contains a binary circuit `C` of odd
cardinality, then no nonzero linear functional `ψ : 𝔽_2^m →ₗ 𝔽_2` avoids `S` (i.e., every
hyperplane `ker ψ` meets `S`). -/
theorem no_avoiding_hyperplane_of_odd_circuit {m : ℕ} {S C : Finset (Fin m → ZMod 2)}
    (hCS : C ⊆ S) (hC : IsBinCircuit C) (hodd : Odd C.card)
    (ψ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ x ∈ S, ψ x = 0 := by
  by_contra hall
  push_neg at hall
  have h1 : ∀ x ∈ C, ψ x = 1 := fun x hx => by
    have hne : ψ x ≠ 0 := hall x (hCS hx)
    have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (hz2 (ψ x)).resolve_left hne
  have hsum0 : ∑ x ∈ C, ψ x = 0 := by
    rw [← map_sum, hC.2.2.1, map_zero]
  have hsum1 : ∑ x ∈ C, ψ x = (C.card : ZMod 2) := by
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard1 : (C.card : ZMod 2) = 1 := by
    rcases hodd with ⟨k, hk⟩
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  rw [hsum1, hcard1] at hsum0
  exact (by decide : (1 : ZMod 2) ≠ 0) hsum0

/-- Any linearly independent even-`j`-tuple (`j ≥ 2`) whose entries and sum lie in `S(G)`
determines an odd binary circuit `C ⊆ S(G)` of cardinality `j + 1`. -/
lemma odd_circuit_of_even_indep_tuple {m n t j : ℕ} {G : BinGen m n}
    (hj2 : 2 ≤ j) (heven : Even j)
    (T : Fin j → Fin m → ZMod 2)
    (hT_ind : LinearIndependent (ZMod 2) T)
    (hT_S : ∀ i : Fin j, T i ∈ binHits t G)
    (hsum_S : (∑ i : Fin j, T i) ∈ binHits t G) :
    ∃ C ⊆ binHits t G, IsBinCircuit C ∧ Odd C.card := by
  let v_sum : Fin m → ZMod 2 := ∑ i : Fin j, T i
  let imgT : Finset (Fin m → ZMod 2) := Finset.univ.image T
  have hT_inj : Function.Injective T := hT_ind.injective
  have himg_card : imgT.card = j := by
    rw [Finset.card_image_of_injective _ hT_inj, Finset.card_univ, Fintype.card_fin]
  have hv_not_mem : v_sum ∉ imgT := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i₀, _, hi₀⟩
    -- `∑ i, T i = T i₀` implies `∑ i, c i • T i = 0` with `c i = 1` for `i ≠ i₀` and `c i₀ = 0`, contradicting `hT_ind`!
    let c : Fin j → ZMod 2 := fun i => if i = i₀ then 0 else 1
    have hc0 : ∑ i : Fin j, c i • T i = 0 := by
      have h1 : ∑ i : Fin j, c i • T i = (∑ i : Fin j, T i) - T i₀ := by
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀), ← Finset.add_sum_erase _ _ (mem_univ i₀)]
        have hc_i0 : c i₀ • T i₀ = 0 := by simp [c]
        have hc_rest : ∑ i ∈ Finset.univ.erase i₀, c i • T i = ∑ i ∈ Finset.univ.erase i₀, T i :=
          Finset.sum_congr rfl fun i hi => by simp [c, Finset.ne_of_mem_erase hi]
        rw [hc_i0, zero_add, hc_rest]; abel
      rw [h1, show (∑ i : Fin j, T i) = v_sum from rfl, ← hi₀]; exact sub_self _
    have hzero := Fintype.linearIndependent_iff.mp hT_ind c hc0
    -- Pick `i₁ ≠ i₀` (exists since `j ≥ 2`)!
    have hex : ∃ i₁ : Fin j, i₁ ≠ i₀ := by
      by_cases h0 : i₀ = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    rcases hex with ⟨i₁, hi₁⟩
    have := hzero i₁; simp [c, hi₁] at this
  let C : Finset (Fin m → ZMod 2) := insert v_sum imgT
  have hC_card : C.card = j + 1 := by rw [Finset.card_insert_of_notMem hv_not_mem, himg_card]
  have hC_sub : C ⊆ binHits t G := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxI
    · exact hsum_S
    · rcases Finset.mem_image.mp hxI with ⟨i, _, rfl⟩; exact hT_S i
  have hC_zero : (0 : Fin m → ZMod 2) ∉ C := fun h0 => (mem_filter.mp (hC_sub h0)).2.1 rfl
  have hC_sum : ∑ x ∈ C, x = 0 := by
    rw [Finset.sum_insert hv_not_mem, Finset.sum_image (fun _ _ _ _ h => hT_inj h)]
    funext r; simp only [v_sum, Pi.add_apply, Pi.zero_apply]
    exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  have hC_ind : ∀ x ∈ C, LinearIndependent (ZMod 2) (fun y : ↥(C.erase x) => y.1) := by
    intro x hx
    rw [Fintype.linearIndependent_iff]
    intro f hf
    by_cases hxv : x = v_sum
    · subst hxv
      have her : C.erase v_sum = imgT := Finset.erase_insert hv_not_mem
      have hg : ∑ i : Fin j, (f ⟨T i, by rw [her]; exact Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩) • T i = 0 := by
        rw [← hf]
        refine Finset.sum_bij (fun i _ => ⟨T i, by rw [her]; exact Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩)
          (fun _ _ => mem_univ _)
          (fun i₁ _ i₂ _ h => hT_inj (congrArg Subtype.val h))
          (fun y _ => by
            have hy : y.1 ∈ imgT := her ▸ y.2
            rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
            exact ⟨i, mem_univ _, Subtype.ext hi⟩)
          (fun _ _ => rfl)
      have h0 := Fintype.linearIndependent_iff.mp hT_ind _ hg
      intro y
      have hy : y.1 ∈ imgT := her ▸ y.2
      rcases Finset.mem_image.mp hy with ⟨i, _, hi⟩
      have heq : y = ⟨T i, by rw [her]; exact Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩ := Subtype.ext hi.symm
      rw [heq]; exact h0 i
    · have hxI : x ∈ imgT := (Finset.mem_insert.mp hx).resolve_left hxv
      rcases Finset.mem_image.mp hxI with ⟨i₀, _, rfl⟩
      have hv_mem : v_sum ∈ C.erase (T i₀) := Finset.mem_erase.mpr ⟨Ne.symm hxv, Finset.mem_insert_self _ _⟩
      -- Expand `v_sum = ∑ i, T i` in `hf`!
      let c : Fin j → ZMod 2 := fun i =>
        f ⟨v_sum, hv_mem⟩ + if h : i = i₀ then 0 else
          f ⟨T i, Finset.mem_erase.mpr ⟨fun heq => h (hT_inj heq), Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩⟩
      have hc0 : ∑ i : Fin j, c i • T i = 0 := by
        -- Compare with `hf`: `f ⟨v_sum, _⟩ • (∑ i, T i) + ∑_{i ≠ i₀} f ⟨T i, _⟩ • T i = 0`!
        have hsplit : ∑ y : ↥(C.erase (T i₀)), f y • y.1 =
            f ⟨v_sum, hv_mem⟩ • v_sum +
            ∑ i ∈ (Finset.univ.erase i₀).attach,
              f ⟨T i.1, Finset.mem_erase.mpr ⟨fun heq => Finset.ne_of_mem_erase i.2 (hT_inj heq),
                Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, mem_univ _, rfl⟩)⟩⟩ • T i.1 := by
          rw [← Finset.add_sum_erase _ _ (mem_univ (⟨v_sum, hv_mem⟩ : ↥(C.erase (T i₀))))]
          congr 1
          refine Finset.sum_bij
            (fun y hy => by
              have h1 := Finset.mem_erase.mp y.2
              have h2 : y.1 ≠ v_sum := fun heq => Finset.ne_of_mem_erase hy (Subtype.ext heq)
              have h3 : y.1 ∈ imgT := (Finset.mem_insert.mp h1.2).resolve_left h2
              let i := Classical.choose (Finset.mem_image.mp h3)
              have hspec := (Classical.choose_spec (Finset.mem_image.mp h3)).2
              exact ⟨i, Finset.mem_erase.mpr ⟨fun heq => h1.1 (by rw [← hspec]; exact congrArg T heq), mem_univ _⟩⟩)
            (fun _ _ => mem_attach _ _)
            (fun y₁ hy₁ y₂ hy₂ heq => by
              have h1 : y₁.1 ∈ imgT := (Finset.mem_insert.mp (Finset.mem_erase.mp y₁.2).2).resolve_left
                (fun h => Finset.ne_of_mem_erase hy₁ (Subtype.ext h))
              have h2 : y₂.1 ∈ imgT := (Finset.mem_insert.mp (Finset.mem_erase.mp y₂.2).2).resolve_left
                (fun h => Finset.ne_of_mem_erase hy₂ (Subtype.ext h))
              have hs1 := (Classical.choose_spec (Finset.mem_image.mp h1)).2
              have hs2 := (Classical.choose_spec (Finset.mem_image.mp h2)).2
              exact Subtype.ext (by rw [← hs1, ← hs2]; exact congrArg T (congrArg Subtype.val heq)))
            (fun i _ => by
              have hne : T i.1 ≠ T i₀ := fun h => Finset.ne_of_mem_erase i.2 (hT_inj h)
              let y : ↥(C.erase (T i₀)) := ⟨T i.1, Finset.mem_erase.mpr ⟨hne, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, mem_univ _, rfl⟩)⟩⟩
              refine ⟨y, Finset.mem_erase.mpr ⟨fun h => hv_not_mem (by
                have hv : T i.1 = v_sum := congrArg Subtype.val h
                exact hv ▸ Finset.mem_image.mpr ⟨i.1, mem_univ _, rfl⟩), mem_univ _⟩, ?_⟩
              apply Subtype.ext
              have h3 : y.1 ∈ imgT := Finset.mem_image.mpr ⟨i.1, mem_univ _, rfl⟩
              exact hT_inj (Classical.choose_spec (Finset.mem_image.mp h3)).2)
            (fun y hy => by
              have h1 : y.1 ∈ imgT := (Finset.mem_insert.mp (Finset.mem_erase.mp y.2).2).resolve_left
                (fun h => Finset.ne_of_mem_erase hy (Subtype.ext h))
              have hs := (Classical.choose_spec (Finset.mem_image.mp h1)).2
              congr 1
              · congr 1; exact Subtype.ext hs.symm
              · exact hs.symm)
        rw [hsplit] at hf
        rw [← hf]
        dsimp [v_sum, c]
        rw [Finset.smul_sum, ← Finset.add_sum_erase (s := Finset.univ) (f := fun i => (_ + _) • T i) (mem_univ i₀),
          ← Finset.add_sum_erase (s := Finset.univ) (f := fun i => f ⟨v_sum, hv_mem⟩ • T i) (mem_univ i₀)]
        simp only [↓reduceDIte, add_zero]
        rw [add_assoc]
        congr 1
        rw [← Finset.sum_attach (Finset.univ.erase i₀) (fun i => (f ⟨v_sum, hv_mem⟩ + _) • T i),
          ← Finset.sum_attach (Finset.univ.erase i₀) (fun i => f ⟨v_sum, hv_mem⟩ • T i),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          simp only [Finset.ne_of_mem_erase i.2, ↓reduceDIte, add_smul]
      have h0 := Fintype.linearIndependent_iff.mp hT_ind c hc0
      have hfv : f ⟨v_sum, hv_mem⟩ = 0 := by have := h0 i₀; simpa [c] using this
      intro y
      by_cases hyv : y.1 = v_sum
      · have hy_eq : y = ⟨v_sum, hv_mem⟩ := Subtype.ext hyv
        rw [hy_eq]; exact hfv
      · have hyI : y.1 ∈ imgT := (Finset.mem_insert.mp (Finset.mem_erase.mp y.2).2).resolve_left hyv
        rcases Finset.mem_image.mp hyI with ⟨i, _, hi⟩
        have hne : i ≠ i₀ := fun heq => (Finset.mem_erase.mp y.2).1 (by rw [← hi, heq])
        have hci := h0 i
        simp only [c, hfv, zero_add, hne, ↓reduceDIte] at hci
        have hy_eq : y = ⟨T i, Finset.mem_erase.mpr ⟨fun heq => hne (hT_inj heq),
            Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, mem_univ _, rfl⟩)⟩⟩ := Subtype.ext hi.symm
        rw [hy_eq]; exact hci
  exact ⟨C, hC_sub, ⟨by omega, hC_zero, hC_sum, hC_ind⟩, by rw [hC_card]; exact heven.add_odd odd_one⟩

end ParityObstruction

section SecondMomentOddCircuit

/-- Number of ordered linearly independent `j`-tuples in `𝔽_2^m`:
`#{T : Fin j → 𝔽_2^m | LinearIndependent T} = ∏ i ∈ range j, (2^m - 2^i)`. -/
private lemma card_indep_tuples (m j : ℕ) :
    (Finset.univ.filter (fun T : Fin j → Fin m → ZMod 2 => LinearIndependent (ZMod 2) T)).card =
      ∏ i ∈ range j, (2 ^ m - 2 ^ i) := by
  induction j with
  | zero =>
    simp only [range_zero, Finset.prod_empty]
    have huniv : Finset.univ.filter (fun T : Fin 0 → Fin m → ZMod 2 => LinearIndependent (ZMod 2) T) = Finset.univ := by
      ext T; simp [linearIndependent_empty_type]
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    -- Split `T : Fin (j + 1) → V` into `(T', v)` with `T' : Fin j → V` independent and `v ∉ span (range T')`!
    let e : (Fin (j + 1) → Fin m → ZMod 2) ≃ (Fin j → Fin m → ZMod 2) × (Fin m → ZMod 2) :=
      { toFun := fun T => (fun i => T i.castSucc, T (Fin.last j))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun T => by funext i; refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun ⟨T', v⟩ => by ext <;> simp }
    have hiff : ∀ (T' : Fin j → Fin m → ZMod 2) (v : Fin m → ZMod 2),
        LinearIndependent (ZMod 2) (e.symm (T', v)) ↔
          LinearIndependent (ZMod 2) T' ∧ v ∉ Submodule.span (ZMod 2) (Set.range T') := by
      intro T' v
      constructor
      · intro hind
        have hcomp : e.symm (T', v) ∘ Fin.castSucc = T' := by funext i; simp [e]
        refine ⟨hcomp ▸ hind.comp Fin.castSucc (Fin.castSucc_injective j), ?_⟩
        intro hv
        rw [Submodule.mem_span_range_iff_exists_fun] at hv
        rcases hv with ⟨c, hc⟩
        let f : Fin (j + 1) → ZMod 2 := Fin.snoc c 1
        have hf0 : ∑ i : Fin (j + 1), f i • e.symm (T', v) i = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [f, e, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last, one_smul, hc]
          funext r; simp only [Pi.add_apply, Pi.zero_apply]
          exact (by decide : ∀ a : ZMod 2, a + a = 0) _
        have h0 := Fintype.linearIndependent_iff.mp hind f hf0 (Fin.last j)
        simp [f] at h0
      · rintro ⟨hT', hv⟩
        rw [Fintype.linearIndependent_iff]
        intro f hf
        rw [Fin.sum_univ_castSucc] at hf
        simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last] at hf
        have hlast0 : f (Fin.last j) = 0 := by
          by_contra hne
          have h1 : f (Fin.last j) = 1 := by
            have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
            exact (hz2 (f (Fin.last j))).resolve_left hne
          rw [h1, one_smul] at hf
          have hveq : v = ∑ i : Fin j, f i.castSucc • T' i := by
            funext r; have hr := congrFun hf r; simp only [Pi.add_apply, Pi.zero_apply] at hr
            exact (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ hr
          exact hv (hveq ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        rw [hlast0, zero_smul, add_zero] at hf
        have h0 := Fintype.linearIndependent_iff.mp hT' (fun i => f i.castSucc) hf
        intro i; refine Fin.lastCases hlast0 (fun k => h0 k) i
    let IndJ := Finset.univ.filter (fun T' : Fin j → Fin m → ZMod 2 => LinearIndependent (ZMod 2) T')
    let Fib (T' : Fin j → Fin m → ZMod 2) :=
      Finset.univ.filter (fun v : Fin m → ZMod 2 => v ∉ Submodule.span (ZMod 2) (Set.range T'))
    have hFib_card : ∀ T' ∈ IndJ, (Fib T').card = 2 ^ m - 2 ^ j := by
      intro T' hT'
      have hind : LinearIndependent (ZMod 2) T' := (mem_filter.mp hT').2
      let W := Submodule.span (ZMod 2) (Set.range T')
      have hW_dim : Module.finrank (ZMod 2) W = j := by
        rw [finrank_span_eq_card hind, Fintype.card_fin]
      have hW_card : Fintype.card W = 2 ^ j := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hW_dim]
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m → ZMod 2))) (p := fun v => v ∈ W)
      have huniv : (Finset.univ : Finset (Fin m → ZMod 2)).card = 2 ^ m := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      have hWf : (Finset.univ.filter (fun v : Fin m → ZMod 2 => v ∈ W)).card = Fintype.card W := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr
          { toFun := fun ⟨v, hv⟩ => ⟨v, (mem_filter.mp hv).2⟩
            invFun := fun ⟨v, hv⟩ => ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [huniv, hWf, hW_card] at h1
      change (Finset.univ.filter (fun v : Fin m → ZMod 2 => v ∉ W)).card = _
      omega
    have hbij : (Finset.univ.filter (fun T : Fin (j + 1) → Fin m → ZMod 2 => LinearIndependent (ZMod 2) T)).card =
        (IndJ.sigma Fib).card := by
      refine Finset.card_bij (fun T _ => ⟨(e T).1, (e T).2⟩) ?_ ?_ ?_
      · intro T hT
        have h := (hiff (e T).1 (e T).2).mp (by simpa using (mem_filter.mp hT).2)
        exact Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.1⟩, mem_filter.mpr ⟨mem_univ _, h.2⟩⟩
      · intro T₁ _ T₂ _ heq
        have h1 : (e T₁).1 = (e T₂).1 := congrArg Sigma.fst heq
        have h2 : (e T₁).2 = (e T₂).2 := eq_of_heq (Sigma.ext_iff.mp heq).2
        exact e.injective (Prod.ext h1 h2)
      · rintro ⟨T', v⟩ hp
        have h1 := (mem_filter.mp (Finset.mem_sigma.mp hp).1).2
        have h2 := (mem_filter.mp (Finset.mem_sigma.mp hp).2).2
        exact ⟨e.symm (T', v), mem_filter.mpr ⟨mem_univ _, (hiff T' v).mpr ⟨h1, h2⟩⟩, by simp⟩
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hFib_card, Finset.sum_const, smul_eq_mul]

/-- Exact hit probability for a single linearly independent `j`-tuple (`j ≥ 2`):
`Pr[(∀ i, T i ∈ S(G)) ∧ (∑ i, T i) ∈ S(G)] = a^j * P_j`. -/
private lemma prob_indep_tuple_hit {m n t j : ℕ} (hj2 : 2 ≤ j)
    (T : Fin j → Fin m → ZMod 2) (hT : LinearIndependent (ZMod 2) T) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    ((Finset.univ.filter (fun G : BinGen m n =>
      (∀ i : Fin j, T i ∈ binHits t G) ∧ (∑ i : Fin j, T i) ∈ binHits t G)).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) = a ^ j * binReturnProb n t j := by
  intro a
  let K := hammingBall (ZMod 2) n t
  have hT_ne0 : ∀ i : Fin j, T i ≠ 0 := fun i => hT.ne_zero i
  have hsum_ne0 : (∑ i : Fin j, T i) ≠ 0 := fun h0 => by
    have h := Fintype.linearIndependent_iff.mp hT (fun _ => (1 : ZMod 2)) (by simpa using h0) ⟨0, by omega⟩
    exact (by decide : (1 : ZMod 2) ≠ 0) h
  let L : BinGen m n →ₗ[ZMod 2] (Fin j → Fin n → ZMod 2) :=
    { toFun := fun G i => G (T i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL_surj : Function.Surjective L := fun Z => by
    obtain ⟨G, hG⟩ := exists_linMap_on_indep hT Z
    exact ⟨G, funext hG⟩
  have hfib : ∀ Z : Fin j → Fin n → ZMod 2,
      (Finset.univ.filter (fun G : BinGen m n => L G = Z)).card = Fintype.card (LinearMap.ker L) := by
    intro Z
    obtain ⟨G₀, hG₀⟩ := hL_surj Z
    have hbij : (Finset.univ.filter (fun G : BinGen m n => L G = Z)).card =
        (Finset.univ : Finset (LinearMap.ker L)).card := by
      refine Finset.card_bij (fun G hG => ⟨G - G₀, by rw [LinearMap.mem_ker, map_sub, (mem_filter.mp hG).2, hG₀, sub_self]⟩)
        (fun _ _ => mem_univ _)
        (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
        (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by rw [map_add, LinearMap.mem_ker.mp H.2, zero_add, hG₀]⟩, by ext; simp⟩)
    simpa using hbij
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * (2 ^ n) ^ j := by
    have hpart : (Finset.univ : Finset (BinGen m n)) =
        (Finset.univ : Finset (Fin j → Fin n → ZMod 2)).biUnion (fun Z => Finset.univ.filter (fun G => L G = Z)) := by
      ext G; simp
    have h1 : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L) * Fintype.card (Fin j → Fin n → ZMod 2) := by
      calc Fintype.card (BinGen m n) = (Finset.univ : Finset (BinGen m n)).card := rfl
        _ = ∑ Z : Fin j → Fin n → ZMod 2, (Finset.univ.filter (fun G => L G = Z)).card := by
            conv_lhs => rw [hpart]
            rw [Finset.card_biUnion]
            intro Z₁ _ Z₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
            intro G h1 h2; exact hne (h1.symm.trans h2)
        _ = Fintype.card (LinearMap.ker L) * Fintype.card (Fin j → Fin n → ZMod 2) := by
            simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h1, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card]
  let GoodZ := Finset.univ.filter (fun Z : Fin j → Fin n → ZMod 2 => (∀ i, Z i ∈ K) ∧ (∑ i, Z i) ∈ K)
  have hev : Finset.univ.filter (fun G : BinGen m n =>
        (∀ i : Fin j, T i ∈ binHits t G) ∧ (∑ i : Fin j, T i) ∈ binHits t G) =
      GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L G = Z)) := by
    ext G; simp only [mem_filter, mem_univ, true_and, mem_biUnion, GoodZ, binHits, L, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨h1, _, h2⟩; exact ⟨fun i => G (T i), ⟨fun i => (h1 i).2, by rwa [← map_sum]⟩, rfl⟩
    · rintro ⟨Z, ⟨h1, h2⟩, rfl⟩; exact ⟨fun i => ⟨hT_ne0 i, h1 i⟩, hsum_ne0, by rwa [map_sum]⟩
  have hGood_card : GoodZ.card = (Finset.univ.filter (fun U : Fin j → ↥K => (∑ i : Fin j, (U i).1) ∈ K)).card := by
    refine Finset.card_bij (fun Z hZ => fun i : Fin j => ⟨Z i, (mem_filter.mp hZ).2.1 i⟩)
      (fun Z hZ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2.2⟩)
      (fun Z₁ _ Z₂ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
      (fun U hU => ⟨fun i => (U i).1, mem_filter.mpr ⟨mem_univ _, fun i => (U i).2, (mem_filter.mp hU).2⟩, by funext i; rfl⟩)
  have hcard : (Finset.univ.filter (fun G : BinGen m n =>
        (∀ i : Fin j, T i ∈ binHits t G) ∧ (∑ i : Fin j, T i) ∈ binHits t G)).card =
      Fintype.card (LinearMap.ker L) * GoodZ.card := by
    rw [hev, Finset.card_biUnion]
    · simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro Z₁ _ Z₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro G h1 h2; exact hne (h1.symm.trans h2)
  rw [hcard, htot]; push_cast
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mul_div_mul_left _ _ (ne_of_gt hker_pos), hGood_card, binReturnProb_eq_card_odd]
  dsimp [a, K]
  have hK_pos : (0 : ℝ) < ((hammingBall (ZMod 2) n t).card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
  rw [div_pow, div_mul_div_comm, mul_comm (((hammingBall (ZMod 2) n t).card : ℝ) ^ j),
    mul_div_mul_right _ _ (pow_ne_zero j (ne_of_gt hK_pos))]

set_option maxHeartbeats 800000 in
/-- Pairwise conditional bound for two linearly independent `j`-tuples `(T₁, T₂)` with
`l = dim(span T₁ ∩ span T₂) ≥ 1`, given a subset `J ⊆ Fin j` of size `j - l` whose entries
`{T₂ r : r ∈ J}` are linearly independent modulo `V₁ = span T₁`:
- always: `Pr[A(T₁) ∧ A(T₂)] ≤ Pr[A(T₁)] * a^{j - l}`;
- if `1 ≤ l < u` and `(u + 1) * L + u ≤ j`: `Pr[A(T₁) ∧ A(T₂)] ≤ Pr[A(T₁)] * a^{j - l} * P_L`. -/
private lemma prob_pair_hit_given_overlap {m n t j L u l : ℕ}
    (hj2 : 2 ≤ j) (hl1 : 1 ≤ l) (hlu_j : (u + 1) * L + u ≤ j)
    (T₁ T₂ : Fin j → Fin m → ZMod 2)
    (hT₁ : LinearIndependent (ZMod 2) T₁)
    (J : Finset (Fin j)) (hJcard : J.card = j - l)
    (hJ_ind : LinearIndependent (ZMod 2)
      (fun r : ↥J => Submodule.mkQ (Submodule.span (ZMod 2) (Set.range T₁)) (T₂ r.1)))
    (hJ_span : ∀ i : Fin j, T₂ i ∈ Submodule.span (ZMod 2) (Set.range T₁) ⊔
      Submodule.span (ZMod 2) ((fun r : ↥J => T₂ r.1) '' Set.univ)) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    ((Finset.univ.filter (fun G : BinGen m n =>
      ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
      ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) ≤
    (a ^ j * binReturnProb n t j) * a ^ (j - l) * (if l < u then binReturnProb n t L else 1) := by
  intro a
  let K := hammingBall (ZMod 2) n t
  let V₁ := Submodule.span (ZMod 2) (Set.range T₁)
  -- `Sum.elim T₁ (fun r : ↥J => T₂ r.1)` is linearly independent of size `j + (j - l)`!
  have hB_ind : LinearIndependent (ZMod 2) (Sum.elim T₁ (fun r : ↥J => T₂ r.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    rw [Fintype.sum_sum_type] at hf
    simp only [Sum.elim_inl, Sum.elim_inr] at hf
    have hq0 : ∑ r : ↥J, f (Sum.inr r) • Submodule.mkQ V₁ (T₂ r.1) = 0 := by
      have h1 := congrArg (Submodule.mkQ V₁) hf
      rw [map_zero, map_add, map_sum, map_sum] at h1
      have hV₁0 : ∑ i : Fin j, Submodule.mkQ V₁ (f (Sum.inl i) • T₁ i) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          rw [map_smul, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V₁).mpr (Submodule.subset_span ⟨i, rfl⟩), smul_zero]
      rw [hV₁0, zero_add] at h1
      simpa only [map_smul] using h1
    have hfJ : ∀ r : ↥J, f (Sum.inr r) = 0 := Fintype.linearIndependent_iff.mp hJ_ind _ hq0
    have hf1 : ∑ i : Fin j, f (Sum.inl i) • T₁ i = 0 := by
      have hJ0 : ∑ r : ↥J, f (Sum.inr r) • T₂ r.1 = 0 := Finset.sum_eq_zero fun r _ => by rw [hfJ r, zero_smul]
      rwa [hJ0, add_zero] at hf
    have hfT₁ := Fintype.linearIndependent_iff.mp hT₁ _ hf1
    intro x; cases x with
    | inl i => exact hfT₁ i
    | inr r => exact hfJ r
  -- Evaluation map `L_ev : BinGen m n →ₗ (Fin j ⊕ ↥J → Fin n → ZMod 2)` is surjective with uniform fibers!
  let L_ev : BinGen m n →ₗ[ZMod 2] (Fin j ⊕ ↥J → Fin n → ZMod 2) :=
    { toFun := fun G x => G (Sum.elim T₁ (fun r : ↥J => T₂ r.1) x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL_surj : Function.Surjective L_ev := fun Z => by
    obtain ⟨G, hG⟩ := exists_linMap_on_indep hB_ind Z
    exact ⟨G, funext hG⟩
  have hfib : ∀ Z, (Finset.univ.filter (fun G : BinGen m n => L_ev G = Z)).card = Fintype.card (LinearMap.ker L_ev) := by
    intro Z; obtain ⟨G₀, hG₀⟩ := hL_surj Z
    have hbij : (Finset.univ.filter (fun G : BinGen m n => L_ev G = Z)).card = (Finset.univ : Finset (LinearMap.ker L_ev)).card := by
      refine Finset.card_bij (fun G hG => ⟨G - G₀, by rw [LinearMap.mem_ker, map_sub, (mem_filter.mp hG).2, hG₀, sub_self]⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => sub_left_inj.mp (congrArg Subtype.val h))
        (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by rw [map_add, LinearMap.mem_ker.mp H.2, zero_add, hG₀]⟩, by ext; simp⟩)
    simpa using hbij
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L_ev) * (2 ^ n) ^ (j + (j - l)) := by
    have hpart : (Finset.univ : Finset (BinGen m n)) =
        (Finset.univ : Finset (Fin j ⊕ ↥J → Fin n → ZMod 2)).biUnion (fun Z => Finset.univ.filter (fun G => L_ev G = Z)) := by
      ext G; simp
    have h1 : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L_ev) * Fintype.card (Fin j ⊕ ↥J → Fin n → ZMod 2) := by
      calc Fintype.card (BinGen m n) = (Finset.univ : Finset (BinGen m n)).card := rfl
        _ = ∑ Z, (Finset.univ.filter (fun G => L_ev G = Z)).card := by
            conv_lhs => rw [hpart]
            rw [Finset.card_biUnion]
            intro Z₁ _ Z₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
            intro G h1 h2; exact hne (h1.symm.trans h2)
        _ = Fintype.card (LinearMap.ker L_ev) * Fintype.card (Fin j ⊕ ↥J → Fin n → ZMod 2) := by
            simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h1, Fintype.card_fun, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, hJcard, Fintype.card_fin, ZMod.card]
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L_ev) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
  -- Split into `l ≥ u` (bound trivially by `a^{j - l}`) and `l < u` (pigeonhole `w_*` with `k_* ≥ L` fresh basis vectors)!
  by_cases hlu : l < u
  · rw [if_pos hlu]
    -- Every `w ∈ V₁ ⊔ span {T₂ r : r ∈ J}` writes uniquely as `(∑ i, α_w i • T₁ i) + (∑ r : ↥J, β_w r • T₂ r.1)`!
    let bB := Module.Basis.span hB_ind
    have hmem_span : ∀ i : Fin j, T₂ i ∈ Submodule.span (ZMod 2) (Set.range (Sum.elim T₁ (fun r : ↥J => T₂ r.1))) := by
      intro i
      have h := hJ_span i
      rw [Submodule.mem_sup] at h
      rcases h with ⟨v₁, hv₁, v₂, hv₂, heq⟩
      rw [← heq]
      refine Submodule.add_mem _ (Submodule.span_mono ?_ hv₁) (Submodule.span_mono ?_ hv₂)
      · rintro _ ⟨k, rfl⟩; exact ⟨Sum.inl k, rfl⟩
      · rintro _ ⟨r, _, rfl⟩; exact ⟨Sum.inr r, rfl⟩
    let W_span := Submodule.span (ZMod 2) (Set.range (Sum.elim T₁ (fun r : ↥J => T₂ r.1)))
    let coord : W_span → Fin j ⊕ ↥J → ZMod 2 := fun w => bB.repr w
    have hcoord_sum : ∀ w : W_span, w.1 =
        (∑ i : Fin j, coord w (Sum.inl i) • T₁ i) + (∑ r : ↥J, coord w (Sum.inr r) • T₂ r.1) := fun w => by
      have h1 := bB.sum_repr w
      have h2 := congrArg Subtype.val h1
      rw [Submodule.coe_sum, Fintype.sum_sum_type] at h2
      simpa [coord, bB, Module.Basis.span_apply] using h2.symm
    -- Consider the `l + 1` candidate vectors `{T₂ i : i ∉ J} ∪ {∑_i T₂ i}` (represented as `Option ↥(Finset.univ \ J)`)!
    let Jc : Finset (Fin j) := Finset.univ \ J
    have hJc_card : Jc.card = l := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
      rw [Finset.card_univ, Fintype.card_fin] at h; dsimp [Jc]; omega
    let cand : Option ↥Jc → W_span := fun o =>
      match o with
      | none => ⟨∑ i : Fin j, T₂ i, Submodule.sum_mem _ fun i _ => hmem_span i⟩
      | some x => ⟨T₂ x.1, hmem_span x.1⟩
    -- Sum of `cand o` over all `o : Option ↥Jc` equals `∑ r : ↥J, T₂ r.1`!
    have hcand_sum : ∑ o : Option ↥Jc, (cand o : W_span) =
        ⟨∑ r : ↥J, T₂ r.1, Submodule.sum_mem _ fun r _ => Submodule.subset_span ⟨Sum.inr r, rfl⟩⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum, Fintype.sum_option]
      dsimp [cand]
      have hsplit : (∑ i : Fin j, T₂ i) = (∑ i ∈ J, T₂ i) + (∑ i ∈ Jc, T₂ i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ J)]
      rw [hsplit, Finset.sum_attach Jc (fun i => T₂ i), Finset.sum_attach J (fun i => T₂ i)]
      funext k; simp only [Pi.add_apply]
      have hz2 : ∀ a b : ZMod 2, (a + b) + b = a := by decide
      exact hz2 _ _
    -- Therefore for every `r : ↥J`, `∑ o : Option ↥Jc, coord (cand o) (Sum.inr r) = 1`, so `∃ o, coord (cand o) (Sum.inr r) ≠ 0`!
    have hex_o : ∀ r : ↥J, ∃ o : Option ↥Jc, coord (cand o) (Sum.inr r) ≠ 0 := by
      intro r
      have hrepr : ∑ o : Option ↥Jc, coord (cand o) (Sum.inr r) = 1 := by
        have h1 : (bB.repr (∑ o : Option ↥Jc, cand o)) (Sum.inr r) =
            (bB.repr ⟨∑ r' : ↥J, T₂ r'.1, Submodule.sum_mem _ fun r' _ => Submodule.subset_span ⟨Sum.inr r', rfl⟩⟩) (Sum.inr r) := by
          rw [hcand_sum]
        have h2 : (⟨∑ r' : ↥J, T₂ r'.1, Submodule.sum_mem _ fun r' _ => Submodule.subset_span ⟨Sum.inr r', rfl⟩⟩ : W_span) =
            ∑ r' : ↥J, bB (Sum.inr r') := by
          apply Subtype.ext; rw [Submodule.coe_sum]; simp [bB, Module.Basis.span_apply]
        rw [h2, map_sum, map_sum] at h1
        have h1' : ∑ o : Option ↥Jc, coord (cand o) (Sum.inr r) =
            ∑ r' : ↥J, (bB.repr (bB (Sum.inr r'))) (Sum.inr r) := by
          simpa [coord] using h1
        have h3 : ∑ r' : ↥J, (bB.repr (bB (Sum.inr r'))) (Sum.inr r) = 1 := by
          rw [Finset.sum_eq_single r]
          · simp
          · intro r' _ hne
            rw [bB.repr_self, Finsupp.single_eq_of_ne (fun h => hne (Sum.inr.inj h.symm))]
          · intro h; exact absurd (mem_univ r) h
        exact h1'.trans h3
      by_contra hall; push_neg at hall
      have h0 : ∑ o : Option ↥Jc, coord (cand o) (Sum.inr r) = 0 := Finset.sum_eq_zero fun o _ => hall o
      rw [h0] at hrepr; exact (by decide : (0 : ZMod 2) ≠ 1) hrepr
    -- By pigeonhole, some `o_* : Option ↥Jc` has `S_* := {r : ↥J | coord (cand o_*) (Sum.inr r) ≠ 0}` of size `≥ L`!
    have hpigeon : ∃ o_star : Option ↥Jc, L ≤ (Finset.univ.filter (fun r : ↥J => coord (cand o_star) (Sum.inr r) ≠ 0)).card := by
      by_contra hall; push_neg at hall
      have hsum_le : ∑ o : Option ↥Jc, (Finset.univ.filter (fun r : ↥J => coord (cand o) (Sum.inr r) ≠ 0)).card ≤
          (l + 1) * (L - 1) := by
        calc _ ≤ ∑ _o : Option ↥Jc, (L - 1) := Finset.sum_le_sum fun o _ => by have := hall o; omega
          _ = (Fintype.card (Option ↥Jc)) * (L - 1) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ = (l + 1) * (L - 1) := by rw [Fintype.card_option, Fintype.card_coe, hJc_card]
      have hsum_ge : j - l ≤ ∑ o : Option ↥Jc, (Finset.univ.filter (fun r : ↥J => coord (cand o) (Sum.inr r) ≠ 0)).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        calc j - l = (Finset.univ : Finset ↥J).card := by rw [Finset.card_univ, Fintype.card_coe, hJcard]
          _ = ∑ _r : ↥J, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ ∑ r : ↥J, ∑ o : Option ↥Jc, if coord (cand o) (Sum.inr r) ≠ 0 then 1 else 0 := by
              refine Finset.sum_le_sum fun r _ => ?_
              rcases hex_o r with ⟨o₀, ho₀⟩
              have h1 := Finset.single_le_sum (f := fun o : Option ↥Jc => if coord (cand o) (Sum.inr r) ≠ 0 then 1 else 0)
                (fun _ _ => Nat.zero_le _) (mem_univ o₀)
              simpa [ho₀] using h1
      have hmul_le : (l + 1) * (L - 1) ≤ u * L := by
        have h1 : l + 1 ≤ u := hlu
        have h2 : L - 1 ≤ L := Nat.sub_le L 1
        exact Nat.mul_le_mul h1 h2
      have hup1 : (u + 1) * L = u * L + L := by ring
      omega
    rcases hpigeon with ⟨o_star, ho_star⟩
    let S_star : Finset ↥J := Finset.univ.filter (fun r : ↥J => coord (cand o_star) (Sum.inr r) ≠ 0)
    -- Every `G` in the event satisfies `L_ev G ∈ GoodZ`:
    -- (1) `∀ i, Z (inl i) ∈ K` and `∑ i, Z (inl i) ∈ K`;
    -- (2) `∀ r, Z (inr r) ∈ K`;
    -- (3) `(∑ i, α i • Z (inl i)) + (∑ r ∈ S_star, Z (inr r)) ∈ K`!
    let GoodZ := Finset.univ.filter (fun Z : Fin j ⊕ ↥J → Fin n → ZMod 2 =>
      ((∀ i, Z (Sum.inl i) ∈ K) ∧ (∑ i, Z (Sum.inl i)) ∈ K) ∧
      (∀ r : ↥J, Z (Sum.inr r) ∈ K) ∧
      ((∑ i : Fin j, coord (cand o_star) (Sum.inl i) • Z (Sum.inl i)) + ∑ r ∈ S_star, Z (Sum.inr r)) ∈ K)
    have hsub_ev : Finset.univ.filter (fun G : BinGen m n =>
          ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
          ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G)) ⊆
        GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L_ev G = Z)) := by
      intro G hG
      rcases (mem_filter.mp hG).2 with ⟨⟨h1, h1s⟩, ⟨h2, h2s⟩⟩
      refine Finset.mem_biUnion.mpr ⟨L_ev G, mem_filter.mpr ⟨mem_univ _, ⟨fun i => (mem_filter.mp (h1 i)).2.2, ?_⟩,
        fun r => (mem_filter.mp (h2 r.1)).2.2, ?_⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      · have hsum : ∑ i : Fin j, L_ev G (Sum.inl i) = G (∑ i : Fin j, T₁ i) := by rw [map_sum]; rfl
        rw [hsum]; exact (mem_filter.mp h1s).2.2
      · have hsum : (∑ i : Fin j, coord (cand o_star) (Sum.inl i) • L_ev G (Sum.inl i)) +
            ∑ r ∈ S_star, L_ev G (Sum.inr r) = G (cand o_star).1 := by
          rw [hcoord_sum (cand o_star), map_add, map_sum, map_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hz2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
            rcases hz2 (coord (cand o_star) (Sum.inr r)) with h0 | h1
            · simp [h0, L_ev]
            · simp [h1, L_ev]
        rw [hsum]
        cases o_star with
        | none => exact (mem_filter.mp h2s).2.2
        | some x => exact (mem_filter.mp (h2 x.1)).2.2
    -- Count `GoodZ` by conditioning on `Z|_{Fin j}` and `Z|_{J \ S_star}`, then using `binary_radial_monotonicity` on `S_star`!
    have hGood_card : (GoodZ.card : ℝ) ≤ (K.card : ℝ) ^ (j + (j - l)) * binReturnProb n t j * binReturnProb n t L := by
      let S1 := Finset.univ.filter (fun U₁ : Fin j → ↥K => (∑ i : Fin j, (U₁ i).1) ∈ K)
      let S_rem : Finset ↥J := Finset.univ \ S_star
      let S2 (U₁ : Fin j → ↥K) := Finset.univ.filter (fun U₂ : ↥S_star → ↥K =>
        (∑ r : ↥S_star, (U₂ r).1) + (∑ i : Fin j, coord (cand o_star) (Sum.inl i) • (U₁ i).1) ∈ K)
      have hcard_le : GoodZ.card ≤ (∑ U₁ ∈ S1, (S2 U₁).card) * Fintype.card (↥S_rem → ↥K) := by
        let Target := (S1.sigma S2) ×ˢ (Finset.univ : Finset (↥S_rem → ↥K))
        have hTcard : Target.card = (∑ U₁ ∈ S1, (S2 U₁).card) * Fintype.card (↥S_rem → ↥K) := by
          rw [Finset.card_product, Finset.card_sigma, Finset.card_univ]
        rw [← hTcard, ← Finset.card_attach (s := GoodZ)]
        refine Finset.card_le_card_of_injOn
          (fun Z => (⟨fun i : Fin j => ⟨Z.1 (Sum.inl i), (mem_filter.mp Z.2).2.1.1 i⟩,
                      fun r : ↥S_star => ⟨Z.1 (Sum.inr r.1), (mem_filter.mp Z.2).2.2.1 r.1⟩⟩,
                     fun r : ↥S_rem => ⟨Z.1 (Sum.inr r.1), (mem_filter.mp Z.2).2.2.1 r.1⟩)) ?_ ?_
        · intro Z _
          refine Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp Z.2).2.1.2⟩,
            mem_filter.mpr ⟨mem_univ _, ?_⟩⟩, mem_univ _⟩
          have h := (mem_filter.mp Z.2).2.2.2
          rw [add_comm] at h
          convert h using 1; congr 1
          exact (Finset.sum_attach S_star (fun r => Z.1 (Sum.inr r)))
        · intro Z₁ _ Z₂ _ h
          apply Subtype.ext; funext x
          have h1 := congrArg Sigma.fst (congrArg Prod.fst h)
          have h2 := eq_of_heq (Sigma.ext_iff.mp (congrArg Prod.fst h)).2
          have h3 := congrArg Prod.snd h
          cases x with
          | inl i => exact congrArg Subtype.val (congrFun h1 i)
          | inr r =>
            by_cases hr : r ∈ S_star
            · exact congrArg Subtype.val (congrFun h2 ⟨r, hr⟩)
            · exact congrArg Subtype.val (congrFun h3 ⟨r, Finset.mem_sdiff.mpr ⟨mem_univ _, hr⟩⟩)
      -- Bound `(S2 U₁).card ≤ K.card^{|S_star|} * P_{|S_star|} ≤ K.card^{|S_star|} * P_L`!
      have hP_dec : binReturnProb n t S_star.card ≤ binReturnProb n t L := by
        have hstep := (binary_radial_monotonicity n t).2.1
        have hd : ∀ d, binReturnProb n t (L + d) ≤ binReturnProb n t L := fun d => by
          induction d with
          | zero => simp
          | succ d ih => exact (hstep (L + d)).trans ih
        have h := hd (S_star.card - L); rwa [Nat.add_sub_cancel' ho_star] at h
      have hS2_le : ∀ U₁ : Fin j → ↥K, ((S2 U₁).card : ℝ) ≤ (K.card : ℝ) ^ S_star.card * binReturnProb n t L := by
        intro U₁
        let eS : Fin S_star.card ≃ ↥S_star := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
        let z := ∑ i : Fin j, coord (cand o_star) (Sum.inl i) • (U₁ i).1
        have hbij : (S2 U₁).card = (Finset.univ.filter (fun U : Fin S_star.card → ↥K => (∑ r, (U r).1) + z ∈ K)).card := by
          refine Finset.card_bij (fun U₂ _ => fun r => U₂ (eS r))
            (fun U₂ hU₂ => mem_filter.mpr ⟨mem_univ _, by
              have h := (mem_filter.mp hU₂).2; rwa [← Equiv.sum_comp eS (fun r : ↥S_star => (U₂ r).1)] at h⟩)
            (fun U₂ _ U₂' _ h => funext fun r => by simpa using congrFun h (eS.symm r))
            (fun U hU => ⟨fun r => U (eS.symm r), mem_filter.mpr ⟨mem_univ _, by
              have h := (mem_filter.mp hU).2
              rwa [Equiv.sum_comp eS.symm (fun r => (U r).1)]⟩, by funext r; simp⟩)
        have hmono := (binary_radial_monotonicity n t).1 S_star.card z
        unfold binShiftedReturnProb at hmono
        rw [div_le_iff₀ (pow_pos hK_pos _)] at hmono
        rw [hbij]
        exact (hmono.trans (mul_le_mul_of_nonneg_right hP_dec (pow_nonneg (le_of_lt hK_pos) _))).trans_eq (mul_comm _ _)
      have hS1_eq : (S1.card : ℝ) = (K.card : ℝ) ^ j * binReturnProb n t j := by
        rw [binReturnProb_eq_card_odd]; dsimp only [S1, K]
        rw [mul_div_cancel₀ _ (pow_ne_zero j (ne_of_gt hK_pos))]
      have hrem_card : S_star.card + S_rem.card = j - l := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S_star)
        rw [Finset.card_univ, Fintype.card_coe, hJcard] at h; exact (add_comm _ _).trans h
      have hcast : (GoodZ.card : ℝ) ≤ (∑ U₁ ∈ S1, ((S2 U₁).card : ℝ)) * (K.card : ℝ) ^ S_rem.card := by
        have h1 : (GoodZ.card : ℝ) ≤ (∑ U₁ ∈ S1, ((S2 U₁).card : ℝ)) * (Fintype.card (↥S_rem → ↥K) : ℝ) := by
          exact_mod_cast hcard_le
        rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at h1; push_cast at h1; exact h1
      calc (GoodZ.card : ℝ)
          ≤ (∑ U₁ ∈ S1, ((S2 U₁).card : ℝ)) * (K.card : ℝ) ^ S_rem.card := hcast
        _ ≤ ((S1.card : ℝ) * ((K.card : ℝ) ^ S_star.card * binReturnProb n t L)) * (K.card : ℝ) ^ S_rem.card := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ∑ U₁ ∈ S1, ((S2 U₁).card : ℝ) ≤ ∑ _U₁ ∈ S1, ((K.card : ℝ) ^ S_star.card * binReturnProb n t L) :=
                  Finset.sum_le_sum fun U₁ _ => hS2_le U₁
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (K.card : ℝ) ^ j * ((K.card : ℝ) ^ S_star.card * (K.card : ℝ) ^ S_rem.card) * binReturnProb n t j * binReturnProb n t L := by
            rw [hS1_eq]; ring
        _ = (K.card : ℝ) ^ (j + (j - l)) * binReturnProb n t j * binReturnProb n t L := by
            rw [← pow_add, hrem_card, ← pow_add]
    have hnum_le : ((Finset.univ.filter (fun G : BinGen m n =>
          ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
          ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card : ℝ) ≤
        (Fintype.card (LinearMap.ker L_ev) : ℝ) * (GoodZ.card : ℝ) := by
      have hbi : (GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L_ev G = Z))).card =
          Fintype.card (LinearMap.ker L_ev) * GoodZ.card := by
        rw [Finset.card_biUnion]
        · simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro Z₁ _ Z₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
          intro G h1 h2; exact hne (h1.symm.trans h2)
      exact_mod_cast (Finset.card_le_card hsub_ev).trans_eq hbi
    rw [htot]; push_cast
    calc _ ≤ ((Fintype.card (LinearMap.ker L_ev) : ℝ) * (GoodZ.card : ℝ)) /
            ((Fintype.card (LinearMap.ker L_ev) : ℝ) * ((2 : ℝ) ^ n) ^ (j + (j - l))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (GoodZ.card : ℝ) / ((2 : ℝ) ^ n) ^ (j + (j - l)) := mul_div_mul_left _ _ (ne_of_gt hker_pos)
      _ ≤ ((K.card : ℝ) ^ (j + (j - l)) * binReturnProb n t j * binReturnProb n t L) / ((2 : ℝ) ^ n) ^ (j + (j - l)) :=
          div_le_div_of_nonneg_right hGood_card (by positivity)
      _ = (a ^ j * binReturnProb n t j) * a ^ (j - l) * binReturnProb n t L := by
          dsimp [a, K]; rw [pow_add, pow_add, div_pow, div_pow]; ring
  · rw [if_neg hlu, mul_one]
    -- `l ≥ u`: simply require `A(T₁)` and `∀ r : ↥J, G (T₂ r.1) ∈ K`!
    let GoodZ := Finset.univ.filter (fun Z : Fin j ⊕ ↥J → Fin n → ZMod 2 =>
      ((∀ i, Z (Sum.inl i) ∈ K) ∧ (∑ i, Z (Sum.inl i)) ∈ K) ∧ (∀ r : ↥J, Z (Sum.inr r) ∈ K))
    have hsub_ev : Finset.univ.filter (fun G : BinGen m n =>
          ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
          ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G)) ⊆
        GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L_ev G = Z)) := by
      intro G hG
      rcases (mem_filter.mp hG).2 with ⟨⟨h1, h1s⟩, ⟨h2, _⟩⟩
      refine Finset.mem_biUnion.mpr ⟨L_ev G, mem_filter.mpr ⟨mem_univ _, ⟨fun i => (mem_filter.mp (h1 i)).2.2, ?_⟩,
        fun r => (mem_filter.mp (h2 r.1)).2.2⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
      have hsum : ∑ i : Fin j, L_ev G (Sum.inl i) = G (∑ i : Fin j, T₁ i) := by rw [map_sum]; rfl
      rw [hsum]; exact (mem_filter.mp h1s).2.2
    have hGood_card : (GoodZ.card : ℝ) = (K.card : ℝ) ^ (j + (j - l)) * binReturnProb n t j := by
      let S1 := Finset.univ.filter (fun U₁ : Fin j → ↥K => (∑ i : Fin j, (U₁ i).1) ∈ K)
      have hbij : GoodZ.card = S1.card * Fintype.card (↥J → ↥K) := by
        rw [← Finset.card_univ (α := ↥J → ↥K), ← Finset.card_product]
        refine Finset.card_bij
          (fun Z hZ => (fun i : Fin j => ⟨Z (Sum.inl i), (mem_filter.mp hZ).2.1.1 i⟩,
                        fun r : ↥J => ⟨Z (Sum.inr r), (mem_filter.mp hZ).2.2 r⟩))
          (fun Z hZ => Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2.1.2⟩, mem_univ _⟩)
          (fun Z₁ _ Z₂ _ h => funext fun x => by
            cases x with
            | inl i => exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
            | inr r => exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) r))
          (fun ⟨U₁, U₂⟩ hU => ⟨Sum.elim (fun i => (U₁ i).1) (fun r => (U₂ r).1),
            mem_filter.mpr ⟨mem_univ _, ⟨fun i => (U₁ i).2, (mem_filter.mp (Finset.mem_product.mp hU).1).2⟩, fun r => (U₂ r).2⟩,
            by ext x <;> rfl⟩)
      have hS1_eq : (S1.card : ℝ) = (K.card : ℝ) ^ j * binReturnProb n t j := by
        rw [binReturnProb_eq_card_odd]; dsimp only [S1, K]
        rw [mul_div_cancel₀ _ (pow_ne_zero j (ne_of_gt hK_pos))]
      rw [hbij, Nat.cast_mul, hS1_eq, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hJcard]
      push_cast; rw [pow_add]; ring
    have hnum_le : ((Finset.univ.filter (fun G : BinGen m n =>
          ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
          ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card : ℝ) ≤
        (Fintype.card (LinearMap.ker L_ev) : ℝ) * (GoodZ.card : ℝ) := by
      have hbi : (GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L_ev G = Z))).card =
          Fintype.card (LinearMap.ker L_ev) * GoodZ.card := by
        rw [Finset.card_biUnion]
        · simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro Z₁ _ Z₂ _ hne
          simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
          intro G h1 h2; exact hne (h1.symm.trans h2)
      exact_mod_cast (Finset.card_le_card hsub_ev).trans_eq hbi
    rw [htot]; push_cast
    calc _ ≤ ((Fintype.card (LinearMap.ker L_ev) : ℝ) * (GoodZ.card : ℝ)) /
            ((Fintype.card (LinearMap.ker L_ev) : ℝ) * ((2 : ℝ) ^ n) ^ (j + (j - l))) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
      _ = (GoodZ.card : ℝ) / ((2 : ℝ) ^ n) ^ (j + (j - l)) := mul_div_mul_left _ _ (ne_of_gt hker_pos)
      _ = (a ^ j * binReturnProb n t j) * a ^ (j - l) := by
          rw [hGood_card]; dsimp [a, K]; rw [pow_add, pow_add, div_pow, div_pow]; ring

/-- Exact independence for two linearly independent `j`-tuples `(T₁, T₂)` whose spans intersect
trivially (`V₁ ⊓ V₂ = ⊥`): `Pr[A(T₁) ∧ A(T₂)] = (a^j * P_j)^2`. -/
private lemma prob_pair_hit_disjoint {m n t j : ℕ} (hj2 : 2 ≤ j)
    (T₁ T₂ : Fin j → Fin m → ZMod 2)
    (hT₁ : LinearIndependent (ZMod 2) T₁) (hT₂ : LinearIndependent (ZMod 2) T₂)
    (hdisj : Submodule.span (ZMod 2) (Set.range T₁) ⊓ Submodule.span (ZMod 2) (Set.range T₂) = ⊥) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    ((Finset.univ.filter (fun G : BinGen m n =>
      ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
      ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card : ℝ) /
      (Fintype.card (BinGen m n) : ℝ) = (a ^ j * binReturnProb n t j) ^ 2 := by
  intro a
  let K := hammingBall (ZMod 2) n t
  have hB_ind : LinearIndependent (ZMod 2) (Sum.elim T₁ T₂) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    rw [Fintype.sum_sum_type] at hf
    simp only [Sum.elim_inl, Sum.elim_inr] at hf
    let u₁ := ∑ i : Fin j, f (Sum.inl i) • T₁ i
    let u₂ := ∑ i : Fin j, f (Sum.inr i) • T₂ i
    have hu₁_mem : u₁ ∈ Submodule.span (ZMod 2) (Set.range T₁) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu₂_mem : u₂ ∈ Submodule.span (ZMod 2) (Set.range T₂) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hu_eq : u₁ = u₂ := by
      funext r; have hr := congrFun hf r
      simp only [Pi.add_apply, Pi.zero_apply] at hr
      exact (by decide : ∀ x y : ZMod 2, x + y = 0 → x = y) _ _ hr
    have hu₁_bot : u₁ ∈ (⊥ : Submodule (ZMod 2) (Fin m → ZMod 2)) := by
      rw [← hdisj]; exact ⟨hu₁_mem, hu_eq ▸ hu₂_mem⟩
    have hu₁_0 : u₁ = 0 := (Submodule.mem_bot (ZMod 2)).mp hu₁_bot
    have hu₂_0 : u₂ = 0 := hu_eq.symm.trans hu₁_0
    intro x
    cases x with
    | inl i => exact Fintype.linearIndependent_iff.mp hT₁ _ hu₁_0 i
    | inr i => exact Fintype.linearIndependent_iff.mp hT₂ _ hu₂_0 i
  let L_ev : BinGen m n →ₗ[ZMod 2] (Fin j ⊕ Fin j → Fin n → ZMod 2) :=
    { toFun := fun G x => G (Sum.elim T₁ T₂ x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hL_surj : Function.Surjective L_ev := fun Z => by
    obtain ⟨G, hG⟩ := exists_linMap_on_indep hB_ind Z
    exact ⟨G, funext hG⟩
  have hfib : ∀ Z : Fin j ⊕ Fin j → Fin n → ZMod 2,
      (Finset.univ.filter (fun G : BinGen m n => L_ev G = Z)).card = Fintype.card (LinearMap.ker L_ev) := by
    intro Z
    obtain ⟨G₀, hG₀⟩ := hL_surj Z
    have hbij : (Finset.univ.filter (fun G : BinGen m n => L_ev G = Z)).card =
        (Finset.univ : Finset (LinearMap.ker L_ev)).card := by
      refine Finset.card_bij (fun G hG => ⟨G - G₀, by rw [LinearMap.mem_ker, map_sub, (mem_filter.mp hG).2, hG₀, sub_self]⟩)
        (fun _ _ => mem_univ _)
        (fun G₁ _ G₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
        (fun H _ => ⟨H.1 + G₀, mem_filter.mpr ⟨mem_univ _, by rw [map_add, LinearMap.mem_ker.mp H.2, zero_add, hG₀]⟩, by ext; simp⟩)
    simpa using hbij
  have htot : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L_ev) * ((2 ^ n) ^ j) ^ 2 := by
    have hpart : (Finset.univ : Finset (BinGen m n)) =
        (Finset.univ : Finset (Fin j ⊕ Fin j → Fin n → ZMod 2)).biUnion (fun Z => Finset.univ.filter (fun G => L_ev G = Z)) := by
      ext G; simp
    have h1 : Fintype.card (BinGen m n) = Fintype.card (LinearMap.ker L_ev) * Fintype.card (Fin j ⊕ Fin j → Fin n → ZMod 2) := by
      calc Fintype.card (BinGen m n) = (Finset.univ : Finset (BinGen m n)).card := rfl
        _ = ∑ Z : Fin j ⊕ Fin j → Fin n → ZMod 2, (Finset.univ.filter (fun G => L_ev G = Z)).card := by
            conv_lhs => rw [hpart]
            apply Finset.card_biUnion
            intro Z₁ _ Z₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro G h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        _ = Fintype.card (LinearMap.ker L_ev) * Fintype.card (Fin j ⊕ Fin j → Fin n → ZMod 2) := by
            simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    rw [h1, Fintype.card_fun, Fintype.card_sum, Fintype.card_fun, ZMod.card, pow_add, sq]
    simp_rw [Fintype.card_fin]
  let GoodZ := Finset.univ.filter (fun Z : Fin j ⊕ Fin j → Fin n → ZMod 2 =>
    ((∀ i, Z (Sum.inl i) ∈ K) ∧ (∑ i, Z (Sum.inl i)) ∈ K) ∧
    ((∀ i, Z (Sum.inr i) ∈ K) ∧ (∑ i, Z (Sum.inr i)) ∈ K))
  have hT₁_ne0 : ∀ i, T₁ i ≠ 0 := fun i => hT₁.ne_zero i
  have hT₂_ne0 : ∀ i, T₂ i ≠ 0 := fun i => hT₂.ne_zero i
  have hsum₁_ne0 : (∑ i : Fin j, T₁ i) ≠ 0 := fun h0 =>
    (by decide : (1 : ZMod 2) ≠ 0) (Fintype.linearIndependent_iff.mp hT₁ (fun _ => 1) (by simpa using h0) ⟨0, by omega⟩)
  have hsum₂_ne0 : (∑ i : Fin j, T₂ i) ≠ 0 := fun h0 =>
    (by decide : (1 : ZMod 2) ≠ 0) (Fintype.linearIndependent_iff.mp hT₂ (fun _ => 1) (by simpa using h0) ⟨0, by omega⟩)
  have hev : Finset.univ.filter (fun G : BinGen m n =>
        ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
        ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G)) =
      GoodZ.biUnion (fun Z => Finset.univ.filter (fun G => L_ev G = Z)) := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, GoodZ, binHits]
    constructor
    · rintro ⟨⟨h1, _, h1s⟩, ⟨h2, _, h2s⟩⟩
      refine ⟨L_ev G, ⟨⟨fun i => (h1 i).2, ?_⟩, ⟨fun i => (h2 i).2, ?_⟩⟩, rfl⟩
      · have : ∑ i, L_ev G (Sum.inl i) = G (∑ i, T₁ i) := by rw [map_sum]; rfl
        rwa [this]
      · have : ∑ i, L_ev G (Sum.inr i) = G (∑ i, T₂ i) := by rw [map_sum]; rfl
        rwa [this]
    · rintro ⟨Z, ⟨⟨h1, h1s⟩, ⟨h2, h2s⟩⟩, rfl⟩
      refine ⟨⟨fun i => ⟨hT₁_ne0 i, h1 i⟩, hsum₁_ne0, ?_⟩, ⟨fun i => ⟨hT₂_ne0 i, h2 i⟩, hsum₂_ne0, ?_⟩⟩
      · have : G (∑ i, T₁ i) = ∑ i, L_ev G (Sum.inl i) := by rw [map_sum]; rfl
        rwa [this]
      · have : G (∑ i, T₂ i) = ∑ i, L_ev G (Sum.inr i) := by rw [map_sum]; rfl
        rwa [this]
  have hGood_card : (GoodZ.card : ℝ) = ((K.card : ℝ) ^ j * binReturnProb n t j) ^ 2 := by
    let S1 := Finset.univ.filter (fun U : Fin j → ↥K => (∑ i : Fin j, (U i).1) ∈ K)
    have hbij : GoodZ.card = S1.card * S1.card := by
      rw [← Finset.card_product]
      refine Finset.card_bij
        (fun Z hZ => (fun i : Fin j => ⟨Z (Sum.inl i), (mem_filter.mp hZ).2.1.1 i⟩,
                      fun i : Fin j => ⟨Z (Sum.inr i), (mem_filter.mp hZ).2.2.1 i⟩))
        (fun Z hZ => Finset.mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2.1.2⟩,
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hZ).2.2.2⟩⟩)
        (fun Z₁ _ Z₂ _ h => funext fun x => by
          cases x with
          | inl i => exact congrArg Subtype.val (congrFun (congrArg Prod.fst h) i)
          | inr i => exact congrArg Subtype.val (congrFun (congrArg Prod.snd h) i))
        (fun ⟨U₁, U₂⟩ hU => ⟨Sum.elim (fun i => (U₁ i).1) (fun i => (U₂ i).1),
          mem_filter.mpr ⟨mem_univ _, ⟨fun i => (U₁ i).2, (mem_filter.mp (Finset.mem_product.mp hU).1).2⟩,
            ⟨fun i => (U₂ i).2, (mem_filter.mp (Finset.mem_product.mp hU).2).2⟩⟩,
          by ext x <;> rfl⟩)
    have hK_pos : (0 : ℝ) < (K.card : ℝ) := by exact_mod_cast card_hammingBall_pos (F := ZMod 2) n t
    have hS1_eq : (S1.card : ℝ) = (K.card : ℝ) ^ j * binReturnProb n t j := by
      rw [binReturnProb_eq_card_odd]; dsimp only [S1, K]
      rw [mul_div_cancel₀ _ (pow_ne_zero j (ne_of_gt hK_pos))]
    rw [hbij, Nat.cast_mul, hS1_eq, sq]
  have hcard : (Finset.univ.filter (fun G : BinGen m n =>
        ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
        ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card =
      Fintype.card (LinearMap.ker L_ev) * GoodZ.card := by
    rw [hev, Finset.card_biUnion]
    · simp_rw [hfib, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro Z₁ _ Z₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left, mem_filter, mem_univ, true_and]
      intro G h1 h2; exact hne (h1.symm.trans h2)
  have hker_pos : (0 : ℝ) < (Fintype.card (LinearMap.ker L_ev) : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [hcard, htot]; push_cast
  rw [mul_div_mul_left _ _ (ne_of_gt hker_pos), hGood_card]
  dsimp [a, K]; ring

/-- Given `V₁` of dimension `j` and a linearly independent `j`-tuple `T₂` with
`finrank (V₁ ⊓ span T₂) = l`, there exists `J ⊆ Fin j` of cardinality `j - l` whose quotient
images `{mkQ V₁ (T₂ r) : r ∈ J}` are linearly independent and span `T₂` modulo `V₁`. -/
private lemma exists_quotient_basis_subset {m j l : ℕ}
    (V₁ : Submodule (ZMod 2) (Fin m → ZMod 2))
    (T₂ : Fin j → Fin m → ZMod 2) (hT₂ : LinearIndependent (ZMod 2) T₂)
    (hl : Module.finrank (ZMod 2) ↥(V₁ ⊓ Submodule.span (ZMod 2) (Set.range T₂)) = l) :
    ∃ J : Finset (Fin j), J.card = j - l ∧
      LinearIndependent (ZMod 2) (fun r : ↥J => Submodule.mkQ V₁ (T₂ r.1)) ∧
      ∀ i : Fin j, T₂ i ∈ V₁ ⊔ Submodule.span (ZMod 2) ((fun r : ↥J => T₂ r.1) '' Set.univ) := by
  let V₂ := Submodule.span (ZMod 2) (Set.range T₂)
  let Q := Submodule.mkQ V₁
  let qv : Fin j → ((Fin m → ZMod 2) ⧸ V₁) := fun i => Q (T₂ i)
  -- Pick a maximal linearly independent subset `J ⊆ Fin j` for `qv`!
  let Good := (Finset.univ : Finset (Fin j)).powerset.filter (fun J : Finset (Fin j) =>
    LinearIndependent (ZMod 2) (fun r : ↥J => qv r.1))
  have hGood_ne : Good.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), linearIndependent_empty_type⟩⟩
  obtain ⟨J, hJmem, hJmax⟩ := Finset.exists_max_image Good Finset.card hGood_ne
  have hJ_ind : LinearIndependent (ZMod 2) (fun r : ↥J => qv r.1) := (mem_filter.mp hJmem).2
  -- By maximality, every `qv i` lies in `span {qv r | r ∈ J}`!
  have hspan_q : ∀ i : Fin j, qv i ∈ Submodule.span (ZMod 2) (Set.range (fun r : ↥J => qv r.1)) := by
    intro i
    by_cases hiJ : i ∈ J
    · exact Submodule.subset_span ⟨⟨i, hiJ⟩, rfl⟩
    · by_contra hnot
      -- Then `insert i J` would be linearly independent of strictly larger cardinality!
      have hins_ind : LinearIndependent (ZMod 2) (fun r : ↥(insert i J) => qv r.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hci : c ⟨i, mem_insert_self i J⟩ = 0 := by
          by_contra hne
          have h1 : c ⟨i, mem_insert_self i J⟩ = 1 :=
            (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) _ |>.resolve_left hne
          have hsplit : ∑ r : ↥(insert i J), c r • qv r.1 =
              c ⟨i, mem_insert_self i J⟩ • qv i +
              ∑ r : ↥J, c ⟨r.1, mem_insert_of_mem r.2⟩ • qv r.1 := by
            have h1' : ∑ r : ↥(insert i J), c r • qv r.1 =
                ∑ x ∈ insert i J, if hx : x ∈ insert i J then c ⟨x, hx⟩ • qv x else 0 := by
              rw [Finset.univ_eq_attach, ← Finset.sum_attach (insert i J) (fun x => if hx : x ∈ insert i J then c ⟨x, hx⟩ • qv x else 0)]
              exact Finset.sum_congr rfl fun x _ => by simp [x.2]
            rw [h1', Finset.sum_insert hiJ, dif_pos (mem_insert_self i J)]
            congr 1
            rw [Finset.univ_eq_attach, ← Finset.sum_attach J (fun x => if hx : x ∈ insert i J then c ⟨x, hx⟩ • qv x else 0)]
            exact Finset.sum_congr rfl fun x _ => by simp [mem_insert_of_mem x.2]
          rw [hsplit, h1, one_smul] at hc
          have hqi_eq : qv i = ∑ r : ↥J, c ⟨r.1, mem_insert_of_mem r.2⟩ • qv r.1 := by
            have hneg := eq_neg_of_add_eq_zero_left hc
            -- In `ZMod 2`-vector space, `-v = v`!
            have htwo : ∀ v : (Fin m → ZMod 2) ⧸ V₁, -v = v := fun v => by
              have h0 : v + v = 0 := by
                have := add_smul (1 : ZMod 2) (1 : ZMod 2) v
                rw [show (1 : ZMod 2) + 1 = 0 by decide, zero_smul, one_smul] at this
                exact this.symm
              exact eq_neg_of_add_eq_zero_left h0 |>.symm
            rw [hneg, htwo]
          apply hnot; rw [hqi_eq]
          exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
        have hsumJ : ∑ r : ↥J, c ⟨r.1, mem_insert_of_mem r.2⟩ • qv r.1 = 0 := by
          have hsplit : ∑ r : ↥(insert i J), c r • qv r.1 =
              c ⟨i, mem_insert_self i J⟩ • qv i +
              ∑ r : ↥J, c ⟨r.1, mem_insert_of_mem r.2⟩ • qv r.1 := by
            have h1' : ∑ r : ↥(insert i J), c r • qv r.1 =
                ∑ x ∈ insert i J, if hx : x ∈ insert i J then c ⟨x, hx⟩ • qv x else 0 := by
              rw [Finset.univ_eq_attach, ← Finset.sum_attach (insert i J) (fun x => if hx : x ∈ insert i J then c ⟨x, hx⟩ • qv x else 0)]
              exact Finset.sum_congr rfl fun x _ => by simp [x.2]
            rw [h1', Finset.sum_insert hiJ, dif_pos (mem_insert_self i J)]
            congr 1
            rw [Finset.univ_eq_attach, ← Finset.sum_attach J (fun x => if hx : x ∈ insert i J then c ⟨x, hx⟩ • qv x else 0)]
            exact Finset.sum_congr rfl fun x _ => by simp [mem_insert_of_mem x.2]
          rw [hsplit, hci, zero_smul, zero_add] at hc
          exact hc
        have hJ0 := Fintype.linearIndependent_iff.mp hJ_ind _ hsumJ
        intro r
        rcases Finset.mem_insert.mp r.2 with hri | hrJ
        · have : r = ⟨i, mem_insert_self i J⟩ := Subtype.ext hri
          rwa [this]
        · exact hJ0 ⟨r.1, hrJ⟩
      have hins_mem : insert i J ∈ Good := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hins_ind⟩
      have hle := hJmax (insert i J) hins_mem
      rw [Finset.card_insert_of_notMem hiJ] at hle
      omega
  -- Hence `span (range (qv|_J)) = V₂.map Q`, whose finrank equals `finrank V₂ - finrank (V₁ ⊓ V₂) = j - l`!
  have hspan_eq : Submodule.span (ZMod 2) (Set.range (fun r : ↥J => qv r.1)) = Submodule.map Q V₂ := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
      exact Submodule.mem_map.mpr ⟨T₂ r.1, Submodule.subset_span ⟨r.1, rfl⟩, rfl⟩
    · rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact hspan_q i
  have hJ_card : J.card = j - l := by
    have h1 : Module.finrank (ZMod 2) ↥(Submodule.map Q V₂) = J.card := by
      rw [← hspan_eq, finrank_span_eq_card hJ_ind, Fintype.card_coe]
    have h2 := LinearMap.finrank_range_add_finrank_ker (Q.comp V₂.subtype)
    have hrng : LinearMap.range (Q.comp V₂.subtype) = Submodule.map Q V₂ := by
      ext z; simp [Submodule.mem_map]
    have hker : Module.finrank (ZMod 2) ↥(LinearMap.ker (Q.comp V₂.subtype)) = l := by
      rw [← hl]
      have hle_eq : LinearMap.ker (Q.comp V₂.subtype) = Submodule.comap V₂.subtype (V₁ ⊓ V₂) := by
        ext ⟨x, hx⟩; simp [Q, Submodule.ker_mkQ, hx]
      rw [hle_eq]
      exact (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_right))
    have hV₂ : Module.finrank (ZMod 2) ↥V₂ = j := by
      rw [finrank_span_eq_card hT₂, Fintype.card_fin]
    rw [hrng, h1, hker, hV₂] at h2
    omega
  refine ⟨J, hJ_card, hJ_ind, fun i => ?_⟩
  have hqi := hspan_q i
  have hmap : Set.range (fun r : ↥J => qv r.1) = Q '' ((fun r : ↥J => T₂ r.1) '' Set.univ) := by
    ext z; simp [qv]
  rw [hmap, ← Submodule.map_span] at hqi
  rcases Submodule.mem_map.mp hqi with ⟨u, hu, huy⟩
  have hsubV₁ : T₂ i - u ∈ V₁ := (Submodule.Quotient.mk_eq_zero V₁).mp (by
    change Q (T₂ i - u) = 0; rw [map_sub, huy, sub_self])
  have heq : T₂ i = (T₂ i - u) + u := by abel
  rw [heq]; exact Submodule.add_mem_sup hsubV₁ hu

set_option maxHeartbeats 1600000 in
/-- **Second-moment ratio bound for odd circuits:**
Let `X(G)` count ordered linearly independent `j`-tuples `T` in `𝔽_2^m` with `T i ∈ S(G)` and
`∑ i, T i ∈ S(G)`. Whenever `2 ≤ j`, `(u + 1) * L + u ≤ j`, and `j * 2^j ≤ 2^(m - 1)` (`m ≥ 1`),
`Pr[X = 0] ≤ ∑_{l=1}^j 2 * C(j, l) * 2^{(2j - l) l} * (2^m * a)^{-l} * (if l < u then P_L / P_j else 1 / P_j)`. -/
lemma odd_circuit_second_moment_bound {m n t j L u : ℕ}
    (hm1 : 1 ≤ m) (hj2 : 2 ≤ j) (hlu_j : (u + 1) * L + u ≤ j)
    (hjm : (j : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m / 2) :
    let a : ℝ := ((hammingBall (ZMod 2) n t).card : ℝ) / (2 : ℝ) ^ n
    let Ind := Finset.univ.filter (fun T : Fin j → Fin m → ZMod 2 => LinearIndependent (ZMod 2) T)
    let X (G : BinGen m n) : ℕ :=
      (Ind.filter (fun T => (∀ i, T i ∈ binHits t G) ∧ (∑ i, T i) ∈ binHits t G)).card
    ((Finset.univ.filter (fun G : BinGen m n => X G = 0)).card : ℝ) / (Fintype.card (BinGen m n) : ℝ) ≤
      ∑ l ∈ Finset.Icc 1 j,
        2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ m * a)⁻¹ ^ l *
          ((if l < u then binReturnProb n t L else 1) / binReturnProb n t j) := by
  intro a Ind X
  have ha_pos : 0 < a :=
    div_pos (Nat.cast_pos.mpr (card_hammingBall_pos (F := ZMod 2) n t)) (pow_pos two_pos n)
  have hPj_pos : 0 < binReturnProb n t j := lt_of_lt_of_le ha_pos ((binary_radial_monotonicity n t).2.2 j)
  have htot_pos : (0 : ℝ) < (Fintype.card (BinGen m n) : ℝ) := by exact_mod_cast Fintype.card_pos
  -- Lower bound `Ind.card ≥ (1/2) * (2^m)^j` (from `∏_{i < j} (1 - 2^i / 2^m) ≥ 1 - j * 2^j / 2^m ≥ 1/2`)!
  have hInd_lb : ((2 : ℝ) ^ m) ^ j / 2 ≤ (Ind.card : ℝ) := by
    have hcard := card_indep_tuples m j
    have hprod_ge : ((2 : ℝ) ^ m) ^ j / 2 ≤ ∏ i ∈ range j, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
      have hfactor : ∏ i ∈ range j, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) =
          ((2 : ℝ) ^ m) ^ j * ∏ i ∈ range j, (1 - (2 : ℝ) ^ i / (2 : ℝ) ^ m) := by
        rw [show ((2 : ℝ) ^ m) ^ j = ∏ _i ∈ range j, (2 : ℝ) ^ m by simp, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        field_simp [ne_of_gt (pow_pos (two_pos : (0 : ℝ) < 2) m)]
      rw [hfactor]
      have hbern : ∀ k : ℕ, k ≤ j →
          1 - ∑ i ∈ range k, (2 : ℝ) ^ i / (2 : ℝ) ^ m ≤ ∏ i ∈ range k, (1 - (2 : ℝ) ^ i / (2 : ℝ) ^ m) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, Finset.sum_range_succ]
          have hprev := ih (by omega)
          have hk_le : (2 : ℝ) ^ k / (2 : ℝ) ^ m ≤ 1 := by
            rw [div_le_one (pow_pos two_pos m)]
            have h1 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
            have h2 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
            nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j]
          have hsum_nn : 0 ≤ ∑ i ∈ range k, (2 : ℝ) ^ i / (2 : ℝ) ^ m :=
            Finset.sum_nonneg fun i _ => by positivity
          nlinarith [mul_nonneg hsum_nn (show 0 ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ m by positivity)]
      have hsum_le : ∑ i ∈ range j, (2 : ℝ) ^ i / (2 : ℝ) ^ m ≤ 1 / 2 := by
        have h1 : ∑ i ∈ range j, (2 : ℝ) ^ i / (2 : ℝ) ^ m ≤ ∑ _i ∈ range j, (2 : ℝ) ^ j / (2 : ℝ) ^ m :=
          Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (le_of_lt (mem_range.mp hi))) (by positivity)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
        have h2 : (j : ℝ) * ((2 : ℝ) ^ j / (2 : ℝ) ^ m) ≤ 1 / 2 := by
          rw [mul_div_assoc', div_le_iff₀ (pow_pos two_pos m)]; linarith
        exact h1.trans h2
      have h3 := (show (1 : ℝ) / 2 ≤ 1 - ∑ i ∈ range j, (2 : ℝ) ^ i / (2 : ℝ) ^ m by linarith).trans (hbern j le_rfl)
      have h4 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) m) j)
      linarith
    have hcast : (Ind.card : ℝ) = ∏ i ∈ range j, ((2 : ℝ) ^ m - (2 : ℝ) ^ i) := by
      rw [hcard, Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hi_lt : i < m := by
        have h1 : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := by
          have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
          nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j]
        have h2 : 2 ^ j ≤ 2 ^ m := by exact_mod_cast h1
        have h3 : j ≤ m := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2
        have := mem_range.mp hi; omega
      rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) (le_of_lt hi_lt)), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rwa [hcast]
  have hInd_pos : (0 : ℝ) < (Ind.card : ℝ) := lt_of_lt_of_le (by positivity) hInd_lb
  -- First moment `E[X] = Ind.card * a^j * P_j`!
  let EX : ℝ := (∑ G : BinGen m n, (X G : ℝ)) / (Fintype.card (BinGen m n) : ℝ)
  have hEX : EX = (Ind.card : ℝ) * (a ^ j * binReturnProb n t j) := by
    dsimp only [EX, X]
    have hswap : ∑ G : BinGen m n, ((Ind.filter (fun T => (∀ i, T i ∈ binHits t G) ∧ (∑ i, T i) ∈ binHits t G)).card : ℝ) =
        ∑ T ∈ Ind, ((Finset.univ.filter (fun G : BinGen m n => (∀ i, T i ∈ binHits t G) ∧ (∑ i, T i) ∈ binHits t G)).card : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    rw [hswap, Finset.sum_div]
    rw [Finset.sum_congr rfl (fun T hT => prob_indep_tuple_hit hj2 T (mem_filter.mp hT).2),
      Finset.sum_const, nsmul_eq_mul]
  have hEX_pos : 0 < EX := by rw [hEX]; exact mul_pos hInd_pos (mul_pos (pow_pos ha_pos j) hPj_pos)
  -- Second moment `E[X^2]` decomposed by overlap dimension `l = finrank (V₁ ⊓ V₂)`!
  let EX2 : ℝ := (∑ G : BinGen m n, (X G : ℝ) ^ 2) / (Fintype.card (BinGen m n) : ℝ)
  have hEX2_le : EX2 ≤ EX ^ 2 + EX * ∑ l ∈ Finset.Icc 1 j,
      (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
        a ^ (j - l) * (if l < u then binReturnProb n t L else 1) := by
    have hswap2 : EX2 = ∑ T₁ ∈ Ind, ∑ T₂ ∈ Ind,
        ((Finset.univ.filter (fun G : BinGen m n =>
          ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
          ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card : ℝ) /
        (Fintype.card (BinGen m n) : ℝ) := by
      dsimp only [EX2, X]
      have hsq : ∀ G : BinGen m n,
          ((Ind.filter (fun T => (∀ i, T i ∈ binHits t G) ∧ (∑ i, T i) ∈ binHits t G)).card : ℝ) ^ 2 =
          ∑ T₁ ∈ Ind, ∑ T₂ ∈ Ind,
            if ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
               ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G) then (1 : ℝ) else 0 := fun G => by
        rw [sq, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T₂ _ => ?_
        split_ifs <;> simp_all
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have hswap_in : ∀ T₁ ∈ Ind,
          (∑ G : BinGen m n, ∑ T₂ ∈ Ind, if ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
              ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G) then (1 : ℝ) else 0) =
          ∑ T₂ ∈ Ind, ((Finset.univ.filter (fun G : BinGen m n =>
              ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
              ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card : ℝ) := fun T₁ _ => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T₂ _ => by rw [Finset.card_filter, Nat.cast_sum]; simp
      rw [Finset.sum_congr rfl hswap_in, Finset.sum_div]
      refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_div _ _ _
    rw [hswap2]
    -- Fix `T₁ ∈ Ind` and bound the inner sum over `T₂ ∈ Ind`!
    have hinner : ∀ T₁ ∈ Ind,
        (∑ T₂ ∈ Ind,
          ((Finset.univ.filter (fun G : BinGen m n =>
            ((∀ i, T₁ i ∈ binHits t G) ∧ (∑ i, T₁ i) ∈ binHits t G) ∧
            ((∀ i, T₂ i ∈ binHits t G) ∧ (∑ i, T₂ i) ∈ binHits t G))).card : ℝ) /
          (Fintype.card (BinGen m n) : ℝ)) ≤
        (Ind.card : ℝ) * (a ^ j * binReturnProb n t j) ^ 2 +
        (a ^ j * binReturnProb n t j) * ∑ l ∈ Finset.Icc 1 j,
          (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
            a ^ (j - l) * (if l < u then binReturnProb n t L else 1) := by
      intro T₁ hT₁_mem
      have hT₁ : LinearIndependent (ZMod 2) T₁ := (mem_filter.mp hT₁_mem).2
      let V₁ := Submodule.span (ZMod 2) (Set.range T₁)
      have hV₁_dim : Module.finrank (ZMod 2) ↥V₁ = j := by rw [finrank_span_eq_card hT₁, Fintype.card_fin]
      let ov (T₂ : Fin j → Fin m → ZMod 2) : ℕ :=
        Module.finrank (ZMod 2) ↥(V₁ ⊓ Submodule.span (ZMod 2) (Set.range T₂))
      have hov_le : ∀ T₂ ∈ Ind, ov T₂ ≤ j := fun T₂ _ => by
        have h1 := Submodule.finrank_mono (inf_le_left : V₁ ⊓ Submodule.span (ZMod 2) (Set.range T₂) ≤ V₁)
        dsimp [ov]; omega
      -- Split `Ind` into `ov = 0` and `l ∈ Icc 1 j`!
      have hpart : Ind = (Ind.filter (fun T₂ => ov T₂ = 0)) ∪
          (Finset.Icc 1 j).biUnion (fun l => Ind.filter (fun T₂ => ov T₂ = l)) := by
        ext T₂; simp only [mem_union, mem_filter, mem_biUnion, Finset.mem_Icc]
        constructor
        · intro hT₂
          by_cases h0 : ov T₂ = 0
          · exact Or.inl ⟨hT₂, h0⟩
          · exact Or.inr ⟨ov T₂, ⟨by omega, hov_le T₂ hT₂⟩, hT₂, rfl⟩
        · rintro (⟨h, _⟩ | ⟨_, _, h, _⟩) <;> exact h
      have hdisj0 : Disjoint (Ind.filter (fun T₂ => ov T₂ = 0))
          ((Finset.Icc 1 j).biUnion (fun l => Ind.filter (fun T₂ => ov T₂ = l))) := by
        rw [Finset.disjoint_left]
        intro T₂ h1 h2
        rcases mem_biUnion.mp h2 with ⟨l, hl, h2'⟩
        have := (Finset.mem_Icc.mp hl).1
        have := (mem_filter.mp h1).2
        have := (mem_filter.mp h2').2
        omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj0, Finset.sum_biUnion (fun l₁ _ l₂ _ hne => by
        rw [Function.onFun, Finset.disjoint_left]; intro T₂ h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
      refine add_le_add ?_ ?_
      · -- `l = 0` term:
        calc ∑ T₂ ∈ Ind.filter (fun T₂ => ov T₂ = 0), _
            = ∑ _T₂ ∈ Ind.filter (fun T₂ => ov T₂ = 0), (a ^ j * binReturnProb n t j) ^ 2 := by
              refine Finset.sum_congr rfl fun T₂ hT₂ => ?_
              have hT₂_ind : LinearIndependent (ZMod 2) T₂ := (mem_filter.mp (mem_filter.mp hT₂).1).2
              have hbot : V₁ ⊓ Submodule.span (ZMod 2) (Set.range T₂) = ⊥ :=
                Submodule.finrank_eq_zero.mp (mem_filter.mp hT₂).2
              exact prob_pair_hit_disjoint hj2 T₁ T₂ hT₁ hT₂_ind hbot
          _ = ((Ind.filter (fun T₂ => ov T₂ = 0)).card : ℝ) * (a ^ j * binReturnProb n t j) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Ind.card : ℝ) * (a ^ j * binReturnProb n t j) ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (sq_nonneg _)
      · -- `1 ≤ l ≤ j` terms:
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl => ?_
        have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
        have hlj : l ≤ j := (Finset.mem_Icc.mp hl).2
        -- Count `Ind_l := Ind.filter (fun T₂ => ov T₂ = l)` as `≤ C(j, l) * (2^m)^{j - l} * 2^{(2j - l) l}`!
        have hInd_l_card : ((Ind.filter (fun T₂ => ov T₂ = l)).card : ℝ) ≤
            (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) := by
          let Slice (J : Finset (Fin j)) :=
            Finset.univ.filter (fun T₂ : Fin j → Fin m → ZMod 2 =>
              ∀ i : Fin j, T₂ i ∈ V₁ ⊔ Submodule.span (ZMod 2) ((fun r : ↥J => T₂ r.1) '' Set.univ))
          have hsub_l : Ind.filter (fun T₂ => ov T₂ = l) ⊆
              ((Finset.univ : Finset (Fin j)).powersetCard (j - l)).biUnion Slice := by
            intro T₂ hT₂
            have hT₂_ind : LinearIndependent (ZMod 2) T₂ := (mem_filter.mp (mem_filter.mp hT₂).1).2
            obtain ⟨J, hJcard, _, hJspan⟩ := exists_quotient_basis_subset V₁ T₂ hT₂_ind (mem_filter.mp hT₂).2
            exact mem_biUnion.mpr ⟨J, mem_powersetCard.mpr ⟨subset_univ _, hJcard⟩, mem_filter.mpr ⟨mem_univ _, hJspan⟩⟩
          have hSlice_card : ∀ J ∈ (Finset.univ : Finset (Fin j)).powersetCard (j - l),
              (Slice J).card ≤ (2 ^ m) ^ (j - l) * 2 ^ ((2 * j - l) * l) := by
            intro J hJ
            have hJcard : J.card = j - l := (mem_powersetCard.mp hJ).2
            let Jc := Finset.univ \ J
            have hJc_card : Jc.card = l := by
              rw [Finset.card_sdiff_of_subset (subset_univ J), Finset.card_univ, Fintype.card_fin, hJcard]; omega
            -- Group `T₂ ∈ Slice J` by its restriction `g : ↥J → Fin m → ZMod 2`!
            let Fib (g : ↥J → Fin m → ZMod 2) :=
              (Slice J).filter (fun T₂ => (fun r : ↥J => T₂ r.1) = g)
            have hFib_le : ∀ g : ↥J → Fin m → ZMod 2, (Fib g).card ≤ 2 ^ ((2 * j - l) * l) := by
              intro g
              let Wg := V₁ ⊔ Submodule.span (ZMod 2) (g '' Set.univ)
              have hWg_card : Fintype.card Wg ≤ 2 ^ (2 * j - l) := by
                rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Wg), ZMod.card]
                apply Nat.pow_le_pow_right (by omega)
                have h1 := Submodule.finrank_sup_add_finrank_inf_eq V₁ (Submodule.span (ZMod 2) (g '' Set.univ))
                have h2 : Module.finrank (ZMod 2) ↥(Submodule.span (ZMod 2) (g '' Set.univ)) ≤ J.card := by
                  have hrg : g '' Set.univ = Set.range g := Set.image_univ
                  rw [hrg]
                  exact (finrank_span_le_card (Set.range g)).trans
                    (by rw [Set.toFinset_range]; exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe]))
                dsimp only [Wg]; omega
              have hle_fib : (Fib g).card ≤ Fintype.card (↥Jc → ↥Wg) := by
                have hinj : ∀ T₂ ∈ Fib g, ∀ i : ↥Jc, T₂ i.1 ∈ Wg := fun T₂ hT₂ i => by
                  have hspan := (mem_filter.mp (mem_filter.mp hT₂).1).2 i.1
                  have hgeq : (fun r : ↥J => T₂ r.1) = g := (mem_filter.mp hT₂).2
                  rwa [hgeq] at hspan
                have hcard_le := Finset.card_le_card_of_injOn
                  (fun T₂ : Fin j → Fin m → ZMod 2 =>
                    fun i : ↥Jc => if h : T₂ ∈ Fib g then (⟨T₂ i.1, hinj T₂ h i⟩ : ↥Wg) else (0 : ↥Wg))
                  (fun _ _ => Finset.mem_coe.mpr (mem_univ _))
                  (fun T₂a hTa T₂b hTb h => by
                    simp only [Finset.mem_coe] at hTa hTb
                    funext i
                    by_cases hiJ : i ∈ J
                    · have ha : T₂a i = g ⟨i, hiJ⟩ := congrFun (mem_filter.mp (by exact hTa : T₂a ∈ (Slice J).filter (fun T₂ => (fun r : ↥J => T₂ r.1) = g))).2 ⟨i, hiJ⟩
                      have hb : T₂b i = g ⟨i, hiJ⟩ := congrFun (mem_filter.mp (by exact hTb : T₂b ∈ (Slice J).filter (fun T₂ => (fun r : ↥J => T₂ r.1) = g))).2 ⟨i, hiJ⟩
                      exact ha.trans hb.symm
                    · have hiJc : i ∈ Jc := mem_sdiff.mpr ⟨mem_univ _, hiJ⟩
                      have h1 := congrFun h ⟨i, hiJc⟩
                      dsimp only at h1
                      rw [dif_pos hTa, dif_pos hTb] at h1
                      exact congrArg (Subtype.val : Wg → _) h1)
                simpa using hcard_le
              calc (Fib g).card ≤ Fintype.card (↥Jc → ↥Wg) := hle_fib
                _ = (Fintype.card Wg) ^ l := by rw [Fintype.card_fun, Fintype.card_coe, hJc_card]
                _ ≤ (2 ^ (2 * j - l)) ^ l := Nat.pow_le_pow_left hWg_card l
                _ = 2 ^ ((2 * j - l) * l) := (pow_mul 2 _ _).symm
            have hbi : Slice J = (Finset.univ : Finset (↥J → Fin m → ZMod 2)).biUnion Fib := by
              ext T₂; simp only [Fib, mem_biUnion, mem_univ, true_and, mem_filter]
              exact ⟨fun h => ⟨fun r => T₂ r.1, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
            calc (Slice J).card ≤ ∑ g : ↥J → Fin m → ZMod 2, (Fib g).card := by
                  rw [hbi]; exact Finset.card_biUnion_le
              _ ≤ ∑ _g : ↥J → Fin m → ZMod 2, 2 ^ ((2 * j - l) * l) := Finset.sum_le_sum fun g _ => hFib_le g
              _ = Fintype.card (↥J → Fin m → ZMod 2) * 2 ^ ((2 * j - l) * l) := by
                  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
              _ = (2 ^ m) ^ (j - l) * 2 ^ ((2 * j - l) * l) := by
                  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card, hJcard]
          have hnat : (Ind.filter (fun T₂ => ov T₂ = l)).card ≤ j.choose l * (2 ^ m) ^ (j - l) * 2 ^ ((2 * j - l) * l) := by
            calc (Ind.filter (fun T₂ => ov T₂ = l)).card
                ≤ ∑ J ∈ (Finset.univ : Finset (Fin j)).powersetCard (j - l), (Slice J).card :=
                  (Finset.card_le_card hsub_l).trans Finset.card_biUnion_le
              _ ≤ ∑ _J ∈ (Finset.univ : Finset (Fin j)).powersetCard (j - l), ((2 ^ m) ^ (j - l) * 2 ^ ((2 * j - l) * l)) :=
                  Finset.sum_le_sum hSlice_card
              _ = j.choose (j - l) * ((2 ^ m) ^ (j - l) * 2 ^ ((2 * j - l) * l)) := by
                  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ = j.choose l * (2 ^ m) ^ (j - l) * 2 ^ ((2 * j - l) * l) := by
                  rw [Nat.choose_symm hlj, mul_assoc]
          exact_mod_cast hnat
        calc ∑ T₂ ∈ Ind.filter (fun T₂ => ov T₂ = l), _
            ≤ ∑ _T₂ ∈ Ind.filter (fun T₂ => ov T₂ = l),
                ((a ^ j * binReturnProb n t j) * a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) := by
              refine Finset.sum_le_sum fun T₂ hT₂ => ?_
              have hT₂_ind : LinearIndependent (ZMod 2) T₂ := (mem_filter.mp (mem_filter.mp hT₂).1).2
              obtain ⟨J, hJcard, hJind, hJspan⟩ := exists_quotient_basis_subset V₁ T₂ hT₂_ind (mem_filter.mp hT₂).2
              exact prob_pair_hit_given_overlap hj2 hl1 hlu_j T₁ T₂ hT₁ J hJcard hJind hJspan
          _ = ((Ind.filter (fun T₂ => ov T₂ = l)).card : ℝ) *
                ((a ^ j * binReturnProb n t j) * a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l)) *
                ((a ^ j * binReturnProb n t j) * a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) := by
              refine mul_le_mul_of_nonneg_right hInd_l_card ?_
              have hPL_nn : 0 ≤ binReturnProb n t L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 L)
              exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt ha_pos) j) (le_of_lt hPj_pos))
                (pow_nonneg (le_of_lt ha_pos) _)) (by split_ifs <;> linarith)
          _ = (a ^ j * binReturnProb n t j) *
                ((j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
                  a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) := by ring
    calc ∑ T₁ ∈ Ind, ∑ T₂ ∈ Ind, _
        ≤ ∑ _T₁ ∈ Ind, ((Ind.card : ℝ) * (a ^ j * binReturnProb n t j) ^ 2 +
            (a ^ j * binReturnProb n t j) * ∑ l ∈ Finset.Icc 1 j,
              (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
                a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) := Finset.sum_le_sum hinner
      _ = (Ind.card : ℝ) * ((Ind.card : ℝ) * (a ^ j * binReturnProb n t j) ^ 2 +
            (a ^ j * binReturnProb n t j) * ∑ l ∈ Finset.Icc 1 j,
              (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
                a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = EX ^ 2 + EX * ∑ l ∈ Finset.Icc 1 j,
            (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
              a ^ (j - l) * (if l < u then binReturnProb n t L else 1) := by rw [hEX]; ring
  -- Chebyshev / Paley–Zygmund: `Pr[X = 0] ≤ (EX2 - EX^2) / EX^2`!
  have hcheb : ((Finset.univ.filter (fun G : BinGen m n => X G = 0)).card : ℝ) / (Fintype.card (BinGen m n) : ℝ) ≤
      (EX2 - EX ^ 2) / EX ^ 2 := by
    have hvar : ∑ G : BinGen m n, ((X G : ℝ) - EX) ^ 2 = (Fintype.card (BinGen m n) : ℝ) * (EX2 - EX ^ 2) := by
      have h1 : ∑ G : BinGen m n, ((X G : ℝ) - EX) ^ 2 =
          (∑ G : BinGen m n, (X G : ℝ) ^ 2) - 2 * EX * (∑ G : BinGen m n, (X G : ℝ)) +
          (Fintype.card (BinGen m n) : ℝ) * EX ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hmid : ∑ G : BinGen m n, 2 * (X G : ℝ) * EX = 2 * EX * ∑ G : BinGen m n, (X G : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun G _ => by ring
        rw [hmid]
      have hS1 : ∑ G : BinGen m n, (X G : ℝ) = (Fintype.card (BinGen m n) : ℝ) * EX := by
        dsimp only [EX]; rw [mul_div_cancel₀ _ (ne_of_gt htot_pos)]
      have hS2 : ∑ G : BinGen m n, (X G : ℝ) ^ 2 = (Fintype.card (BinGen m n) : ℝ) * EX2 := by
        dsimp only [EX2]; rw [mul_div_cancel₀ _ (ne_of_gt htot_pos)]
      rw [h1, hS1, hS2]; ring
    have hmarkov : ((Finset.univ.filter (fun G : BinGen m n => X G = 0)).card : ℝ) * EX ^ 2 ≤
        ∑ G : BinGen m n, ((X G : ℝ) - EX) ^ 2 := by
      calc ((Finset.univ.filter (fun G : BinGen m n => X G = 0)).card : ℝ) * EX ^ 2
          = ∑ G ∈ Finset.univ.filter (fun G : BinGen m n => X G = 0), ((X G : ℝ) - EX) ^ 2 := by
            rw [Finset.sum_congr rfl (fun G hG => by rw [(mem_filter.mp hG).2, Nat.cast_zero, zero_sub, neg_sq]),
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ G : BinGen m n, ((X G : ℝ) - EX) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun G => sq_nonneg _
    rw [hvar] at hmarkov
    rw [div_le_div_iff₀ htot_pos (sq_pos_of_pos hEX_pos)]
    linarith
  -- Bound `(EX2 - EX^2) / EX^2` using `hEX2_le` and `hInd_lb`!
  calc ((Finset.univ.filter (fun G : BinGen m n => X G = 0)).card : ℝ) / (Fintype.card (BinGen m n) : ℝ)
      ≤ (EX2 - EX ^ 2) / EX ^ 2 := hcheb
    _ ≤ (EX * ∑ l ∈ Finset.Icc 1 j,
          (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
            a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) / EX ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = (∑ l ∈ Finset.Icc 1 j,
          (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
            a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) / EX := by
        rw [sq, mul_div_mul_left _ _ (ne_of_gt hEX_pos)]
    _ = ∑ l ∈ Finset.Icc 1 j,
          ((j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
            a ^ (j - l) * (if l < u then binReturnProb n t L else 1)) /
          ((Ind.card : ℝ) * (a ^ j * binReturnProb n t j)) := by
        rw [Finset.sum_div, hEX]
    _ ≤ ∑ l ∈ Finset.Icc 1 j,
          2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ m * a)⁻¹ ^ l *
            ((if l < u then binReturnProb n t L else 1) / binReturnProb n t j) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlj : l ≤ j := (Finset.mem_Icc.mp hl).2
        have hPL_nn : 0 ≤ binReturnProb n t L := le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n t).2.2 L)
        have hnum_nn : 0 ≤ (j.choose l : ℝ) * ((2 : ℝ) ^ m) ^ (j - l) * (2 : ℝ) ^ ((2 * j - l) * l) *
            a ^ (j - l) * (if l < u then binReturnProb n t L else 1) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by positivity) _))
            (pow_nonneg (by norm_num) _)) (pow_nonneg (le_of_lt ha_pos) _)) (by split_ifs <;> linarith)
        have hden_ge : (((2 : ℝ) ^ m) ^ j / 2) * (a ^ j * binReturnProb n t j) ≤
            (Ind.card : ℝ) * (a ^ j * binReturnProb n t j) :=
          mul_le_mul_of_nonneg_right hInd_lb (mul_nonneg (pow_nonneg (le_of_lt ha_pos) j) (le_of_lt hPj_pos))
        refine (div_le_div_of_nonneg_left hnum_nn (mul_pos (by positivity) (mul_pos (pow_pos ha_pos j) hPj_pos)) hden_ge).trans_eq ?_
        have hpow_2m : ((2 : ℝ) ^ m) ^ j = ((2 : ℝ) ^ m) ^ (j - l) * ((2 : ℝ) ^ m) ^ l := by
          rw [← pow_add, Nat.sub_add_cancel hlj]
        have hpow_a : a ^ j = a ^ (j - l) * a ^ l := by
          rw [← pow_add, Nat.sub_add_cancel hlj]
        rw [hpow_2m, hpow_a, inv_pow, mul_pow]
        field_simp [ne_of_gt (pow_pos (pow_pos (two_pos : (0 : ℝ) < 2) m) (j - l)), ne_of_gt (pow_pos (pow_pos (two_pos : (0 : ℝ) < 2) m) l),
          ne_of_gt (pow_pos ha_pos (j - l)), ne_of_gt (pow_pos ha_pos l), ne_of_gt hPj_pos]

set_option maxHeartbeats 2400000 in
/-- **Theorem 4 (`thm:odd-circuit-barrier`):**
Suppose `t_n / n → δ ∈ (0, 1/2)` and `G ∈ 𝔽_2^{m_n × n}` is uniform with `D_n = log λ_n`
satisfying `D_n / √(n log n) → ∞` (where `λ_n = (2^{m_n} - 1) a_n`). Then with probability
`1 - o(1)`:
1. `S(G)` contains a binary circuit of odd cardinality; and
2. consequently, no nonzero linear functional `ψ : 𝔽_2^{m_n} →ₗ 𝔽_2` avoids `S(G)`
   (no hyperplane `H = ker ψ` is disjoint from `S(G)`). -/
theorem odd_circuit_barrier_whp (t m : ℕ → ℕ) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (ht : Tendsto (fun n : ℕ => (t n : ℝ) / (n : ℝ)) atTop (nhds δ))
    (hD : Tendsto (fun n : ℕ =>
      let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
      let lam : ℝ := ((2 : ℝ) ^ (m n) - 1) * a
      Real.log lam / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) :
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun G : BinGen (m n) n =>
        ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) /
      (Fintype.card (BinGen (m n) n) : ℝ)) atTop (nhds 1) ∧
    Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun G : BinGen (m n) n =>
        ∀ ψ : (Fin (m n) → ZMod 2) →ₗ[ZMod 2] ZMod 2, ψ ≠ 0 → ∃ x ∈ binHits (t n) G, ψ x = 0)).card : ℝ) /
      (Fintype.card (BinGen (m n) n) : ℝ)) atTop (nhds 1) := by
  -- First prove Part 1 (odd circuit w.h.p.); Part 2 follows immediately by `no_avoiding_hyperplane_of_odd_circuit`!
  have hpart1 : Tendsto (fun n : ℕ =>
      ((Finset.univ.filter (fun G : BinGen (m n) n =>
        ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) /
      (Fintype.card (BinGen (m n) n) : ℝ)) atTop (nhds 1) := by
    obtain ⟨C₁, C₂, hC₁, hC₂, hPL_ev⟩ := binary_long_return_bound t δ hδ0 hδ1 ht
    -- Positivity of `cB = (log 2 - binEntNat δ) / 2`:
    have hgap_pos : 0 < Real.log 2 - binEntNat δ := by
      have h1 : binKLNat δ (1 / 2) = Real.log 2 - binEntNat δ := by
        have hlog2 : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
        have hδne : δ ≠ 0 := ne_of_gt hδ0
        have h1δne : 1 - δ ≠ 0 := ne_of_gt (by linarith)
        unfold binKLNat binEntNat
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
          Real.log_div hδne (by norm_num), Real.log_div h1δne (by norm_num), hlog2]
        ring
      rw [← h1]
      have hkl : 2 * (δ - 1 / 2) ^ 2 ≤ binKLNat δ (1 / 2) :=
        binKLNat_ge_two_sq hδ0 (by linarith) (by norm_num) (by norm_num)
      have hsq : 0 < 2 * (δ - 1 / 2) ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (by linarith))
      linarith
    set cB : ℝ := (Real.log 2 - binEntNat δ) / 2
    have hcB_pos : 0 < cB := by dsimp [cB]; linarith
    have hB_bounds : ∀ᶠ n : ℕ in atTop,
        let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
        let B : ℝ := -Real.log a
        0 < t n ∧ 2 * t n < n ∧ cB * (n : ℝ) ≤ B ∧ B ≤ (n : ℝ) * Real.log 2 := by
      have hH_cont : ContinuousAt binEntNat δ := by
        unfold binEntNat
        exact (continuousAt_id.neg.mul (Real.continuousAt_log (ne_of_gt hδ0))).sub
          ((continuousAt_const.sub continuousAt_id).mul
            ((continuousAt_const.sub continuousAt_id).log (show (1 : ℝ) - δ ≠ 0 by linarith)))
      have hH_ev := (hH_cont.tendsto.comp ht).eventually (gt_mem_nhds (show binEntNat δ < Real.log 2 - cB by dsimp [cB]; linarith))
      have ht_ev := ht.eventually (Ioo_mem_nhds hδ0 hδ1)
      filter_upwards [hH_ev, ht_ev, eventually_ge_atTop 2] with n hH htn hn2
      intro a B
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have ht0 : 0 < t n := by
        by_contra h0; push_neg at h0; have : t n = 0 := by omega
        rw [this] at htn; simp at htn
      have ht2 : 2 * t n < n := by
        have h2 := htn.2; rw [div_lt_iff₀ hn_pos] at h2
        exact_mod_cast (show (2 : ℝ) * (t n : ℝ) < (n : ℝ) by linarith)
      have hK_pos : (0 : ℝ) < (hammingBall (ZMod 2) n (t n)).card := by
        exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
      have hK_ub := card_binHammingBall_le_exp_ent n (t n) ht0 (by omega)
      have ha_log : Real.log a = Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) - (n : ℝ) * Real.log 2 := by
        dsimp [a]; rw [Real.log_div (ne_of_gt hK_pos) (by positivity), Real.log_pow]
      have hB_lb : cB * (n : ℝ) ≤ B := by
        have hlogK : Real.log ((hammingBall (ZMod 2) n (t n)).card : ℝ) ≤ (n : ℝ) * binEntNat ((t n : ℝ) / (n : ℝ)) := by
          have := Real.log_le_log hK_pos hK_ub; rwa [Real.log_exp] at this
        have hH' : binEntNat ((t n : ℝ) / (n : ℝ)) < Real.log 2 - cB := hH
        dsimp [B]; rw [ha_log]; nlinarith
      have hB_ub : B ≤ (n : ℝ) * Real.log 2 := by
        have hK_ge1 : (1 : ℝ) ≤ (hammingBall (ZMod 2) n (t n)).card := by
          exact_mod_cast card_hammingBall_pos (F := ZMod 2) n (t n)
        dsimp [B]; rw [ha_log]; linarith [Real.log_nonneg hK_ge1]
      exact ⟨ht0, ht2, hB_lb, hB_ub⟩
    -- Prove `Pr[¬ ∃ odd circuit] → 0`:
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Key asymptotic constant `M_big` so `D / √(n ln n) ≥ M_big` makes `j * 10 ≤ D`, `C₂ (ln n)^2 ≤ D / 8`, etc.!
    let M_big : ℝ := max (200 * (C₁ + 2)) (max (200 * (C₂ + 2)) 200)
    have hM_pos : 0 < M_big := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 200) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hlog_sqrt : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ 2 / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) atTop (nhds 0) := by
      -- `(ln n)^2 / √(n ln n) = √((ln n)^3 / n) → 0`!
      have h1 : Tendsto (fun x : ℝ => (Real.log x) ^ 3 / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 (by norm_num)
      have h2 : Tendsto (fun n : ℕ => Real.sqrt ((Real.log (n : ℝ)) ^ 3 / (n : ℝ))) atTop (nhds 0) := by
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp (h1.comp tendsto_natCast_atTop_atTop)
        rw [Real.sqrt_zero] at hcomp; exact hcomp
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (le_of_lt hn_pos)]
      have hsq : (Real.log (n : ℝ)) ^ 2 = Real.sqrt ((Real.log (n : ℝ)) ^ 3) * Real.sqrt (Real.log (n : ℝ)) := by
        rw [← Real.sqrt_mul (by positivity), show (Real.log (n : ℝ)) ^ 3 * Real.log (n : ℝ) = ((Real.log (n : ℝ)) ^ 2) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      rw [hsq, mul_div_mul_right _ _ (ne_of_gt (Real.sqrt_pos.mpr hlog_pos))]
    have hexp_vanish : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) * (Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) < ε := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-cB * (n : ℝ) / 4)) atTop (nhds 0) := by
        have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < cB / 4 by positivity))
        have h' := h.const_mul (cB / 4)⁻¹
        simp only [mul_zero] at h'
        refine h'.congr fun n => by
          dsimp only [Function.comp_apply]
          rw [pow_one, show -(cB / 4 * (n : ℝ)) = -cB * (n : ℝ) / 4 by ring]
          field_simp [ne_of_gt hcB_pos]
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) * Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) atTop (nhds 0) := by
        refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
          (by simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hlog1 : 1 ≤ Real.log (n : ℝ) := by
          rw [Real.le_log_iff_exp_le (by positivity)]
          exact le_of_lt (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hn))
        have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          Real.sqrt_le_sqrt (by nlinarith)
        have hn_le : (n : ℝ) ≤ (Real.sqrt (n : ℝ)) ^ 4 := by
          have h1' : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
          have h2' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
          calc (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            _ = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by rw [h1']
            _ = (Real.sqrt (n : ℝ)) ^ 4 := by ring
        dsimp only [Function.comp_apply]
        exact mul_le_mul hn_le (Real.exp_le_exp.mpr (by linarith)) (le_of_lt (Real.exp_pos _)) (by positivity)
      have hsum : Tendsto (fun n : ℕ => (n : ℝ) * (Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))))
          atTop (nhds 0) := by
        simpa [mul_add] using h1.add h2
      exact hsum.eventually (gt_mem_nhds hε)
    have hlog1_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 3] with n hn
      rw [Real.le_log_iff_exp_le (by positivity)]
      exact le_of_lt (lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) (by exact_mod_cast hn))
    have hev_all : ∀ᶠ n : ℕ in atTop,
        let a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
        let B : ℝ := -Real.log a
        let lam : ℝ := ((2 : ℝ) ^ (m n) - 1) * a
        let D : ℝ := Real.log lam
        0 < t n ∧ 2 * t n < n ∧ cB * (n : ℝ) ≤ B ∧ B ≤ (n : ℝ) * Real.log 2 ∧
        (∀ b : ℕ, C₁ * Real.log (n : ℝ) ≤ (b : ℝ) → binReturnProb n (t n) b ≤ Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2)) ∧
        M_big * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ D ∧
        (Real.log (n : ℝ)) ^ 2 / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ 1 ∧
        (n : ℝ) * (Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) < ε ∧
        1 ≤ Real.log (n : ℝ) ∧ 10 ≤ n ∧ (4 : ℝ) ≤ cB * (n : ℝ) := by
      have hD_big := hD.eventually (Filter.eventually_ge_atTop M_big)
      have hls := (hlog_sqrt.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ h => le_of_lt h
      have hcB4 := (tendsto_natCast_atTop_atTop.const_mul_atTop hcB_pos).eventually (Filter.eventually_ge_atTop (4 : ℝ))
      filter_upwards [hB_bounds, hPL_ev, hD_big, hls, hexp_vanish, hlog1_ev, eventually_ge_atTop 10, hcB4] with
        n hB hPL hDb hls_n hexp_n hlog1n hn10 hcB4n
      intro a B lam D
      have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
        Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith))
      exact ⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hPL, (le_div_iff₀ hsq_pos).mp hDb, hls_n, hexp_n, hlog1n, hn10, hcB4n⟩
    rw [Filter.eventually_atTop] at hev_all
    obtain ⟨N, hN⟩ := hev_all
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨ht0, ht2, hB_lb, hB_ub, hPL, hD_ge, hls_le, hexp_lt, hlog1, hn10, hcB4⟩ := hN n hn
    set a : ℝ := ((hammingBall (ZMod 2) n (t n)).card : ℝ) / (2 : ℝ) ^ n
    set B : ℝ := -Real.log a
    set lam : ℝ := ((2 : ℝ) ^ (m n) - 1) * a
    set D : ℝ := Real.log lam
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hsq_pos : 0 < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := Real.sqrt_pos.mpr (mul_pos hn_pos (by linarith))
    have hD_pos : 0 < D := lt_of_lt_of_le (mul_pos hM_pos hsq_pos) hD_ge
    have hlam_pos : 0 < lam := by
      by_contra hle; push_neg at hle
      have h0 : Real.log lam ≤ 0 := by
        by_cases h0 : lam = 0
        · rw [h0, Real.log_zero]
        · have hneg : lam < 0 := lt_of_le_of_ne hle h0
          have h1 : lam = -(-lam) := by ring
          -- Actually `lam ≥ 0` since `m n ≥ 0` and `a > 0`!
          have ha_p : 0 < a := div_pos (Nat.cast_pos.mpr (card_hammingBall_pos (F := ZMod 2) n (t n))) (pow_pos two_pos n)
          have h2m : (1 : ℝ) ≤ (2 : ℝ) ^ (m n) := one_le_pow₀ (by norm_num)
          have : 0 ≤ lam := mul_nonneg (by linarith) (le_of_lt ha_p)
          linarith
      dsimp only [D] at hD_pos; linarith
    have hm1 : 1 ≤ m n := by
      by_contra h0; have hm0 : m n = 0 := by omega
      have : lam = 0 := by dsimp [lam]; rw [hm0]; norm_num
      linarith
    have ha_pos : 0 < a := div_pos (Nat.cast_pos.mpr (card_hammingBall_pos (F := ZMod 2) n (t n))) (pow_pos two_pos n)
    have ha_eq : a = Real.exp (-B) := by dsimp [B]; rw [neg_neg, Real.exp_log ha_pos]
    have hlam_eq : lam = Real.exp D := (Real.exp_log hlam_pos).symm
    -- Choose `L = max 2 ⌈C₁ ln n⌉`, `u = ⌈2 B / D⌉`, `j = 2 * (((u + 1) * L + u) / 2 + 1)`!
    let L : ℕ := max 2 (Nat.ceil (C₁ * Real.log (n : ℝ)))
    let u : ℕ := Nat.ceil (2 * B / D)
    let j : ℕ := 2 * (((u + 1) * L + u) / 2 + 1)
    have hj_even : Even j := ⟨((u + 1) * L + u) / 2 + 1, by dsimp [j]; omega⟩
    have hlu_j : (u + 1) * L + u ≤ j := by dsimp [j]; omega
    have hj2 : 2 ≤ j := by dsimp [j]; omega
    -- Upper bound `j ≤ D / 16`!
    have hL_le : (L : ℝ) ≤ (C₁ + 2) * Real.log (n : ℝ) := by
      have h1 : (Nat.ceil (C₁ * Real.log (n : ℝ)) : ℝ) ≤ C₁ * Real.log (n : ℝ) + 1 :=
        le_of_lt (Nat.ceil_lt_add_one (by positivity))
      dsimp only [L]; rw [Nat.cast_max]; apply max_le
      · push_cast; nlinarith
      · nlinarith
    have hB_pos : 0 < B := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hD_ge200 : 200 ≤ D := by
      have h200M : 200 ≤ M_big := le_trans (le_max_right _ _) (le_max_right _ _)
      have hsq1 : 1 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith)
      nlinarith
    have hu_le : (u : ℝ) ≤ 2 * B / D + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have h2BD_le : 2 * B / D ≤ (2 * (n : ℝ) * Real.log 2) / (M_big * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
      div_le_div₀ (by positivity) (by linarith) (mul_pos hM_pos hsq_pos) hD_ge
    have hj_le_D : (j : ℝ) ≤ D / 16 := by
      have hj_ub : (j : ℝ) ≤ ((u : ℝ) + 1) * (L : ℝ) + (u : ℝ) + 2 := by
        have : j ≤ (u + 1) * L + u + 2 := by dsimp [j]; omega
        exact_mod_cast this
      have hC1M : C₁ + 2 ≤ M_big / 200 := by
        have := le_max_left (200 * (C₁ + 2)) (max (200 * (C₂ + 2)) 200); linarith
      have hlog_le_sq : Real.log (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
        have h1 : (Real.log (n : ℝ)) ^ 2 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
          (div_le_one hsq_pos).mp hls_le
        nlinarith
      have hL_le_D : (L : ℝ) ≤ D / 200 := by
        calc (L : ℝ) ≤ (C₁ + 2) * Real.log (n : ℝ) := hL_le
          _ ≤ (M_big / 200) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
              mul_le_mul hC1M hlog_le_sq (by linarith) (by positivity)
          _ = M_big * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / 200 := by ring
          _ ≤ D / 200 := by linarith
      have huL_le : (2 * B / D) * (L : ℝ) ≤ D / 80 := by
        have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
        have h1 : (2 * B / D) * (L : ℝ) ≤
            (2 * (n : ℝ) * Real.log 2 / (M_big * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) * ((C₁ + 2) * Real.log (n : ℝ)) :=
          mul_le_mul h2BD_le hL_le (Nat.cast_nonneg _) (by positivity)
        have h2 : (2 * (n : ℝ) * Real.log 2 / (M_big * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) * ((C₁ + 2) * Real.log (n : ℝ)) =
            (2 * Real.log 2 * ((C₁ + 2) / M_big)) * (((n : ℝ) * Real.log (n : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
          field_simp [ne_of_gt hM_pos, ne_of_gt hsq_pos]
        have h3 : ((n : ℝ) * Real.log (n : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) =
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
          calc ((n : ℝ) * Real.log (n : ℝ)) / Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
              = (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) /
                  Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by rw [Real.mul_self_sqrt (by positivity)]
            _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := mul_div_cancel_right₀ _ (ne_of_gt hsq_pos)
        have h4 : (C₁ + 2) / M_big ≤ 1 / 200 := by rw [div_le_iff₀ hM_pos]; linarith
        have h200M : 200 ≤ M_big := le_trans (le_max_right _ _) (le_max_right _ _)
        have h5 : 2 * Real.log 2 * ((C₁ + 2) / M_big) ≤ M_big / 80 := by nlinarith
        rw [h2, h3] at h1
        exact h1.trans (le_trans (mul_le_mul_of_nonneg_right h5 (le_of_lt hsq_pos)) (by linarith))
      have hu_le_D : 2 * B / D ≤ D / 80 := by
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        have := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ 2 * B / D by positivity)
        linarith
      nlinarith
    -- Check `j * 2^j ≤ 2^m / 2` (since `2^m > λ / a = exp(B + D)` and `j * 2^j ≤ exp(2 j) ≤ exp(D / 8) ≤ exp(B + D) / 2`)!
    have hjm : (j : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (m n) / 2 := by
      have h2m_gt : Real.exp (B + D) < (2 : ℝ) ^ (m n) := by
        rw [Real.exp_add, ← hlam_eq]
        have h1 : lam = ((2 : ℝ) ^ (m n) - 1) * Real.exp (-B) := by rw [← ha_eq]
        have h2 : Real.exp B * lam = (2 : ℝ) ^ (m n) - 1 := by
          rw [h1, mul_comm, mul_assoc, ← Real.exp_add]; simp
        linarith
      have hj_exp : (j : ℝ) * (2 : ℝ) ^ j ≤ Real.exp (2 * (j : ℝ)) := by
        have h1 : (j : ℝ) ≤ Real.exp (j : ℝ) := by linarith [Real.add_one_le_exp (j : ℝ)]
        have h2 : (2 : ℝ) ^ j ≤ Real.exp (j : ℝ) := by
          rw [show (2 : ℝ) ^ j = Real.exp ((j : ℝ) * Real.log 2) by
            rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
          exact Real.exp_le_exp.mpr (by nlinarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 1)])
        calc (j : ℝ) * (2 : ℝ) ^ j ≤ Real.exp (j : ℝ) * Real.exp (j : ℝ) := mul_le_mul h1 h2 (by positivity) (le_of_lt (Real.exp_pos _))
          _ = Real.exp (2 * (j : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : 2 * Real.exp (2 * (j : ℝ)) ≤ Real.exp (B + D) := by
        have he2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
        calc 2 * Real.exp (2 * (j : ℝ)) ≤ Real.exp 1 * Real.exp (2 * (j : ℝ)) :=
              mul_le_mul_of_nonneg_right he2 (le_of_lt (Real.exp_pos _))
          _ = Real.exp (1 + 2 * (j : ℝ)) := (Real.exp_add _ _).symm
          _ ≤ Real.exp (B + D) := Real.exp_le_exp.mpr (by linarith)
      linarith
    -- Apply `odd_circuit_second_moment_bound`!
    have hsm := odd_circuit_second_moment_bound (m := m n) (n := n) (t := t n) hm1 hj2 hlu_j hjm
    dsimp only at hsm
    -- Every `G` with `X G > 0` contains an odd circuit!
    let Ind := Finset.univ.filter (fun T : Fin j → Fin (m n) → ZMod 2 => LinearIndependent (ZMod 2) T)
    let X (G : BinGen (m n) n) : ℕ :=
      (Ind.filter (fun T => (∀ i, T i ∈ binHits (t n) G) ∧ (∑ i, T i) ∈ binHits (t n) G)).card
    have hsub_fail : Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card) ⊆
        Finset.univ.filter (fun G : BinGen (m n) n => X G = 0) := by
      intro G hG
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hne0
      have hpos : 0 < X G := Nat.pos_of_ne_zero hne0
      obtain ⟨T, hT⟩ := Finset.card_pos.mp hpos
      have hT_ind : LinearIndependent (ZMod 2) T := (mem_filter.mp (mem_filter.mp hT).1).2
      have hT_hit := (mem_filter.mp hT).2
      exact (mem_filter.mp hG).2 (odd_circuit_of_even_indep_tuple hj2 hj_even T hT_ind hT_hit.1 hT_hit.2)
    have hdist_eq : |((Finset.univ.filter (fun G : BinGen (m n) n =>
          ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) /
          (Fintype.card (BinGen (m n) n) : ℝ) - 1| =
        ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) /
          (Fintype.card (BinGen (m n) n) : ℝ) := by
      have htot_pos : (0 : ℝ) < (Fintype.card (BinGen (m n) n) : ℝ) := by exact_mod_cast Fintype.card_pos
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (BinGen (m n) n)))
        (p := fun G => ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)
      rw [Finset.card_univ] at hadd
      have hadd_r : ((Finset.univ.filter (fun G : BinGen (m n) n =>
            ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) +
          ((Finset.univ.filter (fun G : BinGen (m n) n =>
            ¬ ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) =
          (Fintype.card (BinGen (m n) n) : ℝ) := by exact_mod_cast hadd
      have hdiff : ((Finset.univ.filter (fun G : BinGen (m n) n =>
            ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) /
          (Fintype.card (BinGen (m n) n) : ℝ) - 1 =
          -(((Finset.univ.filter (fun G : BinGen (m n) n =>
            ¬ ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) /
          (Fintype.card (BinGen (m n) n) : ℝ)) := by
        field_simp [ne_of_gt htot_pos]; linarith
      rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) htot_pos.le)]
    rw [Real.dist_eq, hdist_eq]
    have hfail_le : ((Finset.univ.filter (fun G : BinGen (m n) n =>
          ¬ ∃ C ⊆ binHits (t n) G, IsBinCircuit C ∧ Odd C.card)).card : ℝ) /
        (Fintype.card (BinGen (m n) n) : ℝ) ≤
        ∑ l ∈ Finset.Icc 1 j,
          2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l *
            ((if l < u then binReturnProb n (t n) L else 1) / binReturnProb n (t n) j) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_fail) (by positivity)).trans hsm
    -- Bound each term `l ∈ Icc 1 j` by `exp(-cB * n / 4) + exp(-√(n ln n))`!
    have hterm_le : ∀ l ∈ Finset.Icc 1 j,
        2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l *
          ((if l < u then binReturnProb n (t n) L else 1) / binReturnProb n (t n) j) ≤
        Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
      intro l hl
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlj : l ≤ j := (Finset.mem_Icc.mp hl).2
      have hPj_ge : a ≤ binReturnProb n (t n) j := (binary_radial_monotonicity n (t n)).2.2 j
      have hPj_pos : 0 < binReturnProb n (t n) j := lt_of_lt_of_le ha_pos hPj_ge
      have h2ma_ge : lam ≤ (2 : ℝ) ^ (m n) * a := by dsimp [lam]; linarith
      have hinv_le : ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l ≤ Real.exp (-(l : ℝ) * D) := by
        have h1 : ((2 : ℝ) ^ (m n) * a)⁻¹ ≤ Real.exp (-D) := by
          rw [Real.exp_neg, ← hlam_eq]; exact inv_anti₀ hlam_pos h2ma_ge
        calc ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l ≤ (Real.exp (-D)) ^ l :=
              pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _) ha_pos.le)) h1 l
          _ = Real.exp (-(l : ℝ) * D) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hcomb_le : 2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) ≤ Real.exp ((l : ℝ) * (D / 4)) := by
        have hch : (j.choose l : ℝ) ≤ (j : ℝ) ^ l := by exact_mod_cast Nat.choose_le_pow j l
        have h2jl : (2 : ℝ) ^ ((2 * j - l) * l) ≤ ((2 : ℝ) ^ (2 * j)) ^ l := by
          rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right l (Nat.sub_le _ _))
        have h1 : (j : ℝ) * (2 : ℝ) ^ (2 * j) ≤ Real.exp (D / 5) := by
          have hje : (j : ℝ) ≤ Real.exp (j : ℝ) := by linarith [Real.add_one_le_exp (j : ℝ)]
          have h2e : (2 : ℝ) ^ (2 * j) ≤ Real.exp (2 * (j : ℝ)) := by
            rw [show (2 : ℝ) ^ (2 * j) = Real.exp (((2 * j : ℕ) : ℝ) * Real.log 2) by
              rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
            push_cast
            exact Real.exp_le_exp.mpr (by nlinarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 1)])
          calc (j : ℝ) * (2 : ℝ) ^ (2 * j) ≤ Real.exp (j : ℝ) * Real.exp (2 * (j : ℝ)) :=
                mul_le_mul hje h2e (by positivity) (le_of_lt (Real.exp_pos _))
            _ = Real.exp (3 * (j : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (D / 5) := Real.exp_le_exp.mpr (by linarith)
        have h2_le : (2 : ℝ) ≤ Real.exp ((l : ℝ) * (D / 20)) := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
          have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
          exact he2.trans (Real.exp_le_exp.mpr (by nlinarith))
        calc 2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l)
            ≤ 2 * ((j : ℝ) ^ l * ((2 : ℝ) ^ (2 * j)) ^ l) := by
              rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hch h2jl (by positivity) (by positivity)) (by norm_num)
          _ = 2 * ((j : ℝ) * (2 : ℝ) ^ (2 * j)) ^ l := by rw [mul_pow]
          _ ≤ Real.exp ((l : ℝ) * (D / 20)) * (Real.exp (D / 5)) ^ l :=
              mul_le_mul h2_le (pow_le_pow_left₀ (by positivity) h1 l) (by positivity) (le_of_lt (Real.exp_pos _))
          _ = Real.exp ((l : ℝ) * (D / 4)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      split_ifs with hlu
      · -- `1 ≤ l < u`: `P_L / P_j ≤ exp(C₂ (ln n)^2)`!
        have hPL_bound : binReturnProb n (t n) L ≤ Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) :=
          hPL L (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _))
        have hrat_le : binReturnProb n (t n) L / binReturnProb n (t n) j ≤ Real.exp (C₂ * (Real.log (n : ℝ)) ^ 2) := by
          rw [div_le_iff₀ hPj_pos]
          calc binReturnProb n (t n) L ≤ Real.exp (-B + C₂ * (Real.log (n : ℝ)) ^ 2) := hPL_bound
            _ = Real.exp (C₂ * (Real.log (n : ℝ)) ^ 2) * a := by rw [ha_eq, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (C₂ * (Real.log (n : ℝ)) ^ 2) * binReturnProb n (t n) j :=
                mul_le_mul_of_nonneg_left hPj_ge (le_of_lt (Real.exp_pos _))
        have hC2_le : C₂ * (Real.log (n : ℝ)) ^ 2 ≤ D / 4 := by
          have hC2M : C₂ ≤ M_big / 200 := by
            have := le_trans (le_max_left (200 * (C₂ + 2)) 200) (le_max_right (200 * (C₁ + 2)) _); linarith
          have h1 : (Real.log (n : ℝ)) ^ 2 ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
            (div_le_one hsq_pos).mp hls_le
          calc C₂ * (Real.log (n : ℝ)) ^ 2 ≤ (M_big / 200) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
                mul_le_mul hC2M h1 (sq_nonneg _) (by positivity)
            _ ≤ D / 4 := by linarith
        have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
        have h200M : 200 ≤ M_big := le_trans (le_max_right _ _) (le_max_right _ _)
        have hinv_nn : 0 ≤ ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l :=
          pow_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _) ha_pos.le)) l
        calc 2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l *
              (binReturnProb n (t n) L / binReturnProb n (t n) j)
            ≤ Real.exp ((l : ℝ) * (D / 4)) * Real.exp (-(l : ℝ) * D) * Real.exp (C₂ * (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul (mul_le_mul hcomb_le hinv_le hinv_nn (le_of_lt (Real.exp_pos _)))
                hrat_le (div_nonneg (le_trans (le_of_lt ha_pos) ((binary_radial_monotonicity n (t n)).2.2 L)) (le_of_lt hPj_pos))
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = Real.exp (-(l : ℝ) * (3 * D / 4) + C₂ * (Real.log (n : ℝ)) ^ 2) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
              Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
              le_add_of_nonneg_left (le_of_lt (Real.exp_pos _))
      · -- `l ≥ u`: `1 / P_j ≤ exp(B)` and `l * (3 D / 4) ≥ u * (3 D / 4) ≥ (2 B / D) * (3 D / 4) = (3/2) B`!
        have hlu_ge : 2 * B / D ≤ (l : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : u ≤ l))
        have hrat_le : 1 / binReturnProb n (t n) j ≤ Real.exp B := by
          rw [div_le_iff₀ hPj_pos]
          calc (1 : ℝ) = Real.exp B * a := by rw [ha_eq, ← Real.exp_add]; simp
            _ ≤ Real.exp B * binReturnProb n (t n) j := mul_le_mul_of_nonneg_left hPj_ge (le_of_lt (Real.exp_pos _))
        have hlD : 2 * B ≤ (l : ℝ) * D := (div_le_iff₀ hD_pos).mp hlu_ge
        have hinv_nn : 0 ≤ ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l :=
          pow_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _) ha_pos.le)) l
        calc 2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l *
              (1 / binReturnProb n (t n) j)
            ≤ Real.exp ((l : ℝ) * (D / 4)) * Real.exp (-(l : ℝ) * D) * Real.exp B :=
              mul_le_mul (mul_le_mul hcomb_le hinv_le hinv_nn (le_of_lt (Real.exp_pos _)))
                hrat_le (div_nonneg zero_le_one hPj_pos.le) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          _ = Real.exp (-(l : ℝ) * (3 * D / 4) + B) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-cB * (n : ℝ) / 4) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
              le_add_of_nonneg_right (le_of_lt (Real.exp_pos _))
    -- Sum over `l ∈ Icc 1 j`, splitting on `D ≤ 4 * B` vs `4 * B < D`.
    have hsum_lt : ∑ l ∈ Finset.Icc 1 j,
          2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l *
            ((if l < u then binReturnProb n (t n) L else 1) / binReturnProb n (t n) j) < ε := by
      by_cases hD4B : D ≤ 4 * B
      · have hj_n : (j : ℝ) ≤ (n : ℝ) := by
          have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
          nlinarith [hj_le_D, hD4B, hB_ub]
        calc ∑ l ∈ Finset.Icc 1 j, _
            ≤ ∑ _l ∈ Finset.Icc 1 j, (Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) :=
              Finset.sum_le_sum hterm_le
          _ = (j : ℝ) * (Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) := by
              rw [Finset.sum_const, Nat.card_Icc, show j + 1 - 1 = j by omega, nsmul_eq_mul]
          _ ≤ (n : ℝ) * (Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) :=
              mul_le_mul_of_nonneg_right hj_n (by positivity)
          _ < ε := hexp_lt
      · -- `4 B < D`: then `u = 1` (`2 B / D < 1`), and for EVERY `l ∈ Icc 1 j`,
        -- `-(l * 3 D / 4) + B ≤ -D / 2`! So the sum is `≤ j * exp(-D / 2) ≤ (D / 16) * exp(-D / 2) ≤ exp(-D / 4) ≤ exp(-√(n ln n)) < ε`!
        push_neg at hD4B
        have hu1 : u = 1 := by
          have h0 : 0 < 2 * B / D := div_pos (by linarith) hD_pos
          have h1 : 2 * B / D ≤ 1 := (div_le_one hD_pos).mpr (by linarith)
          exact le_antisymm (Nat.ceil_le.mpr h1) (Nat.ceil_pos.mpr h0)
        have hterm_huge : ∀ l ∈ Finset.Icc 1 j,
            2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l *
              ((if l < u then binReturnProb n (t n) L else 1) / binReturnProb n (t n) j) ≤
            Real.exp (-D / 2) := by
          intro l hl
          have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
          have hlj : l ≤ j := (Finset.mem_Icc.mp hl).2
          have hnot : ¬ l < u := by omega
          rw [if_neg hnot]
          have hPj_ge : a ≤ binReturnProb n (t n) j := (binary_radial_monotonicity n (t n)).2.2 j
          have hPj_pos : 0 < binReturnProb n (t n) j := lt_of_lt_of_le ha_pos hPj_ge
          have h2ma_ge : lam ≤ (2 : ℝ) ^ (m n) * a := by dsimp [lam]; linarith
          have hinv_le : ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l ≤ Real.exp (-(l : ℝ) * D) := by
            have h1 : ((2 : ℝ) ^ (m n) * a)⁻¹ ≤ Real.exp (-D) := by
              rw [Real.exp_neg, ← hlam_eq]; exact inv_anti₀ hlam_pos h2ma_ge
            calc ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l ≤ (Real.exp (-D)) ^ l :=
                  pow_le_pow_left₀ (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _) ha_pos.le)) h1 l
              _ = Real.exp (-(l : ℝ) * D) := by rw [← Real.exp_nat_mul]; congr 1; ring
          have hcomb_le : 2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) ≤ Real.exp ((l : ℝ) * (D / 4)) := by
            have hch : (j.choose l : ℝ) ≤ (j : ℝ) ^ l := by exact_mod_cast Nat.choose_le_pow j l
            have h2jl : (2 : ℝ) ^ ((2 * j - l) * l) ≤ ((2 : ℝ) ^ (2 * j)) ^ l := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right l (Nat.sub_le _ _))
            have h1 : (j : ℝ) * (2 : ℝ) ^ (2 * j) ≤ Real.exp (D / 5) := by
              have hje : (j : ℝ) ≤ Real.exp (j : ℝ) := by linarith [Real.add_one_le_exp (j : ℝ)]
              have h2e : (2 : ℝ) ^ (2 * j) ≤ Real.exp (2 * (j : ℝ)) := by
                rw [show (2 : ℝ) ^ (2 * j) = Real.exp (((2 * j : ℕ) : ℝ) * Real.log 2) by
                  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]]
                push_cast
                exact Real.exp_le_exp.mpr (by nlinarith [lt_trans Real.log_two_lt_d9 (by norm_num : (0.6931471808 : ℝ) < 1)])
              calc (j : ℝ) * (2 : ℝ) ^ (2 * j) ≤ Real.exp (j : ℝ) * Real.exp (2 * (j : ℝ)) :=
                    mul_le_mul hje h2e (by positivity) (le_of_lt (Real.exp_pos _))
                _ = Real.exp (3 * (j : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                _ ≤ Real.exp (D / 5) := Real.exp_le_exp.mpr (by linarith)
            have h2_le : (2 : ℝ) ≤ Real.exp ((l : ℝ) * (D / 20)) := by
              have he2 : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
              have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
              exact he2.trans (Real.exp_le_exp.mpr (by nlinarith))
            calc 2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l)
                ≤ 2 * ((j : ℝ) ^ l * ((2 : ℝ) ^ (2 * j)) ^ l) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul hch h2jl (by positivity) (by positivity)) (by norm_num)
              _ = 2 * ((j : ℝ) * (2 : ℝ) ^ (2 * j)) ^ l := by rw [mul_pow]
              _ ≤ Real.exp ((l : ℝ) * (D / 20)) * (Real.exp (D / 5)) ^ l :=
                  mul_le_mul h2_le (pow_le_pow_left₀ (by positivity) h1 l) (by positivity) (le_of_lt (Real.exp_pos _))
              _ = Real.exp ((l : ℝ) * (D / 4)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          have hrat_le : 1 / binReturnProb n (t n) j ≤ Real.exp B := by
            rw [div_le_iff₀ hPj_pos]
            calc (1 : ℝ) = Real.exp B * a := by rw [ha_eq, ← Real.exp_add]; simp
              _ ≤ Real.exp B * binReturnProb n (t n) j := mul_le_mul_of_nonneg_left hPj_ge (le_of_lt (Real.exp_pos _))
          have hl1r : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
          have hinv_nn : 0 ≤ ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l :=
            pow_nonneg (inv_nonneg.mpr (mul_nonneg (pow_nonneg (by norm_num) _) ha_pos.le)) l
          calc 2 * (j.choose l : ℝ) * (2 : ℝ) ^ ((2 * j - l) * l) * ((2 : ℝ) ^ (m n) * a)⁻¹ ^ l *
                (1 / binReturnProb n (t n) j)
              ≤ Real.exp ((l : ℝ) * (D / 4)) * Real.exp (-(l : ℝ) * D) * Real.exp B :=
                mul_le_mul (mul_le_mul hcomb_le hinv_le hinv_nn (le_of_lt (Real.exp_pos _)))
                  hrat_le (div_nonneg zero_le_one hPj_pos.le) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = Real.exp (-(l : ℝ) * (3 * D / 4) + B) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-D / 2) := Real.exp_le_exp.mpr (by nlinarith)
        have h200M : 200 ≤ M_big := le_trans (le_max_right _ _) (le_max_right _ _)
        calc ∑ l ∈ Finset.Icc 1 j, _
            ≤ ∑ _l ∈ Finset.Icc 1 j, Real.exp (-D / 2) := Finset.sum_le_sum hterm_huge
          _ = (j : ℝ) * Real.exp (-D / 2) := by
              rw [Finset.sum_const, Nat.card_Icc, show j + 1 - 1 = j by omega, nsmul_eq_mul]
          _ ≤ (D / 16) * Real.exp (-D / 2) := mul_le_mul_of_nonneg_right hj_le_D (le_of_lt (Real.exp_pos _))
          _ ≤ Real.exp (D / 4) * Real.exp (-D / 2) := by
              have h1 : D / 16 ≤ Real.exp (D / 4) := by linarith [Real.add_one_le_exp (D / 4)]
              exact mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos _))
          _ = Real.exp (-D / 4) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := Real.exp_le_exp.mpr (by nlinarith)
          _ ≤ (n : ℝ) * (Real.exp (-cB * (n : ℝ) / 4) + Real.exp (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))) := by
              have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
              nlinarith [Real.exp_pos (-cB * (n : ℝ) / 4), Real.exp_pos (-Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))]
          _ < ε := hexp_lt
    exact lt_of_le_of_lt hfail_le hsum_lt
  refine ⟨hpart1, ?_⟩
  -- Part 2 follows by squeeze between Part 1 and `1`, using `no_avoiding_hyperplane_of_odd_circuit`!
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hpart1 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Finset.card_le_card fun G hG => by
      rcases (mem_filter.mp hG).2 with ⟨C, hCS, hC, hodd⟩
      exact mem_filter.mpr ⟨mem_univ _, fun ψ _ => no_avoiding_hyperplane_of_odd_circuit hCS hC hodd ψ⟩
  · rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
    exact_mod_cast Finset.card_le_univ _

end SecondMomentOddCircuit

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
