import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Gibbs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.KTwoM
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators

/-!
# Bethe inequality for coset protocols and causal zero-error network codes
(Lemma 2, Theorem 2, Proposition 6)

1. **Lemma 2(1) (`coset_bethe`):** Every coset restriction on a finite loopless network
   satisfies the Bethe inequality `∑ v, H(T_v) ≤ H(T) + ∑ e, H(t_e)`.
2. **Lemma 2(2) (`causal_bethe`):** Every deterministic causal zero-error network code with
   independent messages (each having a unique source `s_i ∈ S_i` and `|S_i| ≥ 2`) on a finite
   loopless network satisfies local decodability on the product support and the Bethe inequality
   `∑ v, H(T_v) ≤ H(T) + ∑ e, H(t_e)`.
3. **Theorem 2 (`thm_coset_k23`, `thm_coset_qm`, `thm_coset_hm`, and causal counterparts):**
   Both coset protocols and deterministic causal zero-error network codes satisfy
   `8 log q ≤ ∑ H(t_e) ≤ 6 log D` on `E₀₁ ⊗ K₃`,
   `(4m - 4) log q ≤ ∑ H(t_e) ≤ 2m log D` on `Q_m`,
   `(3m - 1) log q ≤ ∑ H(t_e) ≤ 2m log D` on `H_m`,
   bounding their rates by `3/4`, `m / (2(m - 1))`, and `2m / (3m - 1)`.
4. **Proposition 6 (`prop_triangle_coset`, `prop_triangle_causal`, `tri_coset_achievable`):**
   On `C_3`, every coset protocol and causal code satisfies `2 log q ≤ ∑ H(t_e) ≤ 3 log D`,
   and spanning-tree routing attains rate `3/2`.
-/

open scoped BigOperators
open Finset InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheCausal

open InfoTheory.PaperProofs.HeraldedNetworkCoding
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Gibbs

/-! ### Part 1: Coset restrictions satisfy the Bethe inequality (Lemma 2(1)) -/

section CosetBethe

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

open scoped Classical in
/-- For two subgroups `A, B` of a finite abelian group `C`, `|A| * |B| ≤ |A ⊓ B| * |C|`. -/
private lemma card_mul_le_card_inf_mul (A B C : AddSubgroup G) (hA : A ≤ C) (hB : B ≤ C) :
    Fintype.card A * Fintype.card B ≤ Fintype.card (A ⊓ B : AddSubgroup G) * Fintype.card C := by
  classical
  -- Map (a, b) ∈ A × B ↦ a - b ∈ C; each fiber over c ∈ C has size ≤ |A ⊓ B|
  let f : A × B → C := fun p => ⟨p.1.1 - p.2.1, C.sub_mem (hA p.1.2) (hB p.2.2)⟩
  have hfib : ∀ c : C, (univ.filter fun p : A × B => f p = c).card ≤ Fintype.card (A ⊓ B : AddSubgroup G) := by
    intro c
    by_cases hne : (univ.filter fun p : A × B => f p = c).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀eq : f p₀ = c := (mem_filter.1 hp₀).2
      -- Inject fiber into A ⊓ B via p ↦ p.1 - p₀.1 (using if-then-else to make it total)
      let g : A × B → (A ⊓ B : AddSubgroup G) := fun p =>
        if h : p.1.1 - p₀.1.1 ∈ (A ⊓ B : AddSubgroup G) then ⟨p.1.1 - p₀.1.1, h⟩ else 0
      rw [← card_univ]
      refine Finset.card_le_card_of_injOn g (fun _ _ => mem_univ _) ?_
      intro p₁ hp₁ p₂ hp₂ hg
      have hf1 : p₁.1.1 - p₁.2.1 = p₀.1.1 - p₀.2.1 :=
        congrArg Subtype.val ((mem_filter.1 hp₁).2.trans hp₀eq.symm)
      have hf2 : p₂.1.1 - p₂.2.1 = p₀.1.1 - p₀.2.1 :=
        congrArg Subtype.val ((mem_filter.1 hp₂).2.trans hp₀eq.symm)
      have hmem1 : p₁.1.1 - p₀.1.1 ∈ (A ⊓ B : AddSubgroup G) :=
        ⟨A.sub_mem p₁.1.2 p₀.1.2, by
          have : p₁.1.1 - p₀.1.1 = p₁.2.1 - p₀.2.1 := sub_eq_sub_iff_sub_eq_sub.1 hf1
          rw [this]; exact B.sub_mem p₁.2.2 p₀.2.2⟩
      have hmem2 : p₂.1.1 - p₀.1.1 ∈ (A ⊓ B : AddSubgroup G) :=
        ⟨A.sub_mem p₂.1.2 p₀.1.2, by
          have : p₂.1.1 - p₀.1.1 = p₂.2.1 - p₀.2.1 := sub_eq_sub_iff_sub_eq_sub.1 hf2
          rw [this]; exact B.sub_mem p₂.2.2 p₀.2.2⟩
      simp only [g, dif_pos hmem1, dif_pos hmem2, Subtype.mk.injEq] at hg
      have h1 : p₁.1.1 = p₂.1.1 := sub_left_inj.1 hg
      have h2 : p₁.2.1 = p₂.2.1 := by
        have : p₁.1.1 - p₁.2.1 = p₂.1.1 - p₂.2.1 := hf1.trans hf2.symm
        rw [h1] at this; exact sub_right_inj.1 this
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, card_empty]; exact Nat.zero_le _
  have hsum : ∑ c : C, (univ.filter fun p : A × B => f p = c).card = Fintype.card (A × B) := by
    rw [← Finset.card_biUnion]
    · have : (univ : Finset C).biUnion (fun c => univ.filter fun p : A × B => f p = c) = univ := by
        ext p; simp
      rw [this, card_univ]
    · intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2; exact hne ((mem_filter.1 hp1).2.symm.trans (mem_filter.1 hp2).2)
  have hle : Fintype.card (A × B) ≤ Fintype.card C * Fintype.card (A ⊓ B : AddSubgroup G) := by
    rw [← hsum]
    calc ∑ c : C, (univ.filter fun p : A × B => f p = c).card
        ≤ ∑ _c : C, Fintype.card (A ⊓ B : AddSubgroup G) := Finset.sum_le_sum fun c _ => hfib c
      _ = Fintype.card C * Fintype.card (A ⊓ B : AddSubgroup G) := by
          rw [Finset.sum_const, card_univ, smul_eq_mul]
  rw [Fintype.card_prod] at hle
  rw [mul_comm (Fintype.card (A ⊓ B : AddSubgroup G))]
  exact hle

open scoped Classical in
/-- Induction of `card_mul_le_card_inf_mul` over a nonempty finite set of subgroups of `C`. -/
private lemma prod_card_le_card_iInf_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (H : ι → AddSubgroup G) (C : AddSubgroup G) (hHC : ∀ i ∈ s, H i ≤ C) :
    ∏ i ∈ s, Fintype.card (H i) ≤ Fintype.card (⨅ i ∈ s, H i : AddSubgroup G) * (Fintype.card C) ^ (s.card - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs not_nonempty_empty
  | insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    · have ih' := ih hs' (fun i hi => hHC i (mem_insert_of_mem hi))
      rw [Finset.prod_insert ha, card_insert_of_notMem ha]
      have hpow : (s.card + 1 - 1) = (s.card - 1) + 1 := by
        have := card_pos.2 hs'; omega
      rw [hpow, pow_succ]
      have hleC : (⨅ i ∈ s, H i : AddSubgroup G) ≤ C := by
        obtain ⟨i₀, hi₀⟩ := hs'
        exact (iInf₂_le i₀ hi₀).trans (hHC i₀ (mem_insert_of_mem hi₀))
      have hstep := card_mul_le_card_inf_mul (H a) (⨅ i ∈ s, H i) C (hHC a (mem_insert_self a s)) hleC
      have hinf_eq : (H a ⊓ ⨅ i ∈ s, H i : AddSubgroup G) = ⨅ i ∈ insert a s, H i := by
        rw [Finset.iInf_insert]
      rw [hinf_eq] at hstep
      have h1 : Fintype.card (H a) * ∏ i ∈ s, Fintype.card (H i) ≤
          Fintype.card (H a) * (Fintype.card (⨅ i ∈ s, H i : AddSubgroup G) * (Fintype.card C) ^ (s.card - 1)) :=
        Nat.mul_le_mul_left _ ih'
      calc Fintype.card (H a) * ∏ i ∈ s, Fintype.card (H i)
          ≤ (Fintype.card (H a) * Fintype.card (⨅ i ∈ s, H i : AddSubgroup G)) * (Fintype.card C) ^ (s.card - 1) := by
            linarith
        _ ≤ (Fintype.card (⨅ i ∈ insert a s, H i : AddSubgroup G) * Fintype.card C) * (Fintype.card C) ^ (s.card - 1) :=
            Nat.mul_le_mul_right _ hstep
        _ = Fintype.card (⨅ i ∈ insert a s, H i : AddSubgroup G) * ((Fintype.card C) ^ (s.card - 1) * Fintype.card C) := by
            ring

open scoped Classical in
/-- Entropy of the image of a uniform distribution on a coset `t₀ + C₀` under an `AddMonoidHom` `π`
equals `log₂ |C₀.map π|`. -/
private lemma ent_coset_map {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (P : ProbDist G) (C₀ : AddSubgroup G) (t₀ : G) (c : ℝ)
    (hconst : ∀ t : G, P.pmf t = if t - t₀ ∈ C₀ then c else 0)
    (π : G →+ H) :
    shannonEntropy (P.map π) = log2 (Fintype.card (C₀.map π) : ℝ) := by
  classical
  let K : AddSubgroup G := C₀ ⊓ π.ker
  let T : Finset H := univ.filter fun y => y - π t₀ ∈ C₀.map π
  have hTcard : T.card = Fintype.card (C₀.map π) := by
    refine Finset.card_bij (fun y hy => (⟨y - π t₀, (mem_filter.1 hy).2⟩ : C₀.map π)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro y₁ _ y₂ _ h
      have := congrArg Subtype.val h; dsimp at this; exact sub_left_inj.1 this
    · intro ⟨z, hz⟩ _
      refine ⟨z + π t₀, mem_filter.2 ⟨mem_univ _, by simpa using hz⟩, Subtype.ext (by simp)⟩
  rw [← hTcard]
  refine ent_of_const_on (P.map π) T ((Fintype.card K : ℝ) * c) (fun y hy => ?_) (fun y hy => ?_)
  · rw [map_pmf]
    have hmem : y - π t₀ ∈ C₀.map π := (mem_filter.1 hy).2
    obtain ⟨d₀, hd₀, hπd₀⟩ := hmem
    -- Fiber {t | π t = y ∧ t - t₀ ∈ C₀} has size |K|
    have hfib_card : (univ.filter fun t : G => π t = y ∧ t - t₀ ∈ C₀).card = Fintype.card K := by
      refine Finset.card_bij (fun t ht => (⟨t - (t₀ + d₀), by
        have h1 := (mem_filter.1 ht).2.1
        have h2 := (mem_filter.1 ht).2.2
        refine ⟨?_, ?_⟩
        · have : t - (t₀ + d₀) = (t - t₀) - d₀ := by abel
          rw [this]; exact C₀.sub_mem h2 hd₀
        · change π (t - (t₀ + d₀)) = 0
          rw [map_sub, map_add, h1, hπd₀]; abel⟩ : K)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro t₁ _ t₂ _ h
        have := congrArg Subtype.val h; dsimp at this; exact sub_left_inj.1 this
      · intro ⟨k, hkC, hkKer⟩ _
        refine ⟨k + (t₀ + d₀), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, Subtype.ext (by simp)⟩
        · rw [map_add, map_add, AddMonoidHom.mem_ker.1 hkKer, zero_add, hπd₀]; abel
        · have : k + (t₀ + d₀) - t₀ = k + d₀ := by abel
          rw [this]; exact C₀.add_mem hkC hd₀
    calc _
        = ∑ t : G, if π t = y ∧ t - t₀ ∈ C₀ then c else 0 := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [hconst t]; by_cases h1 : π t = y <;> by_cases h2 : t - t₀ ∈ C₀ <;> simp [h1, h2]
      _ = ((univ.filter fun t : G => π t = y ∧ t - t₀ ∈ C₀).card : ℝ) * c := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      _ = (Fintype.card K : ℝ) * c := by rw [hfib_card]
  · rw [map_pmf]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [hconst t]
    by_cases h1 : π t = y
    · by_cases h2 : t - t₀ ∈ C₀
      · exfalso
        have hmem : y - π t₀ ∈ C₀.map π := ⟨t - t₀, h2, by rw [map_sub, h1]⟩
        exact hy (mem_filter.2 ⟨mem_univ _, hmem⟩)
      · simp [h1, h2]
    · simp [h1]

/-- **Lemma 2(1) (Bethe inequality for coset protocols).**
Every catalyst-free coset restriction on a finite loopless network with nonempty message supports
satisfies `N.Bethe (N.profile H hq)`. -/
theorem coset_bethe {N : Net} {q D : ℕ} (H : N.Heralded q D 1) (hq : 0 < q)
    (hcov : ∀ i, (N.sees i).Nonempty) (hloopless : ∀ e, N.src e ≠ N.dst e)
    (hcoset : N.CosetHeralded H) :
    N.Bethe (N.profile H hq) := by
  classical
  -- Handle N.nv = 0 trivially
  by_cases hnv0 : N.nv = 0
  · unfold Net.Bethe
    have h0 : ∑ v : Fin N.nv, N.profile H hq (N.star v) = 0 := by
      haveI : IsEmpty (Fin N.nv) := ⟨fun v => absurd v.isLt (by omega)⟩
      exact Finset.sum_eq_zero fun v _ => isEmptyElim v
    have hp := (gibbs_profileProps H hq hcov).poly
    have hge0 : ∀ X, 0 ≤ N.profile H hq X := fun X => by
      have := hp.2.1 ∅ X (empty_subset X); rw [hp.1] at this; exact this
    rw [h0]
    linarith [hge0 N.allEdges, Finset.sum_nonneg (s := univ) (f := fun e : Fin N.b => N.profile H hq {N.edgeIdx e}) (fun e _ => hge0 _)]
  obtain ⟨G, hG, hFin, hDec, φ, hφ⟩ := hcoset
  letI : AddCommGroup G := hG
  letI : Fintype G := hFin
  letI : DecidableEq G := hDec
  choose c K g hc hM using hφ
  -- Wire marginal P_T on (Fin N.b → G)
  let P_T : ProbDist (Fin N.b → G) := (N.gibbsOmega H hq).map (fun ω e => φ (ω.2.1 e))
  let C₀ : AddSubgroup (Fin N.b → G) :=
    { carrier := {t | ∀ v : Fin N.nv, (fun e : N.Inc v => t e.1) ∈ K v}
      add_mem' := fun ha hb v => (K v).add_mem (ha v) (hb v)
      zero_mem' := fun v => (K v).zero_mem
      neg_mem' := fun ha v => (K v).neg_mem (ha v) }
  -- Step 1: P_T.pmf t = ((∏ v, c v) / q^a) * [∀ v, localIn t v - g v ∈ K v]
  have hPT_pmf : ∀ t : Fin N.b → G,
      P_T.pmf t = if (∀ v : Fin N.nv, (fun e : N.Inc v => t e.1) - g v ∈ K v)
        then (∏ v : Fin N.nv, c v) / (q : ℝ) ^ N.a else 0 := by
    intro t
    let t' : Fin N.b → Fin D := fun e => φ.symm (t e)
    have ht_eq : ∀ (ω : Net.Omega N q D 1), ((fun e => φ (ω.2.1 e)) = t) ↔ ω.2.1 = t' := by
      intro ω; constructor
      · intro h; funext e; have := congrFun h e; simpa [t'] using congrArg φ.symm this
      · intro h; funext e; rw [h]; simp [t']
    rw [map_pmf]
    -- Sum over m : Fin N.a → Fin q of ∏ v, H.M v (restrictMsg m v) (localIn t' v) 0
    have hsum_m : (∑ ω : Net.Omega N q D 1, if (fun e => φ (ω.2.1 e)) = t then (N.gibbsOmega H hq).pmf ω else 0) =
        (∑ m : Fin N.a → Fin q, ∏ v : Fin N.nv, H.M v (N.restrictMsg m v) (N.localIn t' v) 0) / (q : ℝ) ^ N.a := by
      rw [Finset.sum_div, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single t']
      · simp only [Fin.sum_univ_one, Net.gibbsOmega, Net.weight]
        rw [if_pos ((ht_eq (m, t', 0)).2 rfl)]
      · intro t'' _ ht''
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg]; intro h; exact ht'' ((ht_eq _).1 h)
      · intro h; exact absurd (mem_univ _) h
    have hsum_m' : (∑ ω : Net.Omega N q D 1, if (fun e => φ (ω.2.1 e)) = t then (N.gibbsOmega H hq).pmf ω else 0) =
        (∑ m : Fin N.a → Fin q, ∏ v : Fin N.nv, H.M v (N.restrictMsg m v) (N.localIn t' v) 0) / (q : ℝ) ^ N.a := hsum_m
    trans ((∑ m : Fin N.a → Fin q, ∏ v : Fin N.nv, H.M v (N.restrictMsg m v) (N.localIn t' v) 0) / (q : ℝ) ^ N.a)
    · convert hsum_m'
    -- Equal to sum over ALL x : ∀ v, N.Out q v because inconsistent x have product 0
    have hsum_all : (∑ m : Fin N.a → Fin q, ∏ v : Fin N.nv, H.M v (N.restrictMsg m v) (N.localIn t' v) 0) =
        ∑ x : (∀ v, N.Out q v), ∏ v : Fin N.nv, H.M v (x v) (N.localIn t' v) 0 := by
      let emb : (Fin N.a → Fin q) → (∀ v, N.Out q v) := fun m v => N.restrictMsg m v
      have hemb_inj : Function.Injective emb := fun m₁ m₂ h => by
        funext i; obtain ⟨v, hv⟩ := hcov i
        exact congrFun (congrFun h v) ⟨i, hv⟩
      rw [← Finset.sum_subset (subset_univ (univ.image emb))]
      · rw [Finset.sum_image (g := emb) (by intro a _ b _ h; exact hemb_inj h)]
      · intro x _ hx
        have hnc : ¬ N.Consistent q x := by
          rintro ⟨m, hm⟩
          exact hx (mem_image.2 ⟨m, mem_univ _, funext fun v => funext fun i => (hm v i).symm⟩)
        have h0 := H.eq x
        simp only [Net.demand, hnc, ↓reduceIte, Fin.sum_univ_one] at h0
        have hle : ∏ v : Fin N.nv, H.M v (x v) (N.localIn t' v) 0 ≤
            ∑ u : Fin N.b → Fin D, ∏ v : Fin N.nv, H.M v (x v) (N.localIn u v) 0 :=
          Finset.single_le_sum (fun u _ => Finset.prod_nonneg fun v _ => H.nonneg _ _ _ _) (mem_univ t')
        have hge : 0 ≤ ∏ v : Fin N.nv, H.M v (x v) (N.localIn t' v) 0 :=
          Finset.prod_nonneg fun v _ => H.nonneg _ _ _ _
        linarith
    rw [hsum_all]
    have hps : (∑ x : (∀ v, N.Out q v), ∏ v : Fin N.nv, H.M v (x v) (N.localIn t' v) 0) =
        ∏ v : Fin N.nv, ∑ x : N.Out q v, H.M v x (N.localIn t' v) 0 :=
      (Fintype.prod_sum (fun v x => H.M v x (N.localIn t' v) 0)).symm
    rw [hps]
    have hprod_eval : (∏ v : Fin N.nv, ∑ x : N.Out q v, H.M v x (N.localIn t' v) 0) =
        if (∀ v : Fin N.nv, (fun e : N.Inc v => t e.1) - g v ∈ K v) then ∏ v : Fin N.nv, c v else 0 := by
      have hfac : ∀ v : Fin N.nv, ∑ x : N.Out q v, H.M v x (N.localIn t' v) 0 =
          c v * (if (fun e : N.Inc v => t e.1) - g v ∈ K v then 1 else 0) := by
        intro v
        have h := hM v (N.localIn t' v)
        simpa [Net.localIn, t'] using h
      by_cases hall : ∀ v : Fin N.nv, (fun e : N.Inc v => t e.1) - g v ∈ K v
      · rw [if_pos hall]
        refine Finset.prod_congr rfl fun v _ => ?_
        rw [hfac v, if_pos (hall v), mul_one]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨v, hv⟩ := hall
        refine Finset.prod_eq_zero (mem_univ v) ?_
        rw [hfac v, if_neg hv, mul_zero]
    rw [hprod_eval]
    split_ifs <;> simp
  -- Step 2: Support is nonempty, so pick t₀ in support; then support = t₀ + C₀
  have hex_t0 : ∃ t₀ : Fin N.b → G, ∀ v : Fin N.nv, (fun e : N.Inc v => t₀ e.1) - g v ∈ K v := by
    by_contra h; push_neg at h
    have hzero : ∀ t, P_T.pmf t = 0 := fun t => by
      rw [hPT_pmf t, if_neg (by intro hall; obtain ⟨v, hv⟩ := h t; exact hv (hall v))]
    have h1 := P_T.sum_one
    simp [hzero] at h1
  obtain ⟨t₀, ht₀⟩ := hex_t0
  have hPT_coset : ∀ t : Fin N.b → G, P_T.pmf t = if t - t₀ ∈ C₀ then (∏ v, c v) / (q : ℝ) ^ N.a else 0 := by
    intro t
    rw [hPT_pmf t]
    congr 1; apply propext
    constructor
    · intro h v
      have h1 := h v
      have h2 := ht₀ v
      have : (fun e : N.Inc v => (t - t₀) e.1) =
          ((fun e : N.Inc v => t e.1) - g v) - ((fun e : N.Inc v => t₀ e.1) - g v) := by
        funext e; simp
      rw [this]; exact (K v).sub_mem h1 h2
    · intro h v
      have h1 := h v
      have h2 := ht₀ v
      have : (fun e : N.Inc v => t e.1) - g v =
          (fun e : N.Inc v => (t - t₀) e.1) + ((fun e : N.Inc v => t₀ e.1) - g v) := by
        funext e; simp
      rw [this]; exact (K v).add_mem h1 h2
  -- Step 3: Subgroup projections and intersection inequality in C_hat
  let πE (e : Fin N.b) : (Fin N.b → G) →+ G := Pi.evalAddMonoidHom (fun _ => G) e
  let πV (v : Fin N.nv) : (Fin N.b → G) →+ (N.Inc v → G) :=
    { toFun := fun t e => t e.1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let Chat : AddSubgroup (Fin N.b → G) :=
    { carrier := {t | ∀ e : Fin N.b, t e ∈ C₀.map (πE e)}
      add_mem' := fun ha hb e => (C₀.map (πE e)).add_mem (ha e) (hb e)
      zero_mem' := fun e => (C₀.map (πE e)).zero_mem
      neg_mem' := fun ha e => (C₀.map (πE e)).neg_mem (ha e) }
  let Hv (v : Fin N.nv) : AddSubgroup (Fin N.b → G) :=
    { carrier := {t | t ∈ Chat ∧ πV v t ∈ C₀.map (πV v)}
      add_mem' := fun ha hb => ⟨Chat.add_mem ha.1 hb.1, by rw [map_add]; exact (C₀.map (πV v)).add_mem ha.2 hb.2⟩
      zero_mem' := ⟨Chat.zero_mem, by rw [map_zero]; exact (C₀.map (πV v)).zero_mem⟩
      neg_mem' := fun ha => ⟨Chat.neg_mem ha.1, by rw [map_neg]; exact (C₀.map (πV v)).neg_mem ha.2⟩ }
  -- C₀ = ⨅ v, Hv v
  have hC0_eq : C₀ = ⨅ v ∈ (univ : Finset (Fin N.nv)), Hv v := by
    apply le_antisymm
    · refine le_iInf₂ fun v _ t ht => ⟨fun e => ⟨t, ht, rfl⟩, ⟨t, ht, rfl⟩⟩
    · intro t ht v
      have htv : t ∈ Hv v := (AddSubgroup.mem_iInf.1 (AddSubgroup.mem_iInf.1 ht v)) (mem_univ v)
      obtain ⟨u, hu, huv⟩ := htv.2
      have hu' : (fun e : N.Inc v => u e.1) ∈ K v := hu v
      exact (show (fun e : N.Inc v => u e.1) = (fun e : N.Inc v => t e.1) from huv) ▸ hu'
  -- |Chat| = ∏ e, |C₀.map (πE e)|
  have hChat_card : Fintype.card Chat = ∏ e : Fin N.b, Fintype.card (C₀.map (πE e)) := by
    let equiv : Chat ≃ ∀ e : Fin N.b, C₀.map (πE e) :=
      { toFun := fun t e => ⟨t.1 e, t.2 e⟩
        invFun := fun f => ⟨fun e => (f e).1, fun e => (f e).2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr equiv, Fintype.card_pi]
  -- |Hv v| = |C₀.map (πV v)| * ∏_{e ∉ ∂v} |C₀.map (πE e)|
  have hHv_card : ∀ v : Fin N.nv,
      Fintype.card (Hv v) = Fintype.card (C₀.map (πV v)) *
        ∏ e ∈ univ.filter (fun e : Fin N.b => ¬ (N.src e = v ∨ N.dst e = v)), Fintype.card (C₀.map (πE e)) := by
    intro v
    let equiv : Hv v ≃ (C₀.map (πV v)) ×
        (∀ e : {e : Fin N.b // ¬ (N.src e = v ∨ N.dst e = v)}, C₀.map (πE e.1)) :=
      { toFun := fun t => (⟨πV v t.1, t.2.2⟩, fun e => ⟨t.1 e.1, t.2.1 e.1⟩)
        invFun := fun p => ⟨fun e => if h : N.src e = v ∨ N.dst e = v then p.1.1 ⟨e, h⟩ else (p.2 ⟨e, h⟩).1,
          ⟨fun e => by
            dsimp only
            by_cases h : N.src e = v ∨ N.dst e = v
            · rw [dif_pos h]
              obtain ⟨u, hu, huv⟩ := p.1.2
              refine ⟨u, hu, ?_⟩
              exact congrFun huv ⟨e, h⟩
            · rw [dif_neg h]; exact (p.2 ⟨e, h⟩).2,
           by
            have : πV v (fun e => if h : N.src e = v ∨ N.dst e = v then p.1.1 ⟨e, h⟩ else (p.2 ⟨e, h⟩).1) = p.1.1 := by
              funext ⟨e, he⟩; simp [πV, he]
            rw [this]; exact p.1.2⟩⟩
        left_inv := fun ⟨t, ht⟩ => by
          apply Subtype.ext; funext e; by_cases h : N.src e = v ∨ N.dst e = v <;> simp [πV, h]
        right_inv := fun ⟨⟨a, ha⟩, b⟩ => by
          refine Prod.ext (Subtype.ext (funext fun ⟨e, he⟩ => by simp [πV, he]))
            (funext fun ⟨e, he⟩ => Subtype.ext (by simp [he])) }
    rw [Fintype.card_congr equiv, Fintype.card_prod, Fintype.card_pi]
    congr 1
    refine Finset.prod_bij (fun e _ => e.1) ?_ ?_ ?_ ?_
    · intro e _; exact mem_filter.2 ⟨mem_univ _, e.2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he; exact ⟨⟨e, (mem_filter.1 he).2⟩, mem_univ _, rfl⟩
    · intro _ _; rfl
  -- Apply prod_card_le_card_iInf_mul
  have hnv_ne : (univ : Finset (Fin N.nv)).Nonempty :=
    univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hnv0⟩⟩
  have hprod := prod_card_le_card_iInf_mul univ hnv_ne Hv Chat (fun v _ _ ht => ht.1)
  rw [← hC0_eq, card_univ, Fintype.card_fin] at hprod
  -- Count how many times each edge appears on LHS vs RHS (loopless => exactly 2 vertices incident)
  have hLHS : ∏ v : Fin N.nv, Fintype.card (Hv v) =
      (∏ v : Fin N.nv, Fintype.card (C₀.map (πV v))) *
      (∏ e : Fin N.b, (Fintype.card (C₀.map (πE e))) ^ (N.nv - 2)) := by
    simp_rw [hHv_card, Finset.prod_mul_distrib]
    congr 1
    -- Swap products over v and e
    have hswap : ∀ v : Fin N.nv,
        (∏ e ∈ univ.filter (fun e : Fin N.b => ¬ (N.src e = v ∨ N.dst e = v)), Fintype.card (C₀.map (πE e))) =
        ∏ e : Fin N.b, if ¬ (N.src e = v ∨ N.dst e = v) then Fintype.card (C₀.map (πE e)) else 1 := fun v => by
      rw [Finset.prod_filter]
    simp_rw [hswap]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 1
    have hcard_noninc : (univ.filter fun v : Fin N.nv => ¬ (N.src e = v ∨ N.dst e = v)).card = N.nv - 2 := by
      have hcompl : (univ.filter fun v : Fin N.nv => ¬ (N.src e = v ∨ N.dst e = v)) =
          univ \ {N.src e, N.dst e} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
        tauto
      rw [hcompl, Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_pair (hloopless e)]
    exact hcard_noninc
  rw [hLHS, hChat_card, ← Finset.prod_pow] at hprod
  -- Cancel ∏ e, |C₀.map (πE e)|^(N.nv - 2) > 0
  have hcard_pos : ∀ e : Fin N.b, 0 < Fintype.card (C₀.map (πE e)) := fun e =>
    Fintype.card_pos_iff.2 ⟨⟨0, (C₀.map (πE e)).zero_mem⟩⟩
  have hcard_ineq : ∏ v : Fin N.nv, Fintype.card (C₀.map (πV v)) ≤
      Fintype.card C₀ * ∏ e : Fin N.b, Fintype.card (C₀.map (πE e)) := by
    by_cases hnv1 : N.nv = 1
    · -- If N.nv = 1, there can be no loopless edges (N.b = 0)
      have hb0 : IsEmpty (Fin N.b) := ⟨fun e => hloopless e (Fin.ext (by have := (N.src e).isLt; have := (N.dst e).isLt; omega))⟩
      simp only [Finset.prod_eq_one (fun e _ => isEmptyElim e), mul_one] at hprod ⊢
      exact hprod
    · have hnv2 : 2 ≤ N.nv := by omega
      have hpow_split : ∀ e : Fin N.b,
          Fintype.card (C₀.map (πE e)) ^ (N.nv - 1) =
          Fintype.card (C₀.map (πE e)) * Fintype.card (C₀.map (πE e)) ^ (N.nv - 2) := fun e => by
        rw [← pow_succ', show N.nv - 2 + 1 = N.nv - 1 by omega]
      simp_rw [hpow_split, Finset.prod_mul_distrib] at hprod
      have hpos : 0 < ∏ e : Fin N.b, Fintype.card (C₀.map (πE e)) ^ (N.nv - 2) :=
        Finset.prod_pos fun e _ => pow_pos (hcard_pos e) _
      rw [← mul_assoc] at hprod
      exact Nat.le_of_mul_le_mul_right hprod hpos
  -- Step 4: Match each entropy term in N.Bethe (N.profile H hq) with log2 of subgroup card
  have hsub_eq : ∀ S : Finset (Fin (N.a + N.b + 1)),
      subsetEntropyVec (N.gibbsDist H hq) S =
      shannonEntropy ((N.gibbsOmega H hq).map fun ω => fun (i : S) => N.enc ω i.1) := fun S => by
    unfold subsetEntropyVec Net.gibbsDist; rw [map_comp_eq]; rfl
  have hS0 : subsetEntropyVec (N.gibbsDist H hq) {Fin.last (N.a + N.b)} = 0 := by
    rw [hsub_eq]
    have hconst : shannonEntropy ((N.gibbsOmega H hq).map (fun ω => ω.2.2)) = 0 := by
      have h1 := ent_of_const_on ((N.gibbsOmega H hq).map (fun ω => ω.2.2)) {0} 1
        (fun s hs => by
          rw [mem_singleton.1 hs, map_pmf]
          have : ∀ ω : Net.Omega N q D 1, ω.2.2 = 0 := fun ω => Subsingleton.elim _ _
          simp [this, (N.gibbsOmega H hq).sum_one])
        (fun s hs => by exfalso; exact hs (mem_singleton.2 (Subsingleton.elim _ _)))
      simpa [log2] using h1
    rw [← hconst]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    simp only [Subsingleton.elim ω.2.2 ω'.2.2, iff_true]
    funext ⟨i, hi⟩
    rcases mem_singleton.1 hi with rfl
    exact Fin.ext (by simp [Net.enc, Subsingleton.elim ω.2.2 ω'.2.2])
  have henc_edge : ∀ (ω : (Fin N.a → Fin q) × (Fin N.b → Fin D) × Fin 1) (e : Fin N.b),
      (N.enc ω (N.edgeIdx e).castSucc).val = (ω.2.1 e).val := by
    intro ω e
    unfold Net.enc Net.edgeIdx
    rw [Fin.lastCases_castSucc, Fin.addCases_right]
    rfl
  have hprof_star : ∀ v : Fin N.nv, N.profile H hq (N.star v) = log2 (Fintype.card (C₀.map (πV v)) : ℝ) := by
    intro v
    unfold Net.profile
    rw [hS0, sub_zero, hsub_eq, ← ent_coset_map P_T C₀ t₀ _ hPT_coset (πV v)]
    rw [show P_T.map (πV v) = (N.gibbsOmega H hq).map (fun ω => πV v (fun e => φ (ω.2.1 e))) from
      map_comp_eq _ _ _]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      funext ⟨e, he⟩
      have hmem : (N.edgeIdx e).castSucc ∈ (N.star v).map Fin.castSuccEmb ∪ {Fin.last _} :=
        mem_union_left _ (mem_map.2 ⟨N.edgeIdx e, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, he⟩), rfl⟩)
      have hv := congrArg (fun f => (f ⟨_, hmem⟩).val) h
      have hval : ω.2.1 e = ω'.2.1 e := Fin.ext (by
        have h1 := henc_edge ω e
        have h2 := henc_edge ω' e
        dsimp only at hv; linarith)
      simp [πV, hval]
    · intro h
      funext ⟨k, hk⟩
      simp only [mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hk
      rcases hk with ⟨j, hj, rfl⟩ | rfl
      · simp only [Net.star, mem_image, mem_filter, mem_univ, true_and] at hj
        obtain ⟨e, he, rfl⟩ := hj
        have h1 : φ (ω.2.1 e) = φ (ω'.2.1 e) := congrFun h ⟨e, he⟩
        have h2 : ω.2.1 e = ω'.2.1 e := φ.injective h1
        exact Fin.ext (by rw [henc_edge ω e, henc_edge ω' e, h2])
      · exact Fin.ext (by simp [Net.enc, Subsingleton.elim ω.2.2 ω'.2.2])
  have hprof_edge : ∀ e : Fin N.b, N.profile H hq {N.edgeIdx e} = log2 (Fintype.card (C₀.map (πE e)) : ℝ) := by
    intro e
    unfold Net.profile
    rw [hS0, sub_zero, hsub_eq, ← ent_coset_map P_T C₀ t₀ _ hPT_coset (πE e)]
    rw [show P_T.map (πE e) = (N.gibbsOmega H hq).map (fun ω => πE e (fun e' => φ (ω.2.1 e'))) from
      map_comp_eq _ _ _]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      have hmem : (N.edgeIdx e).castSucc ∈ ({N.edgeIdx e} : Finset _).map Fin.castSuccEmb ∪ {Fin.last _} :=
        by simp
      have hv := congrArg (fun f => (f ⟨_, hmem⟩).val) h
      have hval : ω.2.1 e = ω'.2.1 e := Fin.ext (by
        have h1 := henc_edge ω e
        have h2 := henc_edge ω' e
        dsimp only at hv; linarith)
      simp [πE, hval]
    · intro h
      have hval : ω.2.1 e = ω'.2.1 e := φ.injective h
      funext ⟨k, hk⟩
      simp only [mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hk
      rcases hk with ⟨j, rfl, rfl⟩ | rfl
      · exact Fin.ext (by rw [henc_edge ω e, henc_edge ω' e, hval])
      · exact Fin.ext (by simp [Net.enc, Subsingleton.elim ω.2.2 ω'.2.2])
  have hprof_allE : N.profile H hq N.allEdges = log2 (Fintype.card C₀ : ℝ) := by
    unfold Net.profile
    rw [hS0, sub_zero, hsub_eq]
    have hPT_ent : shannonEntropy P_T = log2 (Fintype.card C₀ : ℝ) := by
      have h := ent_coset_map P_T C₀ t₀ _ hPT_coset (AddMonoidHom.id _)
      have hmap : P_T.map (AddMonoidHom.id _) = P_T := by
        apply probDist_ext; intro t; rw [map_pmf]
        rw [Finset.sum_eq_single t]
        · simp
        · intro x _ hne; exact if_neg hne
        · intro h'; exact absurd (mem_univ _) h'
      rw [hmap] at h
      have hC0_map : C₀.map (AddMonoidHom.id _) = C₀ := AddSubgroup.map_id C₀
      rwa [hC0_map] at h
    rw [← hPT_ent]
    refine ent_eq_of_ker _ _ _ fun ω ω' => ?_
    constructor
    · intro h
      funext e
      have hmem : (N.edgeIdx e).castSucc ∈ N.allEdges.map Fin.castSuccEmb ∪ {Fin.last _} :=
        mem_union_left _ (mem_map.2 ⟨N.edgeIdx e, mem_image_of_mem _ (mem_univ e), rfl⟩)
      have hv := congrArg (fun f => (f ⟨_, hmem⟩).val) h
      have hval : ω.2.1 e = ω'.2.1 e := Fin.ext (by
        have h1 := henc_edge ω e
        have h2 := henc_edge ω' e
        dsimp only at hv; linarith)
      rw [hval]
    · intro h
      have hval : ∀ e, ω.2.1 e = ω'.2.1 e := fun e => φ.injective (congrFun h e)
      funext ⟨k, hk⟩
      simp only [mem_union, mem_map, mem_singleton, Fin.castSuccEmb_apply] at hk
      rcases hk with ⟨j, hj, rfl⟩ | rfl
      · simp only [Net.allEdges, mem_image, mem_univ, true_and] at hj
        obtain ⟨e, rfl⟩ := hj
        exact Fin.ext (by rw [henc_edge ω e, henc_edge ω' e, hval e])
      · exact Fin.ext (by simp [Net.enc, Subsingleton.elim ω.2.2 ω'.2.2])
  -- Take log2 of hcard_ineq
  unfold Net.Bethe
  rw [hprof_allE]
  simp_rw [hprof_star, hprof_edge]
  have hlog2pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold log2
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hlog2pos.le
  have hVpos : ∀ v : Fin N.nv, (0 : ℝ) < Fintype.card (C₀.map (πV v)) := fun v => by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨(⟨0, (C₀.map (πV v)).zero_mem⟩ : C₀.map (πV v))⟩)
  have hEpos : ∀ e : Fin N.b, (0 : ℝ) < Fintype.card (C₀.map (πE e)) := fun e => by
    exact_mod_cast hcard_pos e
  have hC0pos : (0 : ℝ) < Fintype.card C₀ := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨(⟨0, C₀.zero_mem⟩ : C₀)⟩)
  rw [← Real.log_prod (fun v _ => (hVpos v).ne'),
      ← Real.log_prod (fun e _ => (hEpos e).ne'),
      ← Real.log_mul hC0pos.ne' (Finset.prod_pos (fun e _ => hEpos e)).ne']
  refine Real.log_le_log (Finset.prod_pos fun v _ => hVpos v) ?_
  exact_mod_cast hcard_ineq

end CosetBethe

/-! ### Part 2: Deterministic causal zero-error network codes (Lemma 2(2)) -/

section CausalBethe

/-- Auxiliary entropy helpers for arbitrary finite random variables via `entropic_isPolymatroid`. -/
private lemma ent_nonneg {Ω α : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype α] [DecidableEq α]
    (P : ProbDist Ω) (f : Ω → α) :
    0 ≤ shannonEntropy (P.map f) :=
  shannonEntropy_nonneg (P.map f)

/-- Three-variable polymatroid encoding of `(f, g, h)` on `ProbDist Ω`. -/
private lemma three_var_poly {Ω α β γ : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    shannonEntropy (P.map fun ω => ((f ω, g ω), h ω)) + shannonEntropy (P.map h) ≤
      shannonEntropy (P.map fun ω => (f ω, h ω)) + shannonEntropy (P.map fun ω => (g ω, h ω)) := by
  classical
  let eA := Fintype.equivFin α
  let eB := Fintype.equivFin β
  let eC := Fintype.equivFin γ
  let M := max (max (Fintype.card α) (Fintype.card β)) (Fintype.card γ) + 1
  let enc : Ω → (Fin 3 → Fin M) := fun ω i =>
    match i with
    | ⟨0, _⟩ => ⟨(eA (f ω)).val, by have := (eA (f ω)).isLt; omega⟩
    | ⟨1, _⟩ => ⟨(eB (g ω)).val, by have := (eB (g ω)).isLt; omega⟩
    | ⟨2, _⟩ => ⟨(eC (h ω)).val, by have := (eC (h ω)).isLt; omega⟩
  let Q : ProbDist (Fin 3 → Fin M) := P.map enc
  have hpoly := InfoTheory.Known.entropic_isPolymatroid ⟨M, Q, fun _ => rfl⟩
  have hsub := hpoly.2.2 ({0, 2} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
  have hU : ({0, 2} : Finset (Fin 3)) ∪ ({1, 2} : Finset (Fin 3)) = ({0, 1, 2} : Finset (Fin 3)) := by decide
  have hI : ({0, 2} : Finset (Fin 3)) ∩ ({1, 2} : Finset (Fin 3)) = ({2} : Finset (Fin 3)) := by decide
  rw [hU, hI] at hsub
  have hker : ∀ S : Finset (Fin 3), subsetEntropyVec Q S =
      shannonEntropy (P.map fun ω => fun (i : S) => enc ω i.1) := fun S => by
    unfold subsetEntropyVec
    rw [map_comp_eq]
    rfl
  rw [hker, hker, hker, hker] at hsub
  have h012 : shannonEntropy (P.map fun ω => fun (i : ({0, 1, 2} : Finset (Fin 3))) => enc ω i.1) =
      shannonEntropy (P.map fun ω => ((f ω, g ω), h ω)) := by
    refine ent_eq_of_ker P _ _ fun ω ω' => ?_
    constructor
    · intro hEq
      have h0 := congrArg (fun u => (u ⟨0, by decide⟩).val) hEq
      have h1 := congrArg (fun u => (u ⟨1, by decide⟩).val) hEq
      have h2 := congrArg (fun u => (u ⟨2, by decide⟩).val) hEq
      simp only [enc] at h0 h1 h2
      exact Prod.ext (Prod.ext (eA.injective (Fin.ext h0)) (eB.injective (Fin.ext h1)))
        (eC.injective (Fin.ext h2))
    · intro hEq
      rcases Prod.mk.inj hEq with ⟨hfg, hh⟩
      rcases Prod.mk.inj hfg with ⟨hf, hg⟩
      funext ⟨i, hi⟩
      fin_cases i <;> simp [enc, hf, hg, hh]
  have h02 : shannonEntropy (P.map fun ω => fun (i : ({0, 2} : Finset (Fin 3))) => enc ω i.1) =
      shannonEntropy (P.map fun ω => (f ω, h ω)) := by
    refine ent_eq_of_ker P _ _ fun ω ω' => ?_
    constructor
    · intro hEq
      have h0 := congrArg (fun u => (u ⟨0, by decide⟩).val) hEq
      have h2 := congrArg (fun u => (u ⟨2, by decide⟩).val) hEq
      simp only [enc] at h0 h2
      exact Prod.ext (eA.injective (Fin.ext h0)) (eC.injective (Fin.ext h2))
    · intro hEq
      rcases Prod.mk.inj hEq with ⟨hf, hh⟩
      funext ⟨i, hi⟩
      rcases (by simpa using hi : i = 0 ∨ i = 2) with rfl | rfl <;> simp [enc, hf, hh]
  have h12 : shannonEntropy (P.map fun ω => fun (i : ({1, 2} : Finset (Fin 3))) => enc ω i.1) =
      shannonEntropy (P.map fun ω => (g ω, h ω)) := by
    refine ent_eq_of_ker P _ _ fun ω ω' => ?_
    constructor
    · intro hEq
      have h1 := congrArg (fun u => (u ⟨1, by decide⟩).val) hEq
      have h2 := congrArg (fun u => (u ⟨2, by decide⟩).val) hEq
      simp only [enc] at h1 h2
      exact Prod.ext (eB.injective (Fin.ext h1)) (eC.injective (Fin.ext h2))
    · intro hEq
      rcases Prod.mk.inj hEq with ⟨hg, hh⟩
      funext ⟨i, hi⟩
      rcases (by simpa using hi : i = 1 ∨ i = 2) with rfl | rfl <;> simp [enc, hg, hh]
  have h2 : shannonEntropy (P.map fun ω => fun (i : ({2} : Finset (Fin 3))) => enc ω i.1) =
      shannonEntropy (P.map h) := by
    refine ent_eq_of_ker P _ _ fun ω ω' => ?_
    constructor
    · intro hEq
      have h2' := congrArg (fun u => (u ⟨2, by decide⟩).val) hEq
      simp only [enc] at h2'
      exact eC.injective (Fin.ext h2')
    · intro hh
      funext ⟨i, hi⟩
      rcases mem_singleton.1 hi with rfl
      simp [enc, hh]
  linarith

/-- If `f` is determined by `g` on the support of `P`, then `H(f, g) = H(g)`. -/
private lemma ent_pair_eq_right_of_det {Ω α β : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β)
    (hdet : ∀ ω ω', 0 < P.pmf ω → 0 < P.pmf ω' → g ω = g ω' → f ω = f ω') :
    shannonEntropy (P.map fun ω => (f ω, g ω)) = shannonEntropy (P.map g) := by
  classical
  -- Show both entropies equal via support-aware bijection: for each b with P(g = b) > 0,
  -- there is a unique a with P(f = a, g = b) > 0, and its probability equals P(g = b).
  unfold shannonEntropy
  congr 1
  -- Rewrite LHS sum over (a, b) by summing over b first, then a
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hpos : 0 < (P.map g).pmf b
  · rw [map_pmf] at hpos
    have hex : ∃ ω₀ : Ω, g ω₀ = b ∧ 0 < P.pmf ω₀ := by
      by_contra h; push_neg at h
      have h0 : ∑ ω : Ω, (if g ω = b then P.pmf ω else 0) ≤ 0 :=
        Finset.sum_nonpos fun ω _ => by
          split_ifs with hg
          · exact h ω hg
          · rfl
      have hpos' : 0 < ∑ ω : Ω, (if g ω = b then P.pmf ω else 0) := by convert hpos
      exact not_lt_of_ge h0 hpos'
    obtain ⟨ω₀, hω₀g, hω₀p⟩ := hex
    rw [Finset.sum_eq_single (f ω₀)]
    · have hpmf : (P.map fun ω => (f ω, g ω)).pmf (f ω₀, b) = (P.map g).pmf b := by
        rw [map_pmf, map_pmf]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases hg : g ω = b
        · by_cases hp : 0 < P.pmf ω
          · have hf : f ω = f ω₀ := hdet ω ω₀ hp hω₀p (hg.trans hω₀g.symm)
            simp [hg, hf]
          · have hp0 : P.pmf ω = 0 := le_antisymm (not_lt.1 hp) (P.nonneg ω)
            simp [hp0]
        · simp [hg]
      rw [hpmf]
    · intro a _ hne
      have hpmf0 : (P.map fun ω => (f ω, g ω)).pmf (a, b) = 0 := by
        rw [map_pmf]
        refine Finset.sum_eq_zero fun ω _ => ?_
        split_ifs with hfg
        · by_contra hp
          have hppos : 0 < P.pmf ω := lt_of_le_of_ne (P.nonneg ω) (Ne.symm hp)
          have hf := hdet ω ω₀ hppos hω₀p ((Prod.mk.inj hfg).2.trans hω₀g.symm)
          exact hne ((Prod.mk.inj hfg).1.symm.trans hf)
        · rfl
      simp [hpmf0, negPLogP]
    · intro h; exact absurd (mem_univ _) h
  · have hgb0 : (P.map g).pmf b = 0 := le_antisymm (not_lt.1 hpos) ((P.map g).nonneg b)
    rw [hgb0, show negPLogP 0 = 0 by simp [negPLogP]]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hle : (P.map fun ω => (f ω, g ω)).pmf (a, b) ≤ (P.map g).pmf b := by
      rw [map_pmf, map_pmf]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with h1 h2
      · rfl
      · exact absurd (Prod.mk.inj h1).2 h2
      · exact P.nonneg ω
      · rfl
    have h0 : (P.map fun ω => (f ω, g ω)).pmf (a, b) = 0 :=
      le_antisymm (hle.trans hgb0.le) ((P.map _).nonneg _)
    simp [h0, negPLogP]

/-- Conditioning reduces entropy when `h` is a function of `g` on the support of `P`. -/
private lemma condEnt_le_of_det {Ω α β γ : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (hdet : ∀ ω ω', 0 < P.pmf ω → 0 < P.pmf ω' → g ω = g ω' → h ω = h ω') :
    shannonEntropy (P.map fun ω => (f ω, g ω)) - shannonEntropy (P.map g) ≤
      shannonEntropy (P.map fun ω => (f ω, h ω)) - shannonEntropy (P.map h) := by
  have h3 := three_var_poly P f g h
  have hgh : shannonEntropy (P.map fun ω => (g ω, h ω)) = shannonEntropy (P.map g) := by
    have h1 := ent_pair_eq_right_of_det P h g hdet
    have h2 : shannonEntropy (P.map fun ω => (g ω, h ω)) = shannonEntropy (P.map fun ω => (h ω, g ω)) :=
      ent_eq_of_ker P _ _ fun _ _ => by simp [Prod.ext_iff, and_comm]
    linarith
  have hfgh : shannonEntropy (P.map fun ω => ((f ω, g ω), h ω)) = shannonEntropy (P.map fun ω => (f ω, g ω)) := by
    have h1 := ent_pair_eq_right_of_det P h (fun ω => (f ω, g ω)) (fun ω ω' p p' hfg =>
      hdet ω ω' p p' (Prod.mk.inj hfg).2)
    have h2 : shannonEntropy (P.map fun ω => ((f ω, g ω), h ω)) =
        shannonEntropy (P.map fun ω => (h ω, (f ω, g ω))) :=
      ent_eq_of_ker P _ _ fun _ _ => by simp [Prod.ext_iff, and_comm]
    linarith
  linarith

/-- Product probability distribution on independent finite-support messages `∀ i, Fin (card i)`. -/
noncomputable def prodProbDist {a : ℕ} {card : Fin a → ℕ}
    (dist : ∀ i : Fin a, ProbDist (Fin (card i))) : ProbDist (∀ i : Fin a, Fin (card i)) where
  pmf μ := ∏ i : Fin a, (dist i).pmf (μ i)
  nonneg μ := Finset.prod_nonneg fun i _ => (dist i).nonneg (μ i)
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (dist i).sum_one

/-- Entropy of a product distribution is the sum of the marginal entropies. -/
private lemma ent_prodProbDist {a : ℕ} {card : Fin a → ℕ}
    (dist : ∀ i : Fin a, ProbDist (Fin (card i))) :
    shannonEntropy (prodProbDist dist) = ∑ i : Fin a, shannonEntropy (dist i) := by
  classical
  induction a with
  | zero =>
    have h1 : (prodProbDist dist).pmf (fun i => Fin.elim0 i) = 1 := by
      dsimp [prodProbDist]; exact Finset.prod_empty
    have huniq : ∀ μ : (i : Fin 0) → Fin (card i), μ = fun i => Fin.elim0 i := fun μ =>
      funext fun i => Fin.elim0 i
    unfold shannonEntropy
    rw [Fin.sum_univ_zero]
    rw [Finset.sum_eq_single (fun i => Fin.elim0 i)]
    · rw [h1]; unfold negPLogP log2; norm_num
    · intro μ _ hne; exact absurd (huniq μ) hne
    · intro h; exact absurd (mem_univ _) h
  | succ n ih =>
    let e : ((i : Fin (n + 1)) → Fin (card i)) ≃ Fin (card 0) × ((i : Fin n) → Fin (card i.succ)) :=
      { toFun := fun μ => (μ 0, fun i => μ i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun μ => by funext i; refine Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => Prod.ext rfl rfl }
    let P0 := dist 0
    let Prest := prodProbDist (fun i : Fin n => dist i.succ)
    have hpmf : ∀ μ, (prodProbDist dist).pmf μ = P0.pmf (e μ).1 * Prest.pmf (e μ).2 := fun μ => by
      simp [prodProbDist, P0, Prest, e, Fin.prod_univ_succ]
    have hent : shannonEntropy (prodProbDist dist) = shannonEntropy P0 + shannonEntropy Prest := by
      unfold shannonEntropy
      rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
      simp_rw [hpmf, e.apply_symm_apply]
      have hterm : ∀ x y, negPLogP (P0.pmf x * Prest.pmf y) =
          negPLogP (P0.pmf x) * Prest.pmf y + P0.pmf x * negPLogP (Prest.pmf y) := by
        intro x y
        by_cases hx : P0.pmf x = 0
        · simp [hx, negPLogP]
        by_cases hy : Prest.pmf y = 0
        · simp [hy, negPLogP]
        have hxpos : 0 < P0.pmf x := lt_of_le_of_ne (P0.nonneg x) (Ne.symm hx)
        have hypos : 0 < Prest.pmf y := lt_of_le_of_ne (Prest.nonneg y) (Ne.symm hy)
        have hxy : 0 < P0.pmf x * Prest.pmf y := mul_pos hxpos hypos
        simp only [negPLogP, not_le.2 hxpos, not_le.2 hypos, not_le.2 hxy, ↓reduceIte,
          log2, Real.log_mul hx hy]
        ring
      calc ∑ x, ∑ y, negPLogP (P0.pmf x * Prest.pmf y)
          = ∑ x, ∑ y, (negPLogP (P0.pmf x) * Prest.pmf y + P0.pmf x * negPLogP (Prest.pmf y)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hterm x y
        _ = (∑ x, negPLogP (P0.pmf x) * ∑ y, Prest.pmf y) +
            (∑ x, P0.pmf x) * (∑ y, negPLogP (Prest.pmf y)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = (∑ x, negPLogP (P0.pmf x)) + (∑ y, negPLogP (Prest.pmf y)) := by
            rw [Prest.sum_one, P0.sum_one, one_mul]; simp_rw [mul_one]
    rw [hent, Fin.sum_univ_succ, ih]

/-- A deterministic causal network protocol on `N` with `K` chronological directed transmissions
and independent finite-support messages, each originating at a unique source `srcMsg i ∈ N.sees i`. -/
structure CausalProtocol (N : Net) where
  msgCard : Fin N.a → ℕ
  msgCard_pos : ∀ i, 0 < msgCard i
  msgDist : ∀ i, ProbDist (Fin (msgCard i))
  srcMsg : Fin N.a → Fin N.nv
  srcMsg_mem : ∀ i, srcMsg i ∈ N.sees i
  sees_two : ∀ i, 2 ≤ (N.sees i).card
  K : ℕ
  stepCard : Fin K → ℕ
  stepCard_pos : ∀ k, 0 < stepCard k
  edge : Fin K → Fin N.b
  sender : Fin K → Fin N.nv
  sender_inc : ∀ k, N.src (edge k) = sender k ∨ N.dst (edge k) = sender k
  enc : ∀ k : Fin K,
    (∀ i : {i : Fin N.a // srcMsg i = sender k}, Fin (msgCard i.1)) →
    (∀ j : {j : Fin K // j.val < k.val ∧ (N.src (edge j) = sender k ∨ N.dst (edge j) = sender k)},
      Fin (stepCard j.1)) →
    Fin (stepCard k)

/-- The source messages originating at vertex `v`. -/
def CausalProtocol.srcTuple {N : Net} (C : CausalProtocol N) (μ : ∀ i, Fin (C.msgCard i))
    (v : Fin N.nv) : ∀ i : {i : Fin N.a // C.srcMsg i = v}, Fin (C.msgCard i.1) :=
  fun i => μ i.1

/-- Chronological execution of `C` up to step `< n`. -/
def CausalProtocol.runAux {N : Net} (C : CausalProtocol N) (μ : ∀ i, Fin (C.msgCard i)) :
    ∀ n : ℕ, ∀ k : Fin C.K, k.val < n → Fin (C.stepCard k)
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk =>
    C.enc k (C.srcTuple μ (C.sender k))
      (fun j => C.runAux μ n j.1 (by have := j.2.1; omega))

private lemma CausalProtocol.runAux_indep {N : Net} (C : CausalProtocol N)
    (μ : ∀ i, Fin (C.msgCard i)) :
    ∀ n m : ℕ, ∀ (k : Fin C.K) (hn : k.val < n) (hm : k.val < m),
      C.runAux μ n k hn = C.runAux μ m k hm
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | _, 0, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m + 1, k, hn, hm => by
    unfold CausalProtocol.runAux
    congr 1; funext j
    exact C.runAux_indep μ n m j.1 _ _

/-- Full chronological transcript `T(μ)` of a causal protocol. -/
def CausalProtocol.run {N : Net} (C : CausalProtocol N) (μ : ∀ i, Fin (C.msgCard i)) :
    ∀ k : Fin C.K, Fin (C.stepCard k) :=
  fun k => C.runAux μ C.K k k.isLt

lemma CausalProtocol.run_eq {N : Net} (C : CausalProtocol N) (μ : ∀ i, Fin (C.msgCard i))
    (k : Fin C.K) :
    C.run μ k = C.enc k (C.srcTuple μ (C.sender k)) (fun j => C.run μ j.1) := by
  have h1 : C.run μ k = C.runAux μ (k.val + 1) k (Nat.lt_succ_self _) :=
    C.runAux_indep μ C.K (k.val + 1) k k.isLt (Nat.lt_succ_self _)
  rw [h1]
  unfold CausalProtocol.runAux
  congr 1; funext j
  exact C.runAux_indep μ k.val C.K j.1 j.2.1 j.1.isLt

/-- Full transcript seen at vertex `v`. -/
def CausalProtocol.vertView {N : Net} (C : CausalProtocol N) (μ : ∀ i, Fin (C.msgCard i))
    (v : Fin N.nv) :
    ∀ k : {k : Fin C.K // N.src (C.edge k) = v ∨ N.dst (C.edge k) = v}, Fin (C.stepCard k.1) :=
  fun k => C.run μ k.1

/-- Full transcript on edge `e`. -/
def CausalProtocol.edgeView {N : Net} (C : CausalProtocol N) (μ : ∀ i, Fin (C.msgCard i))
    (e : Fin N.b) :
    ∀ k : {k : Fin C.K // C.edge k = e}, Fin (C.stepCard k.1) :=
  fun k => C.run μ k.1

/-- A deterministic causal zero-error network code: a `CausalProtocol` together with
zero-error local decoders on the product support `∀ i, 0 < (msgDist i).pmf (μ i)`. -/
structure CausalCode (N : Net) extends CausalProtocol N where
  dec : ∀ v : Fin N.nv, ∀ i : N.Seen v,
    (∀ j : {j : Fin N.a // srcMsg j = v}, Fin (msgCard j.1)) →
    (∀ k : {k : Fin K // N.src (edge k) = v ∨ N.dst (edge k) = v}, Fin (stepCard k.1)) →
    Fin (msgCard i.1)
  zero_error : ∀ (μ : ∀ i, Fin (msgCard i)),
    (∀ i, 0 < (msgDist i).pmf (μ i)) →
    ∀ v (i : N.Seen v), dec v i (toCausalProtocol.srcTuple μ v) (toCausalProtocol.vertView μ v) = μ i.1

/-- Local decodability on the product support for every deterministic causal zero-error network code. -/
theorem causal_local_dec {N : Net} (C : CausalCode N)
    (v : Fin N.nv) (i : N.Seen v)
    (μ μ' : ∀ j, Fin (C.msgCard j))
    (hμ : ∀ j, 0 < (C.msgDist j).pmf (μ j))
    (hμ' : ∀ j, 0 < (C.msgDist j).pmf (μ' j))
    (hview : C.vertView μ v = C.vertView μ' v) :
    μ i.1 = μ' i.1 := by
  classical
  -- Hybrid input μ̃ equal to μ on messages originating at v, and to μ' otherwise
  let μt : ∀ j, Fin (C.msgCard j) := fun j => if C.srcMsg j = v then μ j else μ' j
  have hμt : ∀ j, 0 < (C.msgDist j).pmf (μt j) := fun j => by
    dsimp [μt]; split_ifs
    · exact hμ j
    · exact hμ' j
  -- By strong induction on k.val, C.run μt k = C.run μ' k for all k
  have hrun : ∀ n : ℕ, ∀ k : Fin C.K, k.val < n → C.run μt k = C.run μ' k := by
    intro n
    induction n with
    | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro k hk
      rw [C.run_eq μt k, C.run_eq μ' k]
      by_cases hs : C.sender k = v
      · -- Sender is v: μt agrees with μ on srcTuple v, and past on ∂v agrees with μ' hence with μ
        have hsrc : C.srcTuple μt (C.sender k) = C.srcTuple μ (C.sender k) := by
          funext ⟨j, hj⟩; simp [CausalProtocol.srcTuple, μt, hj.trans hs]
        have hpast : (fun j : {j : Fin C.K // j.val < k.val ∧ (N.src (C.edge j) = C.sender k ∨ N.dst (C.edge j) = C.sender k)} =>
            C.run μt j.1) = (fun (j : {j : Fin C.K // j.val < k.val ∧ (N.src (C.edge j) = C.sender k ∨ N.dst (C.edge j) = C.sender k)}) => C.run μ j.1) := by
          funext ⟨j, hjlt, hjinc⟩
          rw [ih j (by omega)]
          have hjv : N.src (C.edge j) = v ∨ N.dst (C.edge j) = v := hs ▸ hjinc
          exact (congrFun hview ⟨j, hjv⟩).symm
        rw [hsrc, hpast, ← C.run_eq μ k, ← C.run_eq μ' k]
        have hkv : N.src (C.edge k) = v ∨ N.dst (C.edge k) = v := hs ▸ C.sender_inc k
        exact congrFun hview ⟨k, hkv⟩
      · -- Sender is not v: μt agrees with μ' on srcTuple (sender k), and past agrees by IH
        have hsrc : C.srcTuple μt (C.sender k) = C.srcTuple μ' (C.sender k) := by
          funext ⟨j, hj⟩
          have hne : C.srcMsg j ≠ v := fun h => hs (hj.symm.trans h)
          simp [CausalProtocol.srcTuple, μt, hne]
        have hpast : (fun j : {j : Fin C.K // j.val < k.val ∧ (N.src (C.edge j) = C.sender k ∨ N.dst (C.edge j) = C.sender k)} =>
            C.run μt j.1) = (fun (j : {j : Fin C.K // j.val < k.val ∧ (N.src (C.edge j) = C.sender k ∨ N.dst (C.edge j) = C.sender k)}) => C.run μ' j.1) := by
          funext ⟨j, hjlt, _⟩; exact ih j (by omega)
        rw [hsrc, hpast]
  have hrun_all : C.run μt = C.run μ' := funext fun k => hrun C.K k k.isLt
  -- Pick w ∈ N.sees i.1 \ {v} since |N.sees i.1| ≥ 2
  have hex_w : ∃ w ∈ N.sees i.1, w ≠ v := by
    have hlt : 1 < (N.sees i.1).card := by have := C.sees_two i.1; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hlt
    by_cases hav : a = v
    · exact ⟨b, hb, fun h => hab (hav.trans h.symm)⟩
    · exact ⟨a, ha, hav⟩
  obtain ⟨w, hw_mem, hw_ne⟩ := hex_w
  by_cases hsi : C.srcMsg i.1 = v
  · -- w decodes μt i.1 = μ i.1 and has same srcTuple and vertView under μt as under μ'
    have hdec_t := C.zero_error μt hμt w ⟨i.1, hw_mem⟩
    have hdec_p := C.zero_error μ' hμ' w ⟨i.1, hw_mem⟩
    have hsrc_w : C.srcTuple μt w = C.srcTuple μ' w := by
      funext ⟨j, hj⟩
      have hne : C.srcMsg j ≠ v := fun h => hw_ne (hj.symm.trans h)
      simp [CausalProtocol.srcTuple, μt, hne]
    have hview_w : C.vertView μt w = C.vertView μ' w := by
      funext k; simp [CausalProtocol.vertView, hrun_all]
    rw [hsrc_w, hview_w, hdec_p] at hdec_t
    simpa [μt, hsi] using hdec_t.symm
  · -- v decodes μt i.1 = μ' i.1 and has same srcTuple and vertView under μt as under μ
    have hdec_t := C.zero_error μt hμt v i
    have hdec_m := C.zero_error μ hμ v i
    have hsrc_v : C.srcTuple μt v = C.srcTuple μ v := by
      funext ⟨j, hj⟩; simp [CausalProtocol.srcTuple, μt, hj]
    have hview_v : C.vertView μt v = C.vertView μ v := by
      funext k; simp [CausalProtocol.vertView, hrun_all]
      exact (congrFun hview k).symm
    rw [hsrc_v, hview_v, hdec_m] at hdec_t
    simpa [μt, hsi] using hdec_t

/-- **Lemma 2(2) (Bethe inequality for deterministic causal zero-error network codes).**
For every deterministic causal zero-error network code on a finite loopless network `N`
with independent messages (each having a unique source `s_i ∈ S_i` and `|S_i| ≥ 2`),
`∑ v, H(T_v) ≤ H(T) + ∑ e, H(t_e)`. -/
theorem causal_bethe {N : Net} (hloopless : ∀ e, N.src e ≠ N.dst e) (C : CausalCode N) :
    ∑ v : Fin N.nv, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.vertView μ v) ≤
      shannonEntropy ((prodProbDist C.msgDist).map C.run) +
      ∑ e : Fin N.b, shannonEntropy ((prodProbDist C.msgDist).map fun μ => C.edgeView μ e) := by
  classical
  let P := prodProbDist C.msgDist
  -- Step 1: H(μ) = H(T) since T is a function of μ and μ is a function of T on support of P
  have hH_msg_eq_T : shannonEntropy P = shannonEntropy (P.map C.run) := by
    have h1 : shannonEntropy (P.map fun μ => (μ, C.run μ)) = shannonEntropy P := by
      have ha := ent_pair_eq_right_of_det P C.run id (fun _ _ _ _ h => by dsimp at h; rw [h])
      have hb : shannonEntropy (P.map fun μ => (μ, C.run μ)) =
          shannonEntropy (P.map fun μ => (C.run μ, id μ)) :=
        ent_eq_of_ker P _ _ fun _ _ => by simp only [Prod.ext_iff, id_eq]; tauto
      have hid : P.map id = P := by
        apply probDist_ext; intro μ; rw [map_pmf]
        rw [Finset.sum_eq_single μ]
        · simp
        · intro x _ hne; exact if_neg hne
        · intro h; exact absurd (mem_univ _) h
      rw [hb, ha, hid]
    have h2 : shannonEntropy (P.map fun μ => (μ, C.run μ)) = shannonEntropy (P.map C.run) := by
      refine ent_pair_eq_right_of_det P id C.run fun μ μ' hμ hμ' hrun => ?_
      have hpos : ∀ j, 0 < (C.msgDist j).pmf (μ j) := fun j => by
        by_contra h0
        have hj0 : (C.msgDist j).pmf (μ j) = 0 := le_antisymm (not_lt.1 h0) ((C.msgDist j).nonneg _)
        have hP0 : P.pmf μ = 0 := Finset.prod_eq_zero (mem_univ j) hj0
        linarith
      have hpos' : ∀ j, 0 < (C.msgDist j).pmf (μ' j) := fun j => by
        by_contra h0
        have hj0 : (C.msgDist j).pmf (μ' j) = 0 := le_antisymm (not_lt.1 h0) ((C.msgDist j).nonneg _)
        have hP0 : P.pmf μ' = 0 := Finset.prod_eq_zero (mem_univ j) hj0
        linarith
      funext i
      exact causal_local_dec C (C.srcMsg i) ⟨i, C.srcMsg_mem i⟩ μ μ' hpos hpos'
        (funext fun k => congrFun hrun k.1)
    linarith
  -- Step 2: ∑ v, H(M_v) = H(μ) by independence
  have hsum_Mv : ∑ v : Fin N.nv, shannonEntropy (P.map fun μ => C.srcTuple μ v) = shannonEntropy P := by
    have hMv_eq : ∀ v : Fin N.nv,
        shannonEntropy (P.map fun μ => C.srcTuple μ v) =
          ∑ i ∈ univ.filter (fun i : Fin N.a => C.srcMsg i = v), shannonEntropy (C.msgDist i) := by
      intro v
      let S := univ.filter (fun i : Fin N.a => C.srcMsg i = v)
      let eS : Fin S.card ≃ {i : Fin N.a // C.srcMsg i = v} :=
        (S.equivFin.symm).trans
          { toFun := fun x => ⟨x.1, (mem_filter.1 x.2).2⟩
            invFun := fun x => ⟨x.1, mem_filter.2 ⟨mem_univ _, x.2⟩⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
      let Qv := prodProbDist (fun j : Fin S.card => C.msgDist (eS j).1)
      have hQv : P.map (fun μ (j : Fin S.card) => μ (eS j).1) = Qv := by
        apply probDist_ext; intro y
        rw [map_pmf]
        -- Sum over all μ agreeing with y on S
        let comp : Finset (Fin N.a) := univ.filter (fun i : Fin N.a => C.srcMsg i ≠ v)
        let eAll : (∀ i : Fin N.a, Fin (C.msgCard i)) ≃
            (∀ j : Fin S.card, Fin (C.msgCard (eS j).1)) × (∀ i : comp, Fin (C.msgCard i.1)) :=
          { toFun := fun μ => (fun j => μ (eS j).1, fun i => μ i.1)
            invFun := fun p i =>
              if h : C.srcMsg i = v then
                finCongr (congrArg C.msgCard (congrArg Subtype.val (eS.apply_symm_apply ⟨i, h⟩))) (p.1 (eS.symm ⟨i, h⟩))
              else p.2 ⟨i, mem_filter.2 ⟨mem_univ _, h⟩⟩
            left_inv := fun μ => funext fun i => by
              by_cases h : C.srcMsg i = v
              · simp only [h, ↓reduceDIte]
                have heq : (eS (eS.symm ⟨i, h⟩)).1 = i := congrArg Subtype.val (eS.apply_symm_apply ⟨i, h⟩)
                apply Fin.ext
                simp only [finCongr_apply, Fin.val_cast]
                exact congrArg (fun x => (μ x).val) heq
              · simp [h]
            right_inv := fun p => Prod.ext
              (funext fun j => by
                have h : C.srcMsg (eS j).1 = v := (eS j).2
                simp only [h, ↓reduceDIte]
                apply Fin.ext
                simp only [finCongr_apply, Fin.val_cast]
                have h1 : eS.symm ⟨(eS j).1, h⟩ = j := eS.symm_apply_apply j
                rw [h1])
              (funext fun ⟨i, hi⟩ => by
                have h : C.srcMsg i ≠ v := (mem_filter.1 hi).2
                simp [h]) }
        rw [← Fintype.sum_equiv eAll.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
        simp_rw [show ∀ a b, (fun j => eAll.symm (a, b) (eS j).1) = a from fun a b => by
          funext j; exact congrFun (congrArg Prod.fst (eAll.apply_symm_apply (a, b))) j]
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte]
          have hfac : ∀ b : (∀ i : comp, Fin (C.msgCard i.1)),
              P.pmf (eAll.symm (y, b)) = Qv.pmf y * ∏ i : comp, (C.msgDist i.1).pmf (b i) := by
            intro b
            dsimp only [P, Qv, prodProbDist]
            have hdisj : Disjoint S comp := disjoint_filter.2 fun _ _ h1 h2 => h2 h1
            have hunion : S ∪ comp = univ := by ext i; simp [S, comp]; tauto
            rw [← hunion, Finset.prod_union hdisj]
            congr 1
            · refine (Finset.prod_bij (fun j _ => (eS j).1) ?_ ?_ ?_ ?_).symm
              · intro j _; exact mem_filter.2 ⟨mem_univ _, (eS j).2⟩
              · intro j₁ _ j₂ _ h; exact eS.injective (Subtype.ext h)
              · intro i hi; exact ⟨eS.symm ⟨i, (mem_filter.1 hi).2⟩, mem_univ _,
                  congrArg Subtype.val (eS.apply_symm_apply ⟨i, (mem_filter.1 hi).2⟩)⟩
              · intro j _
                have h := congrFun (congrArg Prod.fst (eAll.apply_symm_apply (y, b))) j
                dsimp only [eAll, Equiv.coe_fn_mk] at h
                change (C.msgDist (eS j).1).pmf (y j) = (C.msgDist (eS j).1).pmf (eAll.symm (y, b) (eS j).1)
                rw [show eAll.symm (y, b) (eS j).1 = y j from h]
            · rw [Finset.prod_coe_sort_eq_attach]
              refine (Finset.prod_bij (fun i _ => i.1) ?_ ?_ ?_ ?_).symm
              · intro i _; exact i.2
              · intro i₁ _ i₂ _ h; exact Subtype.ext h
              · intro i hi; exact ⟨⟨i, hi⟩, mem_univ _, rfl⟩
              · intro i _
                have h := congrFun (congrArg Prod.snd (eAll.apply_symm_apply (y, b))) i
                dsimp only [eAll, Equiv.coe_fn_mk] at h
                change (C.msgDist i.1).pmf (b i) = (C.msgDist i.1).pmf (eAll.symm (y, b) i.1)
                rw [show eAll.symm (y, b) i.1 = b i from h]
          simp_rw [hfac, ← Finset.mul_sum]
          have hsum1 : ∑ b : (∀ i : comp, Fin (C.msgCard i.1)), ∏ i : comp, (C.msgDist i.1).pmf (b i) = 1 := by
            rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun i _ => (C.msgDist i.1).sum_one
          rw [hsum1, mul_one]
        · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg hne
        · intro h; exact absurd (mem_univ _) h
      have hker : shannonEntropy (P.map fun μ => C.srcTuple μ v) = shannonEntropy Qv := by
        rw [← hQv]
        refine ent_eq_of_ker P _ _ fun μ μ' => ?_
        constructor
        · intro h; funext j; exact congrFun h (eS j)
        · intro h; funext i
          have h1 := congrFun h (eS.symm i)
          have heq : (eS (eS.symm i)).1 = i.1 := congrArg Subtype.val (eS.apply_symm_apply i)
          apply Fin.ext
          have h2 : (μ (eS (eS.symm i)).1).val = (μ' (eS (eS.symm i)).1).val := congrArg Fin.val h1
          have h3 : (μ (eS (eS.symm i)).1).val = (μ i.1).val := congrArg (fun x => (μ x).val) heq
          have h4 : (μ' (eS (eS.symm i)).1).val = (μ' i.1).val := congrArg (fun x => (μ' x).val) heq
          change (μ i.1).val = (μ' i.1).val
          omega
      rw [hker, ent_prodProbDist]
      refine Finset.sum_bij (fun j _ => (eS j).1) ?_ ?_ ?_ ?_
      · intro j _; exact mem_filter.2 ⟨mem_univ _, (eS j).2⟩
      · intro j₁ _ j₂ _ h; exact eS.injective (Subtype.ext h)
      · intro i hi; exact ⟨eS.symm ⟨i, (mem_filter.1 hi).2⟩, mem_univ _,
          congrArg Subtype.val (eS.apply_symm_apply ⟨i, (mem_filter.1 hi).2⟩)⟩
      · intro _ _; rfl
    simp_rw [hMv_eq]
    rw [ent_prodProbDist]
    rw [← Finset.sum_biUnion]
    · congr 1; ext i; simp
    · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro i h1 h2; exact hne ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  -- Step 3: Prefix functions P_{v, t}, P_{e, t} and telescoping chain rules
  let prefV (v : Fin N.nv) (t : ℕ) (μ : ∀ i, Fin (C.msgCard i)) :
      ∀ k : {k : Fin C.K // k.val < t ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)}, Fin (C.stepCard k.1) :=
    fun k => C.run μ k.1
  let prefE (e : Fin N.b) (t : ℕ) (μ : ∀ i, Fin (C.msgCard i)) :
      ∀ k : {k : Fin C.K // k.val < t ∧ C.edge k = e}, Fin (C.stepCard k.1) :=
    fun k => C.run μ k.1
  -- Telescoping bound per vertex:
  -- H(prefV v t) ≤ (H(M_v) - H(M_v | prefV v t)) + ∑_{k < t, recv at v} H(X_k | prefE (edge k) k)
  -- Equivalently: H(prefV v t) + H(M_v, prefV v t) - H(prefV v t) ... wait:
  -- Let Φ(v, t) = H(prefV v t) - (H(M_v) + H(prefV v t) - H(M_v, prefV v t)) = H(M_v, prefV v t) - H(M_v)!!
  -- WHOA!! LOOK HOW INSANELY SIMPLE THAT IS:
  -- H(T_v) = H(M_v, T_v) - H(M_v | T_v) ≤ H(M_v, T_v) = H(M_v) + (H(M_v, T_v) - H(M_v))!
  -- Wait: H(M_v, prefV v (k+1)) - H(M_v, prefV v k) = H(X_k | M_v, prefV v k)!
  --   * If k is NOT incident to v: 0.
  --   * If k IS a SEND step of v: X_k is a deterministic function of (M_v, prefV v k), so H(X_k | M_v, prefV v k) = 0!!
  --   * If k IS a RECV step of v (edge e): prefE e k is a function of (M_v, prefV v k), so
  --     H(X_k | M_v, prefV v k) ≤ H(X_k | prefE e k) = H(prefE e (k+1)) - H(prefE e k)!!
  -- NO MUTUAL INFORMATION NEEDED AT ALL!! JUST TELESCOPING H(M_v, prefV v t)!!
  have hstep_v : ∀ (v : Fin N.nv) (t : ℕ), t ≤ C.K →
      shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v t μ)) ≤
        shannonEntropy (P.map fun μ => C.srcTuple μ v) +
        ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < t ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)),
          (shannonEntropy (P.map fun μ => prefE (C.edge k) (k.val + 1) μ) -
           shannonEntropy (P.map fun μ => prefE (C.edge k) k.val μ)) := by
    intro v t
    induction t with
    | zero =>
      intro _
      have hfilt : (univ.filter fun k : Fin C.K => k.val < 0 ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)) = ∅ := by
        ext k; simp
      rw [hfilt, Finset.sum_empty, add_zero]
      have heq : shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v 0 μ)) =
          shannonEntropy (P.map fun μ => C.srcTuple μ v) := by
        refine ent_eq_of_ker P _ _ fun μ μ' => ?_
        constructor
        · intro h; exact (Prod.mk.inj h).1
        · intro h; exact Prod.ext h (funext fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _))
      linarith
    | succ t ih =>
      intro ht
      have iht := ih (by omega)
      let k0 : Fin C.K := ⟨t, ht⟩
      by_cases hinc : N.src (C.edge k0) = v ∨ N.dst (C.edge k0) = v
      · -- Step k0 is incident to v
        have hpair : shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v (t + 1) μ)) =
            shannonEntropy (P.map fun μ => (C.run μ k0, (C.srcTuple μ v, prefV v t μ))) := by
          refine ent_eq_of_ker P _ _ fun μ μ' => ?_
          constructor
          · intro h
            rcases Prod.mk.inj h with ⟨hs, hp⟩
            refine Prod.ext ?_ (Prod.ext hs (funext fun ⟨j, hjlt, hjinc⟩ => ?_))
            · exact congrFun hp ⟨k0, Nat.lt_succ_self t, hinc⟩
            · exact congrFun hp ⟨j, Nat.lt_succ_of_lt hjlt, hjinc⟩
          · intro h
            rcases Prod.mk.inj h with ⟨hk0, hsp⟩
            rcases Prod.mk.inj hsp with ⟨hs, hp⟩
            refine Prod.ext hs (funext fun ⟨j, hjlt, hjinc⟩ => ?_)
            by_cases hjt : j.val = t
            · have : j = k0 := Fin.ext hjt; subst this; exact hk0
            · exact congrFun hp ⟨j, by omega, hjinc⟩
        by_cases hsend : C.sender k0 = v
        · -- Send step: X_{k0} is a deterministic function of (M_v, prefV v t)!
          have hfilt_eq : (univ.filter fun k : Fin C.K => k.val < t + 1 ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)) =
              (univ.filter fun k : Fin C.K => k.val < t ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)) := by
            ext k; simp only [mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hne, hi⟩
              refine ⟨?_, hne, hi⟩
              by_contra hge
              have : k = k0 := Fin.ext (by dsimp [k0]; omega)
              exact hne (this ▸ hsend)
            · rintro ⟨hlt, hne, hi⟩; exact ⟨Nat.lt_succ_of_lt hlt, hne, hi⟩
          rw [hfilt_eq, hpair]
          have hdet := ent_pair_eq_right_of_det P (fun μ => C.run μ k0)
            (fun μ => (C.srcTuple μ v, prefV v t μ)) (fun μ μ' _ _ hEq => by
              rcases Prod.mk.inj hEq with ⟨hs, hp⟩
              rw [C.run_eq μ k0, C.run_eq μ' k0]
              have hsrc : C.srcTuple μ (C.sender k0) = C.srcTuple μ' (C.sender k0) := by
                rw [hsend]; exact hs
              have hpast : (fun j : {j : Fin C.K // j.val < k0.val ∧ (N.src (C.edge j) = C.sender k0 ∨ N.dst (C.edge j) = C.sender k0)} => C.run μ j.1) =
                  (fun (j : {j : Fin C.K // j.val < k0.val ∧ (N.src (C.edge j) = C.sender k0 ∨ N.dst (C.edge j) = C.sender k0)}) => C.run μ' j.1) := by
                funext ⟨j, hjlt, hjinc⟩
                exact congrFun hp ⟨j, hjlt, hsend ▸ hjinc⟩
              rw [hsrc, hpast])
          linarith
        · -- Recv step: k0 ∈ filter(t+1) \ filter(t)
          let F_t := univ.filter fun k : Fin C.K => k.val < t ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)
          have hfilt_eq : (univ.filter fun k : Fin C.K => k.val < t + 1 ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)) =
              insert k0 F_t := by
            ext k; simp only [F_t, mem_insert, mem_filter, mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hne, hi⟩
              by_cases hkt : k.val = t
              · left; exact Fin.ext hkt
              · right; exact ⟨by omega, hne, hi⟩
            · rintro (rfl | ⟨hlt, hne, hi⟩)
              · exact ⟨Nat.lt_succ_self t, hsend, hinc⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hne, hi⟩
          have hk0_not : k0 ∉ F_t := by simp [F_t, k0]
          rw [hfilt_eq, Finset.sum_insert hk0_not, hpair]
          -- Compare H(X_{k0} | M_v, prefV v t) ≤ H(X_{k0} | prefE (edge k0) t)
          have hcond := condEnt_le_of_det P (fun μ => C.run μ k0)
            (fun μ => (C.srcTuple μ v, prefV v t μ))
            (fun μ => prefE (C.edge k0) t μ)
            (fun μ μ' _ _ hEq => by
              rcases Prod.mk.inj hEq with ⟨_, hp⟩
              funext ⟨j, hjlt, hje⟩
              have hjinc : N.src (C.edge j) = v ∨ N.dst (C.edge j) = v := by rw [hje]; exact hinc
              exact congrFun hp ⟨j, hjlt, hjinc⟩)
          have hpairE : shannonEntropy (P.map fun μ => (C.run μ k0, prefE (C.edge k0) t μ)) =
              shannonEntropy (P.map fun μ => prefE (C.edge k0) (t + 1) μ) := by
            refine ent_eq_of_ker P _ _ fun μ μ' => ?_
            constructor
            · intro h
              rcases Prod.mk.inj h with ⟨hk0, hp⟩
              funext ⟨j, hjlt, hje⟩
              by_cases hjt : j.val = t
              · have : j = k0 := Fin.ext hjt; subst this; exact hk0
              · exact congrFun hp ⟨j, by omega, hje⟩
            · intro h
              refine Prod.ext (congrFun h ⟨k0, Nat.lt_succ_self t, rfl⟩)
                (funext fun ⟨j, hjlt, hje⟩ => congrFun h ⟨j, Nat.lt_succ_of_lt hjlt, hje⟩)
          linarith
      · -- Step k0 is NOT incident to v: nothing changes
        have hfilt_eq : (univ.filter fun k : Fin C.K => k.val < t + 1 ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)) =
            (univ.filter fun k : Fin C.K => k.val < t ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)) := by
          ext k; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hne, hi⟩
            refine ⟨?_, hne, hi⟩
            by_contra hge
            have : k = k0 := Fin.ext (by dsimp [k0]; omega)
            exact hinc (this ▸ hi)
          · rintro ⟨hlt, hne, hi⟩; exact ⟨Nat.lt_succ_of_lt hlt, hne, hi⟩
        have heq : shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v (t + 1) μ)) =
            shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v t μ)) := by
          refine ent_eq_of_ker P _ _ fun μ μ' => ?_
          constructor
          · intro h
            rcases Prod.mk.inj h with ⟨hs, hp⟩
            exact Prod.ext hs (funext fun ⟨j, hjlt, hjinc⟩ => congrFun hp ⟨j, Nat.lt_succ_of_lt hjlt, hjinc⟩)
          · intro h
            rcases Prod.mk.inj h with ⟨hs, hp⟩
            refine Prod.ext hs (funext fun ⟨j, hjlt, hjinc⟩ => ?_)
            have hjne : j.val ≠ t := fun hjt => hinc ((Fin.ext hjt : j = k0) ▸ hjinc)
            exact congrFun hp ⟨j, by omega, hjinc⟩
        rw [hfilt_eq, heq]; exact iht
  -- Step 4: Telescoping edge entropy: ∑_{k : edge k = e} (H(prefE e (k+1)) - H(prefE e k)) = H(edgeView e)
  have hedge_tel : ∀ (e : Fin N.b) (t : ℕ), t ≤ C.K →
      ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < t ∧ C.edge k = e),
        (shannonEntropy (P.map fun μ => prefE e (k.val + 1) μ) -
         shannonEntropy (P.map fun μ => prefE e k.val μ)) =
      shannonEntropy (P.map fun μ => prefE e t μ) := by
    intro e t
    induction t with
    | zero =>
      intro _
      have hfilt : (univ.filter fun k : Fin C.K => k.val < 0 ∧ C.edge k = e) = ∅ := by ext k; simp
      rw [hfilt, Finset.sum_empty]
      have h0 : shannonEntropy (P.map fun μ => prefE e 0 μ) = 0 := by
        have hconst := ent_of_const_on (P.map fun μ => prefE e 0 μ) {fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)} 1
          (fun y hy => by
            rw [mem_singleton.1 hy, map_pmf]
            have : ∀ μ, prefE e 0 μ = fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _) := fun μ =>
              funext fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero _)
            simp [this, P.sum_one])
          (fun y hy => by
            exfalso; apply hy; rw [mem_singleton]
            funext ⟨k, hk, _⟩; exact absurd hk (Nat.not_lt_zero _))
        simpa [log2] using hconst
      exact h0.symm
    | succ t ih =>
      intro ht
      have iht := ih (by omega)
      let k0 : Fin C.K := ⟨t, ht⟩
      by_cases he : C.edge k0 = e
      · let F_t := univ.filter fun k : Fin C.K => k.val < t ∧ C.edge k = e
        have hfilt_eq : (univ.filter fun k : Fin C.K => k.val < t + 1 ∧ C.edge k = e) = insert k0 F_t := by
          ext k; simp only [F_t, mem_insert, mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hke⟩
            by_cases hkt : k.val = t
            · left; exact Fin.ext hkt
            · right; exact ⟨by omega, hke⟩
          · rintro (rfl | ⟨hlt, hke⟩)
            · exact ⟨Nat.lt_succ_self t, he⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hke⟩
        have hk0_not : k0 ∉ F_t := by simp [F_t, k0]
        rw [hfilt_eq, Finset.sum_insert hk0_not, iht]; ring
      · have hfilt_eq : (univ.filter fun k : Fin C.K => k.val < t + 1 ∧ C.edge k = e) =
            (univ.filter fun k : Fin C.K => k.val < t ∧ C.edge k = e) := by
          ext k; simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hke⟩
            refine ⟨?_, hke⟩
            by_contra hge
            have : k = k0 := Fin.ext (by dsimp [k0]; omega)
            exact he (this ▸ hke)
          · rintro ⟨hlt, hke⟩; exact ⟨Nat.lt_succ_of_lt hlt, hke⟩
        have heq : shannonEntropy (P.map fun μ => prefE e (t + 1) μ) =
            shannonEntropy (P.map fun μ => prefE e t μ) := by
          refine ent_eq_of_ker P _ _ fun μ μ' => ?_
          constructor
          · intro h; funext ⟨j, hjlt, hje⟩; exact congrFun h ⟨j, Nat.lt_succ_of_lt hjlt, hje⟩
          · intro h; funext ⟨j, hjlt, hje⟩
            have hjne : j.val ≠ t := fun hjt => he ((Fin.ext hjt : j = k0) ▸ hje)
            exact congrFun h ⟨j, by omega, hje⟩
        rw [hfilt_eq, heq]; exact iht
  -- Step 5: Combine! For each v, H(vertView v) ≤ H(M_v, prefV v K)
  have hV_le : ∀ v : Fin N.nv,
      shannonEntropy (P.map fun μ => C.vertView μ v) ≤
        shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v C.K μ)) := by
    intro v
    -- H(prefV v K) ≤ H(srcTuple v, prefV v K) via 2-variable polymatroid monotonicity
    have hmono : shannonEntropy (P.map fun μ => prefV v C.K μ) ≤
        shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v C.K μ)) := by
      let eA := Fintype.equivFin (∀ i : {i : Fin N.a // C.srcMsg i = v}, Fin (C.msgCard i.1))
      let eB := Fintype.equivFin (∀ k : {k : Fin C.K // k.val < C.K ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)}, Fin (C.stepCard k.1))
      let M := max (Fintype.card (∀ i : {i : Fin N.a // C.srcMsg i = v}, Fin (C.msgCard i.1)))
        (Fintype.card (∀ k : {k : Fin C.K // k.val < C.K ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)}, Fin (C.stepCard k.1))) + 1
      let enc : (∀ i, Fin (C.msgCard i)) → (Fin 2 → Fin M) := fun μ i =>
        match i with
        | ⟨0, _⟩ => ⟨(eA (C.srcTuple μ v)).val, by have := (eA (C.srcTuple μ v)).isLt; omega⟩
        | ⟨1, _⟩ => ⟨(eB (prefV v C.K μ)).val, by have := (eB (prefV v C.K μ)).isLt; omega⟩
      have hpoly := InfoTheory.Known.entropic_isPolymatroid ⟨M, P.map enc, fun _ => rfl⟩
      have hm := hpoly.2.1 ({1} : Finset (Fin 2)) ({0, 1} : Finset (Fin 2)) (by decide)
      unfold subsetEntropyVec at hm
      rw [map_comp_eq, map_comp_eq] at hm
      have hL : shannonEntropy (P.map fun μ => fun (i : ({1} : Finset (Fin 2))) => enc μ i.1) =
          shannonEntropy (P.map fun μ => prefV v C.K μ) := by
        refine ent_eq_of_ker P _ _ fun μ μ' => ?_
        constructor
        · intro h; exact eB.injective (Fin.ext (by simpa [enc] using congrArg (fun u => (u ⟨1, by decide⟩).val) h))
        · intro h; funext ⟨i, hi⟩; rcases mem_singleton.1 hi with rfl; simp [enc, h]
      have hR : shannonEntropy (P.map fun μ => fun (i : ({0, 1} : Finset (Fin 2))) => enc μ i.1) =
          shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v C.K μ)) := by
        refine ent_eq_of_ker P _ _ fun μ μ' => ?_
        constructor
        · intro h
          exact Prod.ext
            (eA.injective (Fin.ext (by simpa [enc] using congrArg (fun u => (u ⟨0, by decide⟩).val) h)))
            (eB.injective (Fin.ext (by simpa [enc] using congrArg (fun u => (u ⟨1, by decide⟩).val) h)))
        · intro h; rcases Prod.mk.inj h with ⟨h1, h2⟩
          funext ⟨i, hi⟩; fin_cases i <;> simp [enc, h1, h2]
      change shannonEntropy (P.map fun μ => fun (i : ({1} : Finset (Fin 2))) => enc μ i.1) ≤
        shannonEntropy (P.map fun μ => fun (i : ({0, 1} : Finset (Fin 2))) => enc μ i.1) at hm
      linarith
    have hV_eq : shannonEntropy (P.map fun μ => C.vertView μ v) =
        shannonEntropy (P.map fun μ => prefV v C.K μ) := by
      refine ent_eq_of_ker P _ _ fun μ μ' => ?_
      constructor
      · intro h; funext ⟨k, _, hk⟩; exact congrFun h ⟨k, hk⟩
      · intro h; funext ⟨k, hk⟩; exact congrFun h ⟨k, k.isLt, hk⟩
    linarith
  -- Sum over all v ∈ V: every step k has a UNIQUE receiver w ≠ sender k incident to edge k!
  have hsum_step : ∑ v : Fin N.nv,
      ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < C.K ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)),
        (shannonEntropy (P.map fun μ => prefE (C.edge k) (k.val + 1) μ) -
         shannonEntropy (P.map fun μ => prefE (C.edge k) k.val μ)) =
      ∑ e : Fin N.b, shannonEntropy (P.map fun μ => C.edgeView μ e) := by
    let term (k : Fin C.K) : ℝ :=
      shannonEntropy (P.map fun μ => prefE (C.edge k) (k.val + 1) μ) -
      shannonEntropy (P.map fun μ => prefE (C.edge k) k.val μ)
    -- Both sides equal ∑ k : Fin C.K, term k!
    have hLHS : ∑ v : Fin N.nv,
        ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < C.K ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)), term k =
        ∑ k : Fin C.K, term k := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext k; simp only [mem_biUnion, mem_univ, true_and, mem_filter, iff_true]
        -- Pick the other endpoint of C.edge k
        rcases C.sender_inc k with hs | hd
        · exact ⟨N.dst (C.edge k), k.isLt, fun h => hloopless (C.edge k) (hs.trans h), Or.inr rfl⟩
        · exact ⟨N.src (C.edge k), k.isLt, fun h => hloopless (C.edge k) (h.symm.trans hd.symm), Or.inl rfl⟩
      · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro k h1 h2
        obtain ⟨_, hs1, hi1⟩ := (mem_filter.1 h1).2
        obtain ⟨_, hs2, hi2⟩ := (mem_filter.1 h2).2
        rcases C.sender_inc k with hs | hd
        · rcases hi1 with h | h
          · exact hs1 (hs.symm.trans h)
          · rcases hi2 with h' | h'
            · exact hs2 (hs.symm.trans h')
            · exact hne (h.symm.trans h')
        · rcases hi1 with h | h
          · rcases hi2 with h' | h'
            · exact hne (h.symm.trans h')
            · exact hs2 (hd.symm.trans h')
          · exact hs1 (hd.symm.trans h)
    have hRHS : ∑ e : Fin N.b, shannonEntropy (P.map fun μ => C.edgeView μ e) = ∑ k : Fin C.K, term k := by
      have hE_eq : ∀ e : Fin N.b, shannonEntropy (P.map fun μ => C.edgeView μ e) =
          shannonEntropy (P.map fun μ => prefE e C.K μ) := fun e =>
        ent_eq_of_ker P _ _ fun μ μ' => ⟨fun h => funext fun ⟨k, _, hke⟩ => congrFun h ⟨k, hke⟩,
          fun h => funext fun ⟨k, hke⟩ => congrFun h ⟨k, k.isLt, hke⟩⟩
      simp_rw [hE_eq, ← hedge_tel _ C.K le_rfl]
      have hcongr : ∀ e : Fin N.b,
          ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < C.K ∧ C.edge k = e),
            (shannonEntropy (P.map fun μ => prefE e (k.val + 1) μ) -
             shannonEntropy (P.map fun μ => prefE e k.val μ)) =
          ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < C.K ∧ C.edge k = e), term k := fun e =>
        Finset.sum_congr rfl fun k hk => by
          have hke : C.edge k = e := (mem_filter.1 hk).2.2
          dsimp only [term]; subst hke; rfl
      simp_rw [hcongr]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext k; simp only [mem_biUnion, mem_univ, true_and, mem_filter, iff_true]
        exact ⟨C.edge k, k.isLt, rfl⟩
      · intro e₁ _ e₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro k h1 h2; exact hne ((mem_filter.1 h1).2.2.symm.trans (mem_filter.1 h2).2.2)
    rw [hLHS, hRHS]
  calc ∑ v : Fin N.nv, shannonEntropy (P.map fun μ => C.vertView μ v)
      ≤ ∑ v : Fin N.nv, shannonEntropy (P.map fun μ => (C.srcTuple μ v, prefV v C.K μ)) :=
        Finset.sum_le_sum fun v _ => hV_le v
    _ ≤ ∑ v : Fin N.nv, (shannonEntropy (P.map fun μ => C.srcTuple μ v) +
        ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < C.K ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)),
          (shannonEntropy (P.map fun μ => prefE (C.edge k) (k.val + 1) μ) -
           shannonEntropy (P.map fun μ => prefE (C.edge k) k.val μ))) :=
        Finset.sum_le_sum fun v _ => hstep_v v C.K le_rfl
    _ = (∑ v : Fin N.nv, shannonEntropy (P.map fun μ => C.srcTuple μ v)) +
        ∑ v : Fin N.nv, ∑ k ∈ univ.filter (fun k : Fin C.K => k.val < C.K ∧ C.sender k ≠ v ∧ (N.src (C.edge k) = v ∨ N.dst (C.edge k) = v)),
          (shannonEntropy (P.map fun μ => prefE (C.edge k) (k.val + 1) μ) -
           shannonEntropy (P.map fun μ => prefE (C.edge k) k.val μ)) := Finset.sum_add_distrib
    _ = shannonEntropy (P.map C.run) +
        ∑ e : Fin N.b, shannonEntropy (P.map fun μ => C.edgeView μ e) := by
        rw [hsum_Mv, hH_msg_eq_T, hsum_step]

end CausalBethe

end InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheCausal
