import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.DifferentialIMMSE

/-!
# Theorem 5, Part 2: Cascade de Bruijn Identity and Integral Representation

Formalizes Part 2 of Theorem 5 (`thm:differential`):
1. Nested-thinning composition `Q_x(p) = Q_x(u) ∘ Q_·(p/u)` and KL-mixture identity.
2. Exact cascade de Bruijn identity for `0 < p < u ≤ 1`:
   `∂/∂u H(Y(p) | Y(u)) = (1/u) 𝔼_{z = Y(u)} [ ∑_{r=1}^{R(z)} ℓ_r(z) D_KL(Q_{z_{-r}}(p/u) ‖ Q_z(p/u)) ]`.
3. Exact nonnegative integral representation for `p₁, p₂ ∈ (0, 1)`:
   `I(Y(p₁); Y(p₁ p₂) | X^n = x) = ∫_{p₁}^1 (∂/∂u H(Y(p₁ p₂) | Y(u))) du`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Output law `Q_z(s)` on `DelOut n` and nested-thinning composition -/

/-- The output law `Q_z(s)` of passing `z : DelOut n` (a binary word of length `z.1.1 ≤ n`)
through `Del(1 - s)`, embedded in `DelOut n`. -/
noncomputable def delOutLawFromDelOut {n : ℕ} (z : DelOut n) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : ProbDist (DelOut n) where
  pmf w := deletionProb (1 - s) (List.ofFn z.2) (List.ofFn w.2)
  nonneg w := by
    unfold deletionProb
    split_ifs
    · have h1 : 0 ≤ 1 - s := by linarith
      have h2 : 0 ≤ 1 - (1 - s) := by linarith
      positivity
    · exact le_rfl
  sum_one := by
    -- Sum over DelOut n splits by fiber k : Fin (n + 1); fibers k > z.1.1 are 0
    rw [Fintype.sum_sigma]
    have hsplit : ∑ k : Fin (n + 1), ∑ f : Fin k.1 → Bool, deletionProb (1 - s) (List.ofFn z.2) (List.ofFn f) =
        ∑ k : Fin (z.1.1 + 1), ∑ f : Fin k.1 → Bool, deletionProb (1 - s) (List.ofFn z.2) (List.ofFn f) := by
      let emb : Fin (z.1.1 + 1) ↪ Fin (n + 1) :=
        ⟨fun k => ⟨k.1, by have := z.1.2; omega⟩, fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
      let g : Fin (n + 1) → ℝ := fun k => ∑ f : Fin k.1 → Bool, deletionProb (1 - s) (List.ofFn z.2) (List.ofFn f)
      change ∑ k : Fin (n + 1), g k = ∑ k : Fin (z.1.1 + 1), g (emb k)
      rw [← Finset.sum_map Finset.univ emb g]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
      have hgt : z.1.1 < k.1 := by
        by_contra hle; push_neg at hle
        exact hk (Finset.mem_map.mpr ⟨⟨k.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      dsimp only [g]
      apply Finset.sum_eq_zero; intro f _
      unfold deletionProb
      simp only [List.length_ofFn, not_le.mpr hgt, ↓reduceIte]
    rw [hsplit]
    have hsig : (∑ k : Fin (z.1.1 + 1), ∑ f : Fin k.1 → Bool,
        deletionProb (1 - s) (List.ofFn z.2) (List.ofFn f)) =
        ∑ y : DelOut z.1.1, deletionProb (1 - s) (List.ofFn z.2) (List.ofFn y.2) :=
      (Fintype.sum_sigma (fun y : DelOut z.1.1 => deletionProb (1 - s) (List.ofFn z.2) (List.ofFn y.2))).symm
    rw [hsig]
    exact sum_deletionProb s z.2

/-- The output law `Q_x(p)` of passing `x : Word n` through `Del(1 - p)`. -/
noncomputable def delOutLaw {n : ℕ} (x : Word n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbDist (DelOut n) :=
  delOutLawFromDelOut ⟨⟨n, Nat.lt_succ_self n⟩, x⟩ hp0 hp1

/-- Nested-thinning composition identity:
`∑ v : DelOut n, Q_z(q₁)(v) * Q_v(q₂)(w) = Q_z(q₁ * q₂)(w)`. -/
theorem nested_thinning_comp {n : ℕ} (z w : DelOut n) {q₁ q₂ : ℝ}
    (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1) (hq₂0 : 0 ≤ q₂) (hq₂1 : q₂ ≤ 1) :
    ∑ v : DelOut n,
      deletionProb (1 - q₁) (List.ofFn z.2) (List.ofFn v.2) *
      deletionProb (1 - q₂) (List.ofFn v.2) (List.ofFn w.2) =
    deletionProb (1 - q₁ * q₂) (List.ofFn z.2) (List.ofFn w.2) := by
  -- Express both factors via masks on Fin z.1.1 and Fin v.1.1
  have h1 : ∀ v : DelOut n,
      deletionProb (1 - q₁) (List.ofFn z.2) (List.ofFn v.2) =
      ∑ D₁ : Fin z.1.1 → Bool, if applyMask z.2 D₁ = List.ofFn v.2 then maskWeight q₁ D₁ else 0 := fun v =>
    deletionProb_eq_sum_maskWeight q₁ z.2 (List.ofFn v.2)
  have h2 : ∀ v : DelOut n,
      deletionProb (1 - q₂) (List.ofFn v.2) (List.ofFn w.2) =
      ∑ D₂ : Fin v.1.1 → Bool, if applyMask v.2 D₂ = List.ofFn w.2 then maskWeight q₂ D₂ else 0 := fun v =>
    deletionProb_eq_sum_maskWeight q₂ v.2 (List.ofFn w.2)
  simp_rw [h1]
  -- Swap sum over v and D₁: for each D₁, the unique v with List.ofFn v.2 = applyMask z.2 D₁ is emb(applyMaskOut z.2 D₁)
  have hswap :
      ∑ v : DelOut n,
        (∑ D₁ : Fin z.1.1 → Bool, if applyMask z.2 D₁ = List.ofFn v.2 then maskWeight q₁ D₁ else 0) *
        deletionProb (1 - q₂) (List.ofFn v.2) (List.ofFn w.2) =
      ∑ D₁ : Fin z.1.1 → Bool, maskWeight q₁ D₁ *
        deletionProb (1 - q₂) (List.ofFn (applyMaskOut z.2 D₁).2) (List.ofFn w.2) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D₁ _ => ?_
    let v₀ : DelOut n := ⟨⟨(applyMaskOut z.2 D₁).1.1, by have := (applyMaskOut z.2 D₁).1.2; omega⟩, (applyMaskOut z.2 D₁).2⟩
    rw [Finset.sum_eq_single v₀]
    · have hv₀ : List.ofFn v₀.2 = applyMask z.2 D₁ := ofFn_applyMaskOut z.2 D₁
      rw [if_pos hv₀.symm]
    · intro v _ hv
      have hne : applyMask z.2 D₁ ≠ List.ofFn v.2 := by
        intro h
        apply hv
        have hof : List.ofFn v₀.2 = List.ofFn v.2 := (ofFn_applyMaskOut z.2 D₁).trans h
        cases v with
        | mk kv fv =>
          have hk : v₀.1 = kv := Fin.ext (by have := congr_arg List.length hof; simpa [v₀] using this)
          cases hv₀' : v₀ with
          | mk k0 f0 =>
            rw [hv₀'] at hk hof
            dsimp only at hk hof
            subst hk; congr 1
            exact List.ofFn_injective (by simpa using hof.symm)
      rw [if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  rw [hswap]
  -- For each D₁, express deletionProb (1 - q₂) (List.ofFn (applyMaskOut z.2 D₁).2) (List.ofFn w.2)
  -- as ∑ D₂ : Fin z.1.1 → Bool, maskWeight q₂ D₂ * (if applyMask z.2 (fun i => D₁ i && D₂ i) = List.ofFn w.2 then 1 else 0)
  have hinner : ∀ D₁ : Fin z.1.1 → Bool,
      deletionProb (1 - q₂) (List.ofFn (applyMaskOut z.2 D₁).2) (List.ofFn w.2) =
      ∑ D₂ : Fin z.1.1 → Bool,
        if applyMask z.2 (fun i => D₁ i && D₂ i) = List.ofFn w.2 then maskWeight q₂ D₂ else 0 := fun D₁ => by
    rw [deletionProb_eq_sum_maskWeight q₂]
    -- Split D₂ : Fin z.1.1 → Bool into surviving coordinates (of length m₁) and non-surviving coordinates
    set filt := (List.finRange z.1.1).filter (fun i => D₁ i)
    set nfilt := (List.finRange z.1.1).filter (fun i => !D₁ i)
    have hfilt_len : filt.length = (applyMaskOut z.2 D₁).1.1 := by
      simp [filt, applyMaskOut, applyMask]
    have hnd_f : filt.Nodup := (List.nodup_finRange _).filter _
    have hnd_nf : nfilt.Nodup := (List.nodup_finRange _).filter _
    let eD₂ : (Fin z.1.1 → Bool) ≃ ((Fin (applyMaskOut z.2 D₁).1.1 → Bool) × (Fin nfilt.length → Bool)) :=
      { toFun := fun D₂ =>
          (fun j => D₂ (filt[j.1]'(by omega)), fun j => D₂ (nfilt[j.1]'j.2))
        invFun := fun ⟨Da, Db⟩ i =>
          if hi : D₁ i = true then
            let hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hi])
            Da ⟨Classical.choose hm, by have := (Classical.choose_spec hm).1; omega⟩
          else
            let hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hi])
            Db ⟨Classical.choose hm, (Classical.choose_spec hm).1⟩
        left_inv := fun D₂ => by
          funext i
          by_cases hi : D₁ i = true
          · simp only [hi, ↓reduceDIte]
            set hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hi])
            exact congr_arg D₂ (Classical.choose_spec hm).2
          · simp only [hi, ↓reduceDIte]
            set hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hi])
            exact congr_arg D₂ (Classical.choose_spec hm).2
        right_inv := fun ⟨Da, Db⟩ => by
          ext j
          · set i := filt[j.1]'(by omega)
            have hi : D₁ i = true := (List.mem_filter.mp (List.getElem_mem _)).2
            simp only [hi, ↓reduceDIte]
            set hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hi])
            have hidx : Classical.choose hm = j.1 :=
              (List.Nodup.getElem_inj_iff hnd_f).mp (Classical.choose_spec hm).2
            rw [dif_pos hi]
            congr 1; exact Fin.ext hidx
          · set i := nfilt[j.1]'j.2
            have hi : D₁ i ≠ true := by
              have hmem : i ∈ nfilt := List.getElem_mem j.2
              have := (List.mem_filter.mp hmem).2
              cases h : D₁ i <;> simp [h] at this ⊢
            simp only [hi, ↓reduceDIte]
            set hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hi])
            have hidx : Classical.choose hm = j.1 :=
              (List.Nodup.getElem_inj_iff hnd_nf).mp (Classical.choose_spec hm).2
            rw [dif_neg hi]
            congr 1; exact Fin.ext hidx }
    rw [← Equiv.sum_comp eD₂.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun Da _ => ?_
    have hmask_eq : ∀ Db : Fin nfilt.length → Bool,
        applyMask z.2 (fun i => D₁ i && eD₂.symm (Da, Db) i) =
        applyMask (applyMaskOut z.2 D₁).2 Da := fun Db => by
      have he := eD₂.apply_symm_apply (Da, Db)
      unfold applyMask
      have h1' : (List.finRange z.1.1).filter (fun i => D₁ i && eD₂.symm (Da, Db) i) =
          filt.filter (fun i => eD₂.symm (Da, Db) i) := by
        dsimp only [filt]; rw [List.filter_filter]
        refine List.filter_congr fun i _ => by simp [Bool.and_comm]
      rw [h1']
      have h2' : filt = (List.finRange (applyMaskOut z.2 D₁).1.1).map (fun j => filt[j.1]'(by omega)) := by
        apply List.ext_getElem
        · simp [hfilt_len]
        · intro k hk1 hk2; simp
      conv_lhs => rw [h2', List.filter_map, List.map_map]
      have hfilt_eq : (List.finRange (applyMaskOut z.2 D₁).1.1).filter
          ((fun i => eD₂.symm (Da, Db) i) ∘ fun j => filt[j.1]'(by omega)) =
          (List.finRange (applyMaskOut z.2 D₁).1.1).filter Da := by
        refine List.filter_congr fun j _ => ?_
        have := congr_fun (congr_arg Prod.fst he) j
        simpa [eD₂] using this
      rw [hfilt_eq]
      refine List.map_congr_left fun j _ => ?_
      simp [Function.comp, applyMaskOut, applyMask, filt]
    have hweight_eq : ∀ Db : Fin nfilt.length → Bool,
        maskWeight q₂ (eD₂.symm (Da, Db)) = maskWeight q₂ Da * maskWeight q₂ Db := fun Db => by
      have he := eD₂.apply_symm_apply (Da, Db)
      unfold maskWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin z.1.1 => D₁ i = true)]
      congr 1
      · refine Finset.prod_bij (fun (i : Fin z.1.1) hi =>
          let hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, (Finset.mem_filter.mp hi).2])
          ⟨Classical.choose hm, by have := (Classical.choose_spec hm).1; omega⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb h
          have h1' := (Classical.choose_spec (List.mem_iff_getElem.mp (show a ∈ filt by simp [filt, (Finset.mem_filter.mp ha).2]))).2
          have h2' := (Classical.choose_spec (List.mem_iff_getElem.mp (show b ∈ filt by simp [filt, (Finset.mem_filter.mp hb).2]))).2
          rw [← h1', ← h2']; congr 1; exact congr_arg Fin.val h
        · intro j _
          set i := filt[j.1]'(by omega)
          have hi : D₁ i = true := (List.mem_filter.mp (List.getElem_mem _)).2
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, Fin.ext ?_⟩
          exact (List.Nodup.getElem_inj_iff hnd_f).mp (Classical.choose_spec (List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, hi]))).2
        · intro i hi
          set hm := List.mem_iff_getElem.mp (show i ∈ filt by simp [filt, (Finset.mem_filter.mp hi).2])
          have hj := congr_fun (congr_arg Prod.fst he) ⟨Classical.choose hm, by have := (Classical.choose_spec hm).1; omega⟩
          have hval : eD₂.symm (Da, Db) i = Da ⟨Classical.choose hm, by have := (Classical.choose_spec hm).1; omega⟩ := by
            simpa [eD₂, (Classical.choose_spec hm).2] using hj
          rw [hval]
      · refine Finset.prod_bij (fun (i : Fin z.1.1) hi =>
          let hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, (Finset.mem_filter.mp hi).2])
          ⟨Classical.choose hm, (Classical.choose_spec hm).1⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro a ha b hb h
          have h1' := (Classical.choose_spec (List.mem_iff_getElem.mp (show a ∈ nfilt by simp [nfilt, (Finset.mem_filter.mp ha).2]))).2
          have h2' := (Classical.choose_spec (List.mem_iff_getElem.mp (show b ∈ nfilt by simp [nfilt, (Finset.mem_filter.mp hb).2]))).2
          rw [← h1', ← h2']; congr 1; exact congr_arg Fin.val h
        · intro j _
          set i := nfilt[j.1]'j.2
          have hi : ¬D₁ i = true := by
            have hmem : i ∈ nfilt := List.getElem_mem j.2
            have := (List.mem_filter.mp hmem).2
            cases h : D₁ i <;> simp [h] at this ⊢
          refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, Fin.ext ?_⟩
          exact (List.Nodup.getElem_inj_iff hnd_nf).mp (Classical.choose_spec (List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, hi]))).2
        · intro i hi
          set hm := List.mem_iff_getElem.mp (show i ∈ nfilt by simp [nfilt, (Finset.mem_filter.mp hi).2])
          have hj := congr_fun (congr_arg Prod.snd he) ⟨Classical.choose hm, (Classical.choose_spec hm).1⟩
          have hval : eD₂.symm (Da, Db) i = Db ⟨Classical.choose hm, (Classical.choose_spec hm).1⟩ := by
            simpa [eD₂, (Classical.choose_spec hm).2] using hj
          rw [hval]
    simp_rw [hmask_eq, hweight_eq]
    by_cases hcond : applyMask (applyMaskOut z.2 D₁).2 Da = List.ofFn w.2
    · simp only [hcond, ↓reduceIte, ← Finset.mul_sum, sum_maskWeight, mul_one]
    · simp [hcond]
  simp_rw [hinner, Finset.mul_sum]
  rw [deletionProb_eq_sum_maskWeight (q₁ * q₂)]
  -- Group (D₁, D₂) by D = D₁ && D₂
  have hgroup : ∀ D : Fin z.1.1 → Bool,
      ∑ D₁ : Fin z.1.1 → Bool, ∑ D₂ : Fin z.1.1 → Bool,
        (if (fun i => D₁ i && D₂ i) = D then maskWeight q₁ D₁ * maskWeight q₂ D₂ else 0) =
      maskWeight (q₁ * q₂) D := fun D => by
    have hprod : ∀ D₁ D₂ : Fin z.1.1 → Bool,
        (if (fun i => D₁ i && D₂ i) = D then maskWeight q₁ D₁ * maskWeight q₂ D₂ else 0) =
        ∏ i : Fin z.1.1,
          if (D₁ i && D₂ i) = D i then (if D₁ i then q₁ else 1 - q₁) * (if D₂ i then q₂ else 1 - q₂) else 0 := fun D₁ D₂ => by
      by_cases h : (fun i => D₁ i && D₂ i) = D
      · rw [if_pos h]
        unfold maskWeight; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [if_pos (congr_fun h i)]
      · rw [if_neg h]
        have hex : ∃ i, (D₁ i && D₂ i) ≠ D i := by
          by_contra hall; push_neg at hall; exact h (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
    simp_rw [hprod]
    rw [← Fintype.sum_prod_type']
    let ePair : ((Fin z.1.1 → Bool) × (Fin z.1.1 → Bool)) ≃ (Fin z.1.1 → Bool × Bool) :=
      { toFun := fun ⟨D₁, D₂⟩ i => (D₁ i, D₂ i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Equiv.sum_comp ePair.symm]
    have hpf : ∑ f : Fin z.1.1 → Bool × Bool,
        ∏ i : Fin z.1.1, (if ((f i).1 && (f i).2) = D i then
          (if (f i).1 then q₁ else 1 - q₁) * (if (f i).2 then q₂ else 1 - q₂) else 0) =
        ∏ i : Fin z.1.1, ∑ p : Bool × Bool,
          (if (p.1 && p.2) = D i then
            (if p.1 then q₁ else 1 - q₁) * (if p.2 then q₂ else 1 - q₂) else 0) :=
      (Fintype.prod_sum (fun i (p : Bool × Bool) =>
        if (p.1 && p.2) = D i then
          (if p.1 then q₁ else 1 - q₁) * (if p.2 then q₂ else 1 - q₂) else 0)).symm
    change ∑ f : Fin z.1.1 → Bool × Bool,
        ∏ i : Fin z.1.1, (if ((f i).1 && (f i).2) = D i then
          (if (f i).1 then q₁ else 1 - q₁) * (if (f i).2 then q₂ else 1 - q₂) else 0) = _
    rw [hpf]
    unfold maskWeight
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type]
    cases D i <;> simp <;> ring
  calc ∑ D₁, ∑ D₂, maskWeight q₁ D₁ * (if applyMask z.2 (fun i => D₁ i && D₂ i) = List.ofFn w.2 then maskWeight q₂ D₂ else 0)
      = ∑ D₁, ∑ D₂, ∑ D : Fin z.1.1 → Bool,
          if (fun i => D₁ i && D₂ i) = D ∧ applyMask z.2 D = List.ofFn w.2 then
            maskWeight q₁ D₁ * maskWeight q₂ D₂ else 0 := by
        refine Finset.sum_congr rfl fun D₁ _ => Finset.sum_congr rfl fun D₂ _ => ?_
        rw [Finset.sum_eq_single (fun i => D₁ i && D₂ i)]
        · by_cases h1 : applyMask z.2 (fun i => D₁ i && D₂ i) = List.ofFn w.2 <;> simp [h1]
        · intro D _ hD; simp [Ne.symm hD]
        · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ D : Fin z.1.1 → Bool, ∑ D₁, ∑ D₂,
          if (fun i => D₁ i && D₂ i) = D ∧ applyMask z.2 D = List.ofFn w.2 then
            maskWeight q₁ D₁ * maskWeight q₂ D₂ else 0 := by
        calc _ = ∑ D₁, ∑ D : Fin z.1.1 → Bool, ∑ D₂,
              if (fun i => D₁ i && D₂ i) = D ∧ applyMask z.2 D = List.ofFn w.2 then
                maskWeight q₁ D₁ * maskWeight q₂ D₂ else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
    _ = ∑ D : Fin z.1.1 → Bool,
          if applyMask z.2 D = List.ofFn w.2 then maskWeight (q₁ * q₂) D else 0 := by
        refine Finset.sum_congr rfl fun D _ => ?_
        by_cases hD : applyMask z.2 D = List.ofFn w.2
        · simp only [hD, and_true, ↓reduceIte]; exact hgroup D
        · simp [hD]

/-- Mixture KL-entropy identity: if `M(b) = ∑ a, μ(a) Q_a(b)`, then
`H(M) - ∑ a, μ(a) H(Q_a) = ∑ a, μ(a) D_KL(Q_a ‖ M)`. -/
theorem entropy_mixture_sub_eq_kl {α β : Type*} [Fintype α] [Fintype β]
    (μ : ProbDist α) (Q : α → ProbDist β) (M : ProbDist β)
    (hM : ∀ b, M.pmf b = ∑ a, μ.pmf a * (Q a).pmf b) :
    shannonEntropy M - ∑ a, μ.pmf a * shannonEntropy (Q a) =
      ∑ a, μ.pmf a * klDivergence (Q a) M := by
  unfold shannonEntropy klDivergence
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  symm; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  -- For each b: ∑ a, μ(a) * (if Q_a(b) ≤ 0 then 0 else Q_a(b) log₂(Q_a(b)/M(b)))
  -- = negPLogP (M(b)) - ∑ a, μ(a) * negPLogP (Q_a(b))
  by_cases hMb : M.pmf b = 0
  · have hzero : ∀ a, μ.pmf a * (Q a).pmf b = 0 := fun a => by
      have hle := Finset.single_le_sum (fun a' _ => mul_nonneg (μ.nonneg a') ((Q a').nonneg b)) (Finset.mem_univ a)
      have hge := mul_nonneg (μ.nonneg a) ((Q a).nonneg b)
      linarith [hM b]
    rw [hMb, show negPLogP 0 = 0 by simp [negPLogP], zero_sub]
    have hL : ∑ a, μ.pmf a * (if (Q a).pmf b ≤ 0 then 0 else (Q a).pmf b * log2 ((Q a).pmf b / 0)) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      rcases mul_eq_zero.mp (hzero a) with hμ | hQ
      · simp [hμ]
      · simp [hQ]
    have hR : ∑ a, μ.pmf a * negPLogP ((Q a).pmf b) = 0 := by
      apply Finset.sum_eq_zero; intro a _
      rcases mul_eq_zero.mp (hzero a) with hμ | hQ
      · simp [hμ]
      · simp [hQ, negPLogP]
    rw [hL, hR, neg_zero]
  · have hMp : 0 < M.pmf b := lt_of_le_of_ne (M.nonneg b) (Ne.symm hMb)
    have hnegM : negPLogP (M.pmf b) = -((∑ a, μ.pmf a * (Q a).pmf b) * log2 (M.pmf b)) := by
      unfold negPLogP; rw [if_neg (not_le.mpr hMp), hM b]; ring
    rw [hnegM, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hQa : (Q a).pmf b ≤ 0
    · have hQ0 : (Q a).pmf b = 0 := le_antisymm hQa ((Q a).nonneg b)
      simp [hQ0, negPLogP]
    · have hQp : 0 < (Q a).pmf b := not_le.mp hQa
      simp only [hQa, ↓reduceIte, negPLogP, log2, Real.log_div hQp.ne' hMp.ne']
      ring

/-! ### Cascade conditional entropy and de Bruijn identity -/

lemma continuousAt_sum_finset {α β : Type*} [TopologicalSpace α] {a : α} (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, ContinuousAt (f b) a) :
    ContinuousAt (fun x => ∑ b ∈ s, f b x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert b s hb ih =>
    have h1 : (fun x => ∑ y ∈ insert b s, f y x) = fun x => f b x + ∑ y ∈ s, f y x := by
      funext x; exact Finset.sum_insert hb
    rw [h1]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

lemma tendsto_sum_finset {α β : Type*} {l : Filter α} (s : Finset β)
    (f : β → α → ℝ) (c : β → ℝ) (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (c b))) :
    Tendsto (fun x => ∑ b ∈ s, f b x) l (𝓝 (∑ b ∈ s, c b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    have h1 : (fun x => ∑ y ∈ insert b s, f y x) = fun x => f b x + ∑ y ∈ s, f y x := by
      funext x; exact Finset.sum_insert hb
    rw [h1, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

lemma finRange_filter_ne (m : ℕ) (idx : Fin m) :
    (List.finRange m).filter (fun i : Fin m => decide (i ≠ idx)) =
    (List.finRange m).eraseIdx idx.1 := by
  induction m with
  | zero => exact idx.elim0
  | succ m ih =>
    rw [List.finRange_succ_last, List.filter_append, List.filter_singleton]
    refine Fin.lastCases ?_ ?_ idx
    · simp only [Fin.val_last, ne_eq, not_true_eq_false, decide_false, cond_false, List.append_nil,
        List.filter_map]
      have h1 : (List.finRange m).filter ((fun i : Fin (m + 1) => decide (i ≠ Fin.last m)) ∘ Fin.castSucc) =
          List.finRange m := by
        rw [List.filter_eq_self]; intro i _; simp [Fin.castSucc_ne_last]
      rw [h1]
      have hlen : ((List.finRange m).map Fin.castSucc).length = m := by simp
      rw [List.eraseIdx_append_of_length_le (by omega), hlen, Nat.sub_self]
      simp
    · intro j
      have hne : Fin.last m ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
      simp only [Fin.val_castSucc, ne_eq, hne, not_false_eq_true, decide_true, cond_true,
        List.filter_map]
      have hcomp : ((fun i : Fin (m + 1) => decide (i ≠ j.castSucc)) ∘ Fin.castSucc) =
          fun i : Fin m => decide (i ≠ j) := funext fun i => by simp
      rw [hcomp, ih j, List.eraseIdx_append_of_lt_length (by simp [j.2]), List.eraseIdx_map]

/-- Conditional entropy `H(Y(p) | Y(u))` under nested thinning from deterministic input `x : Word n`. -/
noncomputable def cascadeCondEntropy {n : ℕ} (x : Word n) (p u : ℝ) : ℝ :=
  ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
    ∑ w : DelOut n, negPLogP (deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2))

/-- For `0 < p < u ≤ 1`, `u' ↦ cascadeCondEntropy x p u'` is differentiable at `u`. -/
lemma differentiableAt_cascadeCondEntropy {n : ℕ} (x : Word n) {p u : ℝ}
    (hp0 : 0 < p) (hpu : p < u) :
    DifferentiableAt ℝ (cascadeCondEntropy x p) u := by
  have hu0 : 0 < u := lt_trans hp0 hpu
  have hpu1 : p / u < 1 := (div_lt_one hu0).mpr hpu
  have hpu0 : 0 < p / u := div_pos hp0 hu0
  have hdel_diff : ∀ (m : ℕ) (v : Word m) (l : List Bool),
      DifferentiableAt ℝ (fun t : ℝ => deletionProb (1 - t) (List.ofFn v) l) u := fun m v l => by
    unfold deletionProb
    simp only [List.length_ofFn]
    by_cases h : l.length ≤ m
    · simp only [h, ↓reduceIte, sub_sub_cancel]; fun_prop
    · simp only [h, ↓reduceIte]; exact differentiableAt_const 0
  have hneg_del_diff : ∀ (z w : DelOut n),
      DifferentiableAt ℝ (fun t : ℝ => negPLogP (deletionProb (1 - p / t) (List.ofFn z.2) (List.ofFn w.2))) u := fun z w => by
    unfold deletionProb
    simp only [List.length_ofFn]
    by_cases h : w.1.1 ≤ z.1.1
    · by_cases hc : subseqCount (List.ofFn z.2) (List.ofFn w.2) = 0
      · simp only [h, hc, Nat.cast_zero, zero_mul, ↓reduceIte]; exact differentiableAt_const _
      · have hc_pos : (0 : ℝ) < subseqCount (List.ofFn z.2) (List.ofFn w.2) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
        have hval_pos : 0 < (subseqCount (List.ofFn z.2) (List.ofFn w.2) : ℝ) *
            (1 - p / u) ^ (z.1.1 - w.1.1) * (p / u) ^ w.1.1 := by
          have : 0 < 1 - p / u := by linarith
          positivity
        let g : ℝ → ℝ := fun t => (subseqCount (List.ofFn z.2) (List.ofFn w.2) : ℝ) *
          (1 - p / t) ^ (z.1.1 - w.1.1) * (p / t) ^ w.1.1
        have hg_diff : DifferentiableAt ℝ g u := by
          dsimp [g]; fun_prop (disch := exact hu0.ne')
        have hneg_diff : DifferentiableAt ℝ negPLogP (g u) := by
          have heq : negPLogP =ᶠ[𝓝 (g u)] (fun r => -(r * Real.log r / Real.log 2)) := by
            filter_upwards [Ioi_mem_nhds hval_pos] with r hr
            unfold negPLogP log2; rw [if_neg (not_le.mpr hr)]; ring
          exact ((DifferentiableAt.mul differentiableAt_id (Real.differentiableAt_log hval_pos.ne')).div_const _).neg.congr_of_eventuallyEq heq
        have hcomp := hneg_diff.comp u hg_diff
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
        simp only [Function.comp_apply, g, h, ↓reduceIte, sub_sub_cancel]
        ring_nf
    · simp only [h, ↓reduceIte]; exact differentiableAt_const _
  unfold cascadeCondEntropy
  exact DifferentiableAt.fun_sum fun z _ =>
    (hdel_diff n x (List.ofFn z.2)).mul (DifferentiableAt.fun_sum fun w _ => hneg_del_diff z w)

set_option maxHeartbeats 600000 in
/-- **Theorem 5, Part 2a (`thm:differential`, Cascade de Bruijn Identity):**
For any deterministic word `x ∈ {0, 1}^n` and `0 < p < u ≤ 1`,
`∂/∂u H(Y(p) | Y(u)) = (1/u) 𝔼_{z = Y(u)} [ ∑_{r=1}^{R(z)} ℓ_r(z) D_KL(Q_{z_{-r}}(p/u) ‖ Q_z(p/u)) ]`. -/
theorem thm_differential_cascade_debruijn {n : ℕ} (x : Word n) {p u : ℝ}
    (hp0 : 0 < p) (hpu : p < u) (hu1 : u ≤ 1) :
    let hpu0 : 0 ≤ p / u := div_nonneg hp0.le (lt_trans hp0 hpu).le
    let hpu1 : p / u ≤ 1 := (div_le_one (lt_trans hp0 hpu)).mpr hpu.le
    HasDerivAt (cascadeCondEntropy x p)
      ((1 / u) * ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
        ((runs (List.ofFn z.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
          (ℓ : ℝ) * klDivergence
            (delOutLawFromDelOut (deleteRun z rIdx) hpu0 hpu1)
            (delOutLawFromDelOut z hpu0 hpu1))).sum) u := by
  have hu0 : 0 < u := lt_trans hp0 hpu
  have hpu0 : 0 ≤ p / u := div_nonneg hp0.le hu0.le
  have hpu1 : p / u ≤ 1 := (div_le_one hu0).mpr hpu.le
  have hdiff := differentiableAt_cascadeCondEntropy x hp0 hpu
  set L' : ℝ := deriv (cascadeCondEntropy x p) u
  have hL' : HasDerivAt (cascadeCondEntropy x p) L' u := hdiff.hasDerivAt
  -- Show left difference quotient (f u - f (u - ε)) / ε → L as ε ↓ 0, hence L' = L!
  have hleft_L' : Tendsto (fun ε : ℝ => (cascadeCondEntropy x p u - cascadeCondEntropy x p (u - ε)) / ε)
      (𝓝[>] 0) (𝓝 L') := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hL'
    have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact neg_ne_zero.mpr hε.ne')
    have h1 := hslope.comp hneg
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp only [Function.comp_apply, smul_eq_mul]
    have hne : ε ≠ 0 := hε.ne'
    have hsub : u + -ε = u - ε := by ring
    rw [hsub]; field_simp [hne]; ring
  set L : ℝ := (1 / u) * ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
    ((runs (List.ofFn z.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
      (ℓ : ℝ) * klDivergence
        (delOutLawFromDelOut (deleteRun z rIdx) hpu0 hpu1)
        (delOutLawFromDelOut z hpu0 hpu1))).sum
  -- Compute the limit of (f u - f (u - ε)) / ε as ε ↓ 0
  have hleft_L : Tendsto (fun ε : ℝ => (cascadeCondEntropy x p u - cascadeCondEntropy x p (u - ε)) / ε)
      (𝓝[>] 0) (𝓝 L) := by
    -- Express f u - f (u - ε) for 0 < ε < u - p using nested_thinning_comp + entropy_mixture_sub_eq_kl
    have hdiff_eq : ∀ (ε : ℝ) (hε0 : 0 < ε) (hεu : ε < u - p),
        (cascadeCondEntropy x p u - cascadeCondEntropy x p (u - ε)) / ε =
        ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
          ∑ v : DelOut n, (deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) / ε) *
            klDivergence
              (delOutLawFromDelOut (s := p / (u - ε)) v
                (div_nonneg hp0.le (show 0 ≤ u - ε by linarith))
                ((div_le_one (show 0 < u - ε by linarith)).mpr (show p ≤ u - ε by linarith)))
              (delOutLawFromDelOut z hpu0 hpu1) := by
      intro ε hε0 hεu
      have hq1_0 : 0 ≤ 1 - ε / u := by rw [sub_nonneg, div_le_one hu0]; linarith
      have hq1_1 : 1 - ε / u ≤ 1 := by linarith [div_pos hε0 hu0]
      have hq2_0 : 0 ≤ p / (u - ε) := div_nonneg hp0.le (by linarith)
      have hq2_1 : p / (u - ε) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hprod_u : u * (1 - ε / u) = u - ε := by field_simp [hu0.ne']
      have hprod_p : (1 - ε / u) * (p / (u - ε)) = p / u := by
        have hne : u - ε ≠ 0 := by linarith
        field_simp [hu0.ne', hne]
      -- Rewrite cascadeCondEntropy x p (u - ε) using nested_thinning_comp on x → z → v
      have hsub_u : cascadeCondEntropy x p (u - ε) =
          ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
            ∑ v : DelOut n, deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) *
              shannonEntropy (delOutLawFromDelOut v hq2_0 hq2_1) := by
        unfold cascadeCondEntropy
        have hcomp_x : ∀ v : DelOut n,
            deletionProb (1 - (u - ε)) (List.ofFn x) (List.ofFn v.2) =
            ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) * deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) := fun v => by
          have h := nested_thinning_comp ⟨⟨n, Nat.lt_succ_self n⟩, x⟩ v hu0.le hu1 hq1_0 hq1_1
          rw [hprod_u] at h
          have h1 : 1 - (1 - ε / u) = ε / u := by ring
          rw [h1] at h; exact h.symm
        simp_rw [hcomp_x, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold shannonEntropy delOutLawFromDelOut; ring
      -- Now for each z, H(Q_z(p/u)) - ∑ v Q_z(1-ε/u)(v) H(Q_v(p/(u-ε))) = ∑ v Q_z(1-ε/u)(v) D_KL(Q_v(p/(u-ε)) ‖ Q_z(p/u))
      have hper_z : ∀ z : DelOut n,
          shannonEntropy (delOutLawFromDelOut z hpu0 hpu1) -
          ∑ v : DelOut n, deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) *
            shannonEntropy (delOutLawFromDelOut v hq2_0 hq2_1) =
          ∑ v : DelOut n, deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) *
            klDivergence (delOutLawFromDelOut v hq2_0 hq2_1) (delOutLawFromDelOut z hpu0 hpu1) := fun z => by
        have hmix := entropy_mixture_sub_eq_kl
          (delOutLawFromDelOut z hq1_0 hq1_1)
          (fun v => delOutLawFromDelOut v hq2_0 hq2_1)
          (delOutLawFromDelOut z hpu0 hpu1)
          (fun w => by
            have h := nested_thinning_comp z w hq1_0 hq1_1 hq2_0 hq2_1
            rw [hprod_p] at h; exact h.symm)
        have h1 : 1 - (1 - ε / u) = ε / u := by ring
        simpa [delOutLawFromDelOut, h1] using hmix
      have hdiff_num : cascadeCondEntropy x p u - cascadeCondEntropy x p (u - ε) =
          ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
            ∑ v : DelOut n, deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) *
              klDivergence (delOutLawFromDelOut v hq2_0 hq2_1) (delOutLawFromDelOut z hpu0 hpu1) := by
        rw [hsub_u]
        unfold cascadeCondEntropy
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_sub, ← hper_z z]
        rfl
      rw [hdiff_num, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_div_assoc, Finset.sum_div]
      congr 1; refine Finset.sum_congr rfl fun v _ => ?_
      rw [mul_div_right_comm]
    -- Limit of each (z, v) summand as ε ↓ 0
    -- Write klFn z v s := ∑ w, if Q_v(s)(w) ≤ 0 then 0 else Q_v(s)(w) * log2(Q_v(s)(w) / Q_z(p/u)(w))
    let klFn (z v : DelOut n) (s : ℝ) : ℝ :=
      ∑ w : DelOut n,
        if deletionProb (1 - s) (List.ofFn v.2) (List.ofFn w.2) ≤ 0 then 0
        else deletionProb (1 - s) (List.ofFn v.2) (List.ofFn w.2) *
          log2 (deletionProb (1 - s) (List.ofFn v.2) (List.ofFn w.2) / deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2))
    have hkl_cont : ∀ (z v : DelOut n), v.1.1 ≤ z.1.1 →
        subseqCount (List.ofFn z.2) (List.ofFn v.2) ≠ 0 →
        ContinuousAt (klFn z v) (p / u) := by
      intro z v hvz hcnt_ne
      -- Every w with subseqCount v w > 0 also has subseqCount z w > 0!
      have hsub_pos : ∀ w : DelOut n, 0 < subseqCount (List.ofFn v.2) (List.ofFn w.2) →
          0 < subseqCount (List.ofFn z.2) (List.ofFn w.2) := by
        intro w hw
        have hcomp := nested_thinning_comp z w (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        have hterm : 0 < deletionProb (1 - 1 / 2) (List.ofFn z.2) (List.ofFn v.2) *
            deletionProb (1 - 1 / 2) (List.ofFn v.2) (List.ofFn w.2) := by
          unfold deletionProb
          simp only [List.length_ofFn]
          have hw_len : w.1.1 ≤ v.1.1 := by
            by_contra hgt; push_neg at hgt
            rw [subseqCount_eq_card_masks, Finset.card_pos] at hw
            obtain ⟨D, hD⟩ := hw
            have hlen_eq := length_applyMask v.2 D
            rw [(Finset.mem_filter.mp hD).2, List.length_ofFn] at hlen_eq
            have hcard_le := Finset.card_le_univ (Finset.univ.filter (fun i : Fin v.1.1 => D i = true))
            simp only [Finset.card_univ, Fintype.card_fin] at hcard_le; omega
          rw [if_pos hvz, if_pos hw_len]
          have h1 : (0 : ℝ) < subseqCount (List.ofFn z.2) (List.ofFn v.2) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcnt_ne)
          have h2 : (0 : ℝ) < subseqCount (List.ofFn v.2) (List.ofFn w.2) := Nat.cast_pos.mpr hw
          positivity
        have hle := Finset.single_le_sum (f := fun v' : DelOut n =>
          deletionProb (1 - 1 / 2) (List.ofFn z.2) (List.ofFn v'.2) * deletionProb (1 - 1 / 2) (List.ofFn v'.2) (List.ofFn w.2))
          (fun v' _ => mul_nonneg (by unfold deletionProb; split_ifs <;> positivity)
            (by unfold deletionProb; split_ifs <;> positivity)) (Finset.mem_univ v)
        have hpos : 0 < deletionProb (1 - 1 / 2 * (1 / 2)) (List.ofFn z.2) (List.ofFn w.2) := by linarith
        unfold deletionProb at hpos
        split_ifs at hpos with hlen
        · by_contra h0; push_neg at h0
          have hc0 : subseqCount (List.ofFn z.2) (List.ofFn w.2) = 0 := Nat.eq_zero_of_le_zero h0
          simp [hc0] at hpos
        · linarith
      unfold klFn
      refine continuousAt_sum_finset _ _ fun w _ => ?_
      by_cases hlen : (List.ofFn w.2).length ≤ v.1.1
      · by_cases hcw : subseqCount (List.ofFn v.2) (List.ofFn w.2) = 0
        · have h0 : ∀ s, deletionProb (1 - s) (List.ofFn v.2) (List.ofFn w.2) = 0 := fun s => by
            unfold deletionProb; simp [hlen, hcw]
          simp_rw [h0]; exact continuousAt_const
        · have hcw_pos : 0 < subseqCount (List.ofFn v.2) (List.ofFn w.2) := Nat.pos_of_ne_zero hcw
          have hcz_pos : 0 < subseqCount (List.ofFn z.2) (List.ofFn w.2) := hsub_pos w hcw_pos
          have hlen_z : w.1.1 ≤ z.1.1 := (by simpa using hlen : w.1.1 ≤ v.1.1).trans hvz
          have hQz_pos : 0 < deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2) := by
            unfold deletionProb; simp only [List.length_ofFn, hlen_z, ↓reduceIte, sub_sub_cancel]
            have : 0 < 1 - p / u := by rw [sub_pos, div_lt_one hu0]; exact hpu
            have : 0 < p / u := div_pos hp0 hu0
            have : (0 : ℝ) < subseqCount (List.ofFn z.2) (List.ofFn w.2) := Nat.cast_pos.mpr hcz_pos
            positivity
          have hQv_pos : 0 < deletionProb (1 - p / u) (List.ofFn v.2) (List.ofFn w.2) := by
            unfold deletionProb; simp only [List.length_ofFn, show w.1.1 ≤ v.1.1 by simpa using hlen, ↓reduceIte, sub_sub_cancel]
            have : 0 < 1 - p / u := by rw [sub_pos, div_lt_one hu0]; exact hpu
            have : 0 < p / u := div_pos hp0 hu0
            have : (0 : ℝ) < subseqCount (List.ofFn v.2) (List.ofFn w.2) := Nat.cast_pos.mpr hcw_pos
            positivity
          let fv : ℝ → ℝ := fun s => deletionProb (1 - s) (List.ofFn v.2) (List.ofFn w.2)
          have hQv_cont : ContinuousAt fv (p / u) := by
            dsimp only [fv]; unfold deletionProb; simp only [List.length_ofFn, show w.1.1 ≤ v.1.1 by simpa using hlen, ↓reduceIte, sub_sub_cancel]; fun_prop
          have heq : (fun s => if fv s ≤ 0 then 0 else fv s * log2 (fv s / deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2))) =ᶠ[𝓝 (p / u)]
              (fun s => fv s * (Real.log (fv s / deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2)) / Real.log 2)) := by
            filter_upwards [hQv_cont.eventually (Ioi_mem_nhds hQv_pos)] with s hs
            rw [if_neg (not_le.mpr hs)]; rfl
          refine ContinuousAt.congr ?_ heq.symm
          have hdiv_c : ContinuousAt (fun s => fv s / deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2)) (p / u) :=
            hQv_cont.div_const _
          have hlog_c : ContinuousAt (fun s => Real.log (fv s / deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2))) (p / u) :=
            ContinuousAt.comp (g := Real.log) (Real.continuousAt_log (div_pos hQv_pos hQz_pos).ne') hdiv_c
          exact hQv_cont.mul (hlog_c.div_const _)
      · have h0 : ∀ s, deletionProb (1 - s) (List.ofFn v.2) (List.ofFn w.2) = 0 := fun s => by
          unfold deletionProb; simp only [List.length_ofFn]; rw [if_neg (by simpa using hlen)]
        simp_rw [h0]; exact continuousAt_const
    -- For v = z: klFn z z is differentiable at p/u with minimum 0, so derivative is 0!
    have hkl_self_deriv : ∀ z : DelOut n, HasDerivAt (klFn z z) 0 (p / u) := fun z => by
      have hdiff_s : DifferentiableAt ℝ (klFn z z) (p / u) := by
        unfold klFn
        refine DifferentiableAt.fun_sum fun w _ => ?_
        by_cases hlen : w.1.1 ≤ z.1.1
        · by_cases hcw : subseqCount (List.ofFn z.2) (List.ofFn w.2) = 0
          · have h0 : ∀ s, deletionProb (1 - s) (List.ofFn z.2) (List.ofFn w.2) = 0 := fun s => by
              unfold deletionProb; simp [List.length_ofFn, hlen, hcw]
            simp_rw [h0]; simp only [le_refl, ↓reduceIte]; exact differentiableAt_const (0 : ℝ)
          · have hcw_pos : (0 : ℝ) < subseqCount (List.ofFn z.2) (List.ofFn w.2) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcw)
            have hQ_pos : 0 < deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2) := by
              unfold deletionProb; simp only [List.length_ofFn, hlen, ↓reduceIte, sub_sub_cancel]
              have : 0 < 1 - p / u := by rw [sub_pos, div_lt_one hu0]; exact hpu
              have : 0 < p / u := div_pos hp0 hu0
              positivity
            let fz : ℝ → ℝ := fun s => deletionProb (1 - s) (List.ofFn z.2) (List.ofFn w.2)
            have hQ_diff : DifferentiableAt ℝ fz (p / u) := by
              dsimp only [fz]; unfold deletionProb; simp only [List.length_ofFn, hlen, ↓reduceIte, sub_sub_cancel]; fun_prop
            have heq : (fun s => if fz s ≤ 0 then 0 else fz s * log2 (fz s / fz (p / u))) =ᶠ[𝓝 (p / u)]
                (fun s => fz s * (Real.log (fz s / fz (p / u)) / Real.log 2)) := by
              filter_upwards [hQ_diff.continuousAt.eventually (Ioi_mem_nhds hQ_pos)] with s hs
              rw [if_neg (not_le.mpr hs)]; rfl
            have hdiv_d : DifferentiableAt ℝ (fun s => fz s / fz (p / u)) (p / u) := hQ_diff.div_const _
            have hlog_d : DifferentiableAt ℝ (fun s => Real.log (fz s / fz (p / u))) (p / u) :=
              DifferentiableAt.comp (p / u) (Real.differentiableAt_log (div_pos hQ_pos hQ_pos).ne') hdiv_d
            exact (hQ_diff.mul (hlog_d.div_const _)).congr_of_eventuallyEq heq
        · have h0 : ∀ s, deletionProb (1 - s) (List.ofFn z.2) (List.ofFn w.2) = 0 := fun s => by
            unfold deletionProb; simp [List.length_ofFn, hlen]
          simp_rw [h0]; simp only [le_refl, ↓reduceIte]; exact differentiableAt_const (0 : ℝ)
      have hmin : IsLocalMin (klFn z z) (p / u) := by
        have h0 : klFn z z (p / u) = 0 := by
          unfold klFn; apply Finset.sum_eq_zero; intro w _
          split_ifs with h
          · rfl
          · have hpos : 0 < deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2) := not_le.mp h
            rw [div_self hpos.ne']; simp [log2]
        filter_upwards [Ioo_mem_nhds (div_pos hp0 hu0) ((div_lt_one hu0).mpr hpu)] with s hs
        rw [h0]
        change 0 ≤ klDivergence (delOutLawFromDelOut z hs.1.le hs.2.le) (delOutLawFromDelOut z hpu0 hpu1)
        refine klDivergence_nonneg _ _ fun w hw => ?_
        -- Support of delOutLawFromDelOut z s is independent of s ∈ (0, 1)
        simp only [delOutLawFromDelOut] at hw ⊢
        unfold deletionProb at hw ⊢
        split_ifs at hw ⊢ with hlen
        · have h1 : 0 < 1 - p / u := by rw [sub_pos, div_lt_one hu0]; exact hpu
          have h2 : 0 < p / u := div_pos hp0 hu0
          rw [sub_sub_cancel] at hw
          have hc0 : (subseqCount (List.ofFn z.2) (List.ofFn w.2) : ℝ) = 0 := by
            rcases mul_eq_zero.mp hw with h | h
            · rcases mul_eq_zero.mp h with hc | hp1
              · exact hc
              · exfalso; exact (pow_pos h2 _).ne' hp1
            · exfalso; exact (pow_pos h1 _).ne' h
          simp [hc0]
        · rfl
      have hderiv0 := hmin.hasDerivAt_eq_zero hdiff_s.hasDerivAt
      rw [← hderiv0]; exact hdiff_s.hasDerivAt
    -- For each (z, v), compute the limit of (deletionProb (ε / u) (List.ofFn z.2) v / ε) * klFn z v (p / (u - ε)) as ε ↓ 0
    have hterm_lim : ∀ (z v : DelOut n),
        Tendsto (fun ε : ℝ => (deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) / ε) * klFn z v (p / (u - ε)))
          (𝓝[>] 0)
          (𝓝 (if v.1.1 + 1 = z.1.1 then
                (1 / u) * (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * klFn z v (p / u)
              else 0)) := by
      intro z v
      have hs_tendsto : Tendsto (fun ε : ℝ => p / (u - ε)) (𝓝[>] 0) (𝓝 (p / u)) := by
        have h1 : Tendsto (fun ε : ℝ => u - ε) (𝓝[>] 0) (𝓝 (u - 0)) :=
          tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
        rw [sub_zero] at h1
        exact tendsto_const_nhds.div h1 hu0.ne'
      by_cases hgt : z.1.1 < v.1.1
      · have hne : ¬(v.1.1 + 1 = z.1.1) := by omega
        rw [if_neg hne]
        have h0 : ∀ ε, deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) = 0 := fun ε => by
          unfold deletionProb; simp [not_le.mpr hgt]
        simp_rw [h0, zero_div, zero_mul]; exact tendsto_const_nhds
      · have hvz : v.1.1 ≤ z.1.1 := not_lt.mp hgt
        by_cases hcnt0 : subseqCount (List.ofFn z.2) (List.ofFn v.2) = 0
        · have h0 : ∀ ε, deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) = 0 := fun ε => by
            unfold deletionProb; simp [hvz, hcnt0]
          simp_rw [h0, zero_div, zero_mul, hcnt0, Nat.cast_zero, mul_zero, zero_mul, ite_self]
          exact tendsto_const_nhds
        · by_cases heq_len : v.1.1 = z.1.1
          · -- Same length and subseqCount > 0 ⇒ v = z!
            have hv_eq : v = z := by
              have hcnt_pos : 0 < subseqCount (List.ofFn z.2) (List.ofFn v.2) := Nat.pos_of_ne_zero hcnt0
              rw [subseqCount_eq_card_masks, Finset.card_pos] at hcnt_pos
              obtain ⟨D, hD⟩ := hcnt_pos
              have hmask := (Finset.mem_filter.mp hD).2
              have hcard : (Finset.univ.filter (fun i : Fin z.1.1 => D i = true)).card = z.1.1 := by
                rw [← length_applyMask z.2 D, hmask, List.length_ofFn, heq_len]
              have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (show (Finset.univ : Finset (Fin z.1.1)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
              have hDtrue : D = fun _ => true := funext fun i =>
                (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
              subst hDtrue
              have hof : List.ofFn z.2 = List.ofFn v.2 := by simpa [applyMask, List.ofFn_eq_map] using hmask
              cases v with
              | mk kv fv =>
                cases z with
                | mk kz fz =>
                  have hk : kv = kz := Fin.ext heq_len
                  subst hk; congr 1
                  exact List.ofFn_injective (by simpa using hof.symm)
            subst hv_eq
            have hne : ¬(v.1.1 + 1 = v.1.1) := by omega
            rw [if_neg hne]
            -- klFn v v (p / (u - ε)) / ε → 0 because d/dε klFn v v (p / (u - ε))|_{ε=0} = 0!
            have hcomp_deriv : HasDerivAt (fun ε => klFn v v (p / (u - ε))) 0 0 := by
              have hinner_d : HasDerivAt (fun ε : ℝ => p / (u - ε)) (p / u ^ 2) 0 := by
                have h1 : HasDerivAt (fun ε : ℝ => u - ε) (-1) 0 :=
                  ((hasDerivAt_const (0 : ℝ) u).sub (hasDerivAt_id (0 : ℝ))).congr_deriv (by ring)
                have h2 := (hasDerivAt_const (0 : ℝ) p).div h1 (by simpa using hu0.ne')
                exact h2.congr_deriv (by simp)
              have h0eq : p / (u - (0 : ℝ)) = p / u := by rw [sub_zero]
              have hc := (h0eq ▸ hkl_self_deriv v).comp (0 : ℝ) hinner_d
              exact hc.congr_deriv (by ring)
            have hkl_div : Tendsto (fun ε : ℝ => klFn v v (p / (u - ε)) / ε) (𝓝[>] 0) (𝓝 0) := by
              have h0 : klFn v v (p / u) = 0 := by
                unfold klFn; apply Finset.sum_eq_zero; intro w _
                split_ifs with h
                · rfl
                · rw [div_self (not_le.mp h).ne']; simp [log2]
              have h1 := hcomp_deriv.tendsto_slope_zero_right
              refine h1.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
              simp only [smul_eq_mul, zero_add, sub_zero, h0, inv_mul_eq_div]
            have hdel_lim : Tendsto (fun ε : ℝ => deletionProb (ε / u) (List.ofFn v.2) (List.ofFn v.2)) (𝓝[>] 0)
                (𝓝 ((subseqCount (List.ofFn v.2) (List.ofFn v.2) : ℝ))) := by
              unfold deletionProb
              simp only [List.length_ofFn, le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
              have h1 : Tendsto (fun ε : ℝ => 1 - ε / u) (𝓝[>] 0) (𝓝 1) := by
                have h : Tendsto (fun ε : ℝ => ε / u) (𝓝[>] 0) (𝓝 (0 / u)) :=
                  (tendsto_id.mono_left nhdsWithin_le_nhds).div_const u
                simpa using tendsto_const_nhds.sub h
              simpa using tendsto_const_nhds.mul (h1.pow v.1.1)
            have hmul := hdel_lim.mul hkl_div
            rw [mul_zero] at hmul
            refine hmul.congr fun ε => by ring
          · by_cases h1 : v.1.1 + 1 = z.1.1
            · -- Single deletion: |v| = |z| - 1!
              rw [if_pos h1]
              have hprob_div : Tendsto (fun ε : ℝ => deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) / ε) (𝓝[>] 0)
                  (𝓝 ((1 / u) * (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ))) := by
                have heq : (fun ε : ℝ => deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) / ε) =ᶠ[𝓝[>] 0]
                    (fun ε : ℝ => (1 / u) * (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * (1 - ε / u) ^ v.1.1) := by
                  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                  unfold deletionProb
                  simp only [List.length_ofFn, hvz, ↓reduceIte]
                  have hsub : z.1.1 - v.1.1 = 1 := by omega
                  rw [hsub, pow_one]
                  field_simp [hε.ne', hu0.ne']
                refine Tendsto.congr' heq.symm ?_
                have hlim1 : Tendsto (fun ε : ℝ => 1 - ε / u) (𝓝[>] 0) (𝓝 1) := by
                  have h : Tendsto (fun ε : ℝ => ε / u) (𝓝[>] 0) (𝓝 (0 / u)) :=
                    (tendsto_id.mono_left nhdsWithin_le_nhds).div_const u
                  simpa using tendsto_const_nhds.sub h
                simpa using tendsto_const_nhds.mul (hlim1.pow v.1.1)
              exact hprob_div.mul ((hkl_cont z v hvz hcnt0).tendsto.comp hs_tendsto)
            · -- Two or more deletions: |z| - |v| ≥ 2!
              rw [if_neg h1]
              have hge2 : 2 ≤ z.1.1 - v.1.1 := by omega
              have hprob_div : Tendsto (fun ε : ℝ => deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) / ε) (𝓝[>] 0) (𝓝 0) := by
                have heq : (fun ε : ℝ => deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) / ε) =ᶠ[𝓝[>] 0]
                    (fun ε : ℝ => (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * (1 / u) *
                      (ε / u) ^ (z.1.1 - v.1.1 - 1) * (1 - ε / u) ^ v.1.1) := by
                  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                  unfold deletionProb
                  simp only [List.length_ofFn, hvz, ↓reduceIte]
                  have hexp : z.1.1 - v.1.1 = (z.1.1 - v.1.1 - 1) + 1 := by omega
                  rw [hexp, pow_succ]
                  have hcancel : (ε / u) / ε = 1 / u := by field_simp [hε.ne', hu0.ne']
                  calc (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * (1 - ε / u) ^ v.1.1 *
                        ((ε / u) ^ (z.1.1 - v.1.1 - 1) * (ε / u)) / ε
                      = (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * ((ε / u) / ε) *
                        (ε / u) ^ (z.1.1 - v.1.1 - 1) * (1 - ε / u) ^ v.1.1 := by ring
                    _ = (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * (1 / u) *
                        (ε / u) ^ (z.1.1 - v.1.1 - 1) * (1 - ε / u) ^ v.1.1 := by rw [hcancel]
                refine Tendsto.congr' heq.symm ?_
                have h0lim : Tendsto (fun ε : ℝ => (ε / u) ^ (z.1.1 - v.1.1 - 1)) (𝓝[>] 0) (𝓝 0) := by
                  have h : Tendsto (fun ε : ℝ => (ε / u) ^ (z.1.1 - v.1.1 - 1)) (𝓝[>] 0) (𝓝 ((0 / u) ^ (z.1.1 - v.1.1 - 1))) :=
                    ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const u).pow (z.1.1 - v.1.1 - 1)
                  simpa [zero_pow (by omega : z.1.1 - v.1.1 - 1 ≠ 0)] using h
                have h1lim : Tendsto (fun ε : ℝ => (1 - ε / u) ^ v.1.1) (𝓝[>] 0) (𝓝 1) := by
                  have h : Tendsto (fun ε : ℝ => ε / u) (𝓝[>] 0) (𝓝 (0 / u)) :=
                    (tendsto_id.mono_left nhdsWithin_le_nhds).div_const u
                  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).pow v.1.1
                simpa using (tendsto_const_nhds.mul h0lim).mul h1lim
              simpa using hprob_div.mul ((hkl_cont z v hvz hcnt0).tendsto.comp hs_tendsto)
    -- Sum hterm_lim over v and z
    have hsum_lim : Tendsto
        (fun ε : ℝ => ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
          ∑ v : DelOut n, (deletionProb (ε / u) (List.ofFn z.2) (List.ofFn v.2) / ε) * klFn z v (p / (u - ε)))
        (𝓝[>] 0)
        (𝓝 (∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
          ∑ v : DelOut n, if v.1.1 + 1 = z.1.1 then
            (1 / u) * (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * klFn z v (p / u) else 0)) :=
      tendsto_sum_finset _ _ _ fun z _ => tendsto_const_nhds.mul (tendsto_sum_finset _ _ _ fun v _ => hterm_lim z v)
    -- Match the limit expression with L!
    have hlim_eq_L :
        (∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
          ∑ v : DelOut n, if v.1.1 + 1 = z.1.1 then
            (1 / u) * (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * klFn z v (p / u) else 0) = L := by
      dsimp only [L]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hinner_eq :
          (∑ v : DelOut n, if v.1.1 + 1 = z.1.1 then
            (1 / u) * (subseqCount (List.ofFn z.2) (List.ofFn v.2) : ℝ) * klFn z v (p / u) else 0) =
          (1 / u) * ((runs (List.ofFn z.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
            (ℓ : ℝ) * klDivergence
              (delOutLawFromDelOut (deleteRun z rIdx) hpu0 hpu1)
              (delOutLawFromDelOut z hpu0 hpu1))).sum := by
        rw [← sum_deletePos_eq_sum_runs z (fun y' =>
          klDivergence (delOutLawFromDelOut y' hpu0 hpu1) (delOutLawFromDelOut z hpu0 hpu1))]
        rw [Finset.mul_sum]
        -- Group ∑ idx : Fin z.1.1 by v = deletePos z idx!
        have hdel_cnt : ∀ v : DelOut n, v.1.1 + 1 = z.1.1 →
            subseqCount (List.ofFn z.2) (List.ofFn v.2) =
            (Finset.univ.filter (fun idx : Fin z.1.1 => deletePos z idx = v)).card := fun v hv => by
          rw [subseqCount_eq_card_masks]
          -- Bijection between masks D of weight z.1.1 - 1 (i.e. 1 false entry) and idx : Fin z.1.1!
          refine Finset.card_bij (fun (D : Fin z.1.1 → Bool) hD =>
            -- D has exactly one false entry; find it!
            let hmask := (Finset.mem_filter.mp hD).2
            let htrue : (Finset.univ.filter (fun i : Fin z.1.1 => D i = true)).card = z.1.1 - 1 := by
              rw [← length_applyMask z.2 D, hmask, List.length_ofFn]; omega
            let hfalse_pos : 0 < (Finset.univ.filter (fun i : Fin z.1.1 => D i = false)).card := by
              have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin z.1.1))) (fun i => D i = true)
              have hf : Finset.univ.filter (fun i : Fin z.1.1 => ¬D i = true) =
                  Finset.univ.filter (fun i : Fin z.1.1 => D i = false) := by ext i; cases D i <;> simp
              rw [hf, htrue, Finset.card_univ, Fintype.card_fin] at htot; omega
            Classical.choose (Finset.card_pos.mp hfalse_pos)) ?_ ?_ ?_
          · intro D hD
            have hmask := (Finset.mem_filter.mp hD).2
            have htrue : (Finset.univ.filter (fun i : Fin z.1.1 => D i = true)).card = z.1.1 - 1 := by
              rw [← length_applyMask z.2 D, hmask, List.length_ofFn]; omega
            have hfalse_card : (Finset.univ.filter (fun i : Fin z.1.1 => D i = false)).card = 1 := by
              have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin z.1.1))) (fun i => D i = true)
              have hf : Finset.univ.filter (fun i : Fin z.1.1 => ¬D i = true) =
                  Finset.univ.filter (fun i : Fin z.1.1 => D i = false) := by ext i; cases D i <;> simp
              rw [hf, htrue, Finset.card_univ, Fintype.card_fin] at htot; omega
            set idx := Classical.choose (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin z.1.1 => D i = false)).card))
            have hidx_f : D idx = false := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin z.1.1 => D i = false)).card)))).2
            have hD_eq : D = fun i => decide (i ≠ idx) := by
              funext i
              by_cases hi : i = idx
              · subst hi; simp [hidx_f]
              · simp only [hi, ne_eq, not_false_eq_true, decide_true]
                by_contra hDf
                have hDf' : D i = false := by cases h : D i <;> simp [h] at hDf ⊢
                have hcard2 : 2 ≤ (Finset.univ.filter (fun j : Fin z.1.1 => D j = false)).card := by
                  have hsub : ({i, idx} : Finset (Fin z.1.1)) ⊆ Finset.univ.filter (fun j => D j = false) := by
                    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                    rcases hj with rfl | rfl <;> simp [hDf', hidx_f]
                  have := Finset.card_le_card hsub
                  rwa [Finset.card_pair hi] at this
                omega
            -- Show applyMask z.2 (fun i => decide (i ≠ idx)) = (List.ofFn z.2).eraseIdx idx.1
            have hfilt_erase : (List.finRange z.1.1).filter (fun i => decide (i ≠ idx)) =
                (List.finRange z.1.1).eraseIdx idx.1 :=
              finRange_filter_ne z.1.1 idx
            have hof_del : List.ofFn (deletePos z idx).2 = List.ofFn v.2 := by
              rw [ofFn_deletePos, ← hmask, hD_eq]
              unfold applyMask
              rw [hfilt_erase, List.ofFn_eq_map, List.eraseIdx_map]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            cases h1 : deletePos z idx with
            | mk k1 f1 =>
              cases v with
              | mk k2 f2 =>
                rw [h1] at hof_del
                have hk : k1 = k2 := Fin.ext (by have := congr_arg List.length hof_del; simpa using this)
                subst hk; congr 1; funext j
                have := congr_arg (fun l : List Bool => l[j.1]?) hof_del
                rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos j.2, dif_pos j.2] at this
                exact Option.some.inj this
          · intro D₁ hD₁ D₂ hD₂ heq
            have huniq : ∀ (D : Fin z.1.1 → Bool) (idx : Fin z.1.1),
                (Finset.univ.filter (fun i : Fin z.1.1 => D i = false)).card = 1 →
                D idx = false → D = fun i => decide (i ≠ idx) := fun D idx hfc hidx_f => by
              funext i
              by_cases hi : i = idx
              · subst hi; simp [hidx_f]
              · simp only [hi, ne_eq, not_false_eq_true, decide_true]
                by_contra hDf
                have hDf' : D i = false := by cases h : D i <;> simp [h] at hDf ⊢
                have hcard2 : 2 ≤ (Finset.univ.filter (fun j : Fin z.1.1 => D j = false)).card := by
                  have hsub : ({i, idx} : Finset (Fin z.1.1)) ⊆ Finset.univ.filter (fun j => D j = false) := by
                    intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
                    rcases hj with rfl | rfl <;> simp [hDf', hidx_f]
                  have := Finset.card_le_card hsub
                  rwa [Finset.card_pair hi] at this
                omega
            have hfc1 : (Finset.univ.filter (fun i : Fin z.1.1 => D₁ i = false)).card = 1 := by
              have htrue : (Finset.univ.filter (fun i : Fin z.1.1 => D₁ i = true)).card = z.1.1 - 1 := by
                rw [← length_applyMask z.2 D₁, (Finset.mem_filter.mp hD₁).2, List.length_ofFn]; omega
              have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin z.1.1))) (fun i => D₁ i = true)
              have hf : Finset.univ.filter (fun i : Fin z.1.1 => ¬D₁ i = true) =
                  Finset.univ.filter (fun i : Fin z.1.1 => D₁ i = false) := by ext i; cases D₁ i <;> simp
              rw [hf, htrue, Finset.card_univ, Fintype.card_fin] at htot; omega
            have hfc2 : (Finset.univ.filter (fun i : Fin z.1.1 => D₂ i = false)).card = 1 := by
              have htrue : (Finset.univ.filter (fun i : Fin z.1.1 => D₂ i = true)).card = z.1.1 - 1 := by
                rw [← length_applyMask z.2 D₂, (Finset.mem_filter.mp hD₂).2, List.length_ofFn]; omega
              have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin z.1.1))) (fun i => D₂ i = true)
              have hf : Finset.univ.filter (fun i : Fin z.1.1 => ¬D₂ i = true) =
                  Finset.univ.filter (fun i : Fin z.1.1 => D₂ i = false) := by ext i; cases D₂ i <;> simp
              rw [hf, htrue, Finset.card_univ, Fintype.card_fin] at htot; omega
            have hf1 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin z.1.1 => D₁ i = false)).card)))).2
            have hf2 := (Finset.mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun i : Fin z.1.1 => D₂ i = false)).card)))).2
            have h1 := huniq D₁ _ hfc1 hf1
            have h2 := huniq D₂ _ hfc2 hf2
            exact h1.trans ((congr_arg (fun idx i => decide (i ≠ idx)) heq).trans h2.symm)
          · intro idx hidx
            have hdel := (Finset.mem_filter.mp hidx).2
            let D : Fin z.1.1 → Bool := fun i => decide (i ≠ idx)
            have hfilt_erase : (List.finRange z.1.1).filter (fun i => decide (i ≠ idx)) =
                (List.finRange z.1.1).eraseIdx idx.1 :=
              finRange_filter_ne z.1.1 idx
            have hD_mem : D ∈ Finset.univ.filter (fun D : Fin z.1.1 → Bool => applyMask z.2 D = List.ofFn v.2) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hdel, ofFn_deletePos]
              unfold applyMask; rw [hfilt_erase, List.ofFn_eq_map, List.eraseIdx_map]
            refine ⟨D, hD_mem, ?_⟩
            have hfalse : Finset.univ.filter (fun i : Fin z.1.1 => D i = false) = {idx} := by
              ext i; simp [D]
            have hmem_c := Classical.choose_spec (Finset.card_pos.mp (by rw [hfalse]; simp :
              0 < (Finset.univ.filter (fun i : Fin z.1.1 => D i = false)).card))
            exact Finset.mem_singleton.mp ((Finset.ext_iff.mp hfalse _).mp hmem_c)
        -- Now group ∑ idx by v = deletePos z idx
        rw [← Finset.sum_fiberwise_of_maps_to (g := deletePos z) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v.1.1 + 1 = z.1.1
        · rw [if_pos hv, hdel_cnt v hv]
          have hconst : ∑ idx ∈ Finset.univ.filter (fun idx : Fin z.1.1 => deletePos z idx = v),
              (1 / u) * klDivergence (delOutLawFromDelOut (deletePos z idx) hpu0 hpu1) (delOutLawFromDelOut z hpu0 hpu1) =
              ∑ _idx ∈ Finset.univ.filter (fun idx : Fin z.1.1 => deletePos z idx = v),
              (1 / u) * klFn z v (p / u) :=
            Finset.sum_congr rfl fun idx hidx => by
              rw [(Finset.mem_filter.mp hidx).2]; rfl
          rw [hconst, Finset.sum_const, nsmul_eq_mul]; ring
        · rw [if_neg hv]
          symm; apply Finset.sum_eq_zero; intro idx hidx
          have hlen_eq : (deletePos z idx).1.1 + 1 = z.1.1 := by
            have := idx.2; simp [deletePos]; omega
          rw [(Finset.mem_filter.mp hidx).2] at hlen_eq
          exact absurd hlen_eq hv
      rw [hinner_eq]; ring
    rw [hlim_eq_L] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hpu)] with ε hε
    exact (hdiff_eq ε hε.1 hε.2).symm
  have hL_eq : L' = L := tendsto_nhds_unique hleft_L' hleft_L
  change HasDerivAt (cascadeCondEntropy x p) L u
  rw [← hL_eq]; exact hL'

/-- **Theorem 5, Part 2b (`thm:differential`, Cascade Integral Representation):**
For any `x ∈ {0, 1}^n` and `p₁, p₂ ∈ (0, 1)`,
`∫ u in p₁..1, ∂/∂u H(Y(p₁ p₂) | Y(u)) du = H(Y(p₁ p₂) | X^n = x) - H(Y(p₁ p₂) | Y(p₁))`. -/
theorem thm_differential_cascade_integral {n : ℕ} (x : Word n) {p₁ p₂ : ℝ}
    (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1) (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    let p := p₁ * p₂
    (∫ u in p₁..1, deriv (cascadeCondEntropy x p) u) =
      shannonEntropy (delOutLaw x (mul_nonneg hp₁0.le hp₂0.le) (mul_le_one₀ hp₁1.le hp₂0.le hp₂1.le)) -
      cascadeCondEntropy x p p₁ := by
  intro p
  have hp0 : 0 < p := mul_pos hp₁0 hp₂0
  have hp_lt_p1 : p < p₁ := by nlinarith
  have hderiv : ∀ u ∈ Set.uIcc p₁ 1,
      HasDerivAt (cascadeCondEntropy x p) (deriv (cascadeCondEntropy x p) u) u := fun u hu => by
    rw [Set.uIcc_of_le hp₁1.le] at hu
    exact (differentiableAt_cascadeCondEntropy x hp0 (lt_of_lt_of_le hp_lt_p1 hu.1)).hasDerivAt
  -- Continuity of deriv (cascadeCondEntropy x p) on [p₁, 1]
  have hcont : ContinuousOn (deriv (cascadeCondEntropy x p)) (Set.uIcc p₁ 1) := by
    rw [Set.uIcc_of_le hp₁1.le]
    -- On [p₁, 1], deriv (cascadeCondEntropy x p) u equals the explicit smooth formula from thm_differential_cascade_debruijn
    -- Even simpler: compute deriv directly as a continuous function of u ∈ [p₁, 1]
    -- Each summand of cascadeCondEntropy is C¹ on [p₁, 1] (product of polynomials and smooth negPLogP of positive rationals)
    have hformula : ∀ u ∈ Set.Icc p₁ 1,
        deriv (cascadeCondEntropy x p) u =
        (1 / u) * ∑ z : DelOut n, deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2) *
          ((runs (List.ofFn z.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
            (ℓ : ℝ) * ∑ w : DelOut n,
              if deletionProb (1 - p / u) (List.ofFn (deleteRun z rIdx).2) (List.ofFn w.2) ≤ 0 then 0
              else deletionProb (1 - p / u) (List.ofFn (deleteRun z rIdx).2) (List.ofFn w.2) *
                log2 (deletionProb (1 - p / u) (List.ofFn (deleteRun z rIdx).2) (List.ofFn w.2) /
                      deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2)))).sum := fun u hu => by
      have hd := thm_differential_cascade_debruijn x hp0 (lt_of_lt_of_le hp_lt_p1 hu.1) hu.2
      exact hd.deriv
    refine ContinuousOn.congr ?_ hformula
    -- Show the RHS is continuous on [p₁, 1]
    have hdiv_cont : ContinuousOn (fun u : ℝ => (1 : ℝ) / u) (Set.Icc p₁ 1) :=
      continuousOn_const.div continuousOn_id fun u hu => (lt_of_lt_of_le hp₁0 hu.1).ne'
    refine hdiv_cont.mul (continuousOn_sum_finset _ _ fun z _ => ?_)
    have hdel_c : ContinuousOn (fun u : ℝ => deletionProb (1 - u) (List.ofFn x) (List.ofFn z.2)) (Set.Icc p₁ 1) := by
      unfold deletionProb
      simp only [List.length_ofFn]
      by_cases h : z.1.1 ≤ n
      · simp only [h, ↓reduceIte, sub_sub_cancel]; fun_prop
      · simp only [h, ↓reduceIte]; exact continuousOn_const
    refine hdel_c.mul ?_
    -- List sum of continuous functions is continuous
    have hlist_cont : ∀ (ls : List ((Bool × ℕ) × ℕ)),
        (∀ item ∈ ls, ContinuousOn (fun u : ℝ =>
          (item.1.2 : ℝ) * ∑ w : DelOut n,
            if deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) ≤ 0 then 0
            else deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) *
              log2 (deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) /
                    deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2))) (Set.Icc p₁ 1)) →
        ContinuousOn (fun u : ℝ => (ls.map fun item =>
          (item.1.2 : ℝ) * ∑ w : DelOut n,
            if deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) ≤ 0 then 0
            else deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) *
              log2 (deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) /
                    deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2))).sum) (Set.Icc p₁ 1) := by
      intro ls
      induction ls with
      | nil => intro _; exact continuousOn_const
      | cons hd tl ih =>
        intro hall
        simp only [List.map_cons, List.sum_cons]
        exact (hall hd (by simp)).add (ih fun item hi => hall item (by simp [hi]))
    refine hlist_cont _ fun item _ => continuousOn_const.mul (continuousOn_sum_finset _ _ fun w _ => ?_)
    -- Each w term is either identically 0 (when subseqCount (deleteRun z item.2) w = 0) or smooth & positive
    by_cases hlen : w.1.1 ≤ (deleteRun z item.2).1.1
    · by_cases hcw : subseqCount (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) = 0
      · have h0 : ∀ u, deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) = 0 := fun u => by
          unfold deletionProb; simp [List.length_ofFn, hlen, hcw]
        simp_rw [h0]; simp only [le_refl, ↓reduceIte]; exact continuousOn_const
      · by_cases hcz : w.1.1 ≤ z.1.1 ∧ subseqCount (List.ofFn z.2) (List.ofFn w.2) ≠ 0
        · have hQv_pos : ∀ u ∈ Set.Icc p₁ 1, 0 < deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) := fun u hu => by
            unfold deletionProb; simp only [List.length_ofFn, hlen, ↓reduceIte, sub_sub_cancel]
            have hu0 : 0 < u := lt_of_lt_of_le hp₁0 hu.1
            have : 0 < 1 - p / u := by rw [sub_pos, div_lt_one hu0]; exact lt_of_lt_of_le hp_lt_p1 hu.1
            have : 0 < p / u := div_pos hp0 hu0
            have : (0 : ℝ) < subseqCount (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcw)
            positivity
          have hQz_pos : ∀ u ∈ Set.Icc p₁ 1, 0 < deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2) := fun u hu => by
            unfold deletionProb; simp only [List.length_ofFn, hcz.1, ↓reduceIte, sub_sub_cancel]
            have hu0 : 0 < u := lt_of_lt_of_le hp₁0 hu.1
            have : 0 < 1 - p / u := by rw [sub_pos, div_lt_one hu0]; exact lt_of_lt_of_le hp_lt_p1 hu.1
            have : 0 < p / u := div_pos hp0 hu0
            have : (0 : ℝ) < subseqCount (List.ofFn z.2) (List.ofFn w.2) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcz.2)
            positivity
          let fv : ℝ → ℝ := fun u => deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2)
          let fz : ℝ → ℝ := fun u => deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2)
          have hQv_c : ContinuousOn fv (Set.Icc p₁ 1) := by
            dsimp only [fv]; unfold deletionProb; simp only [List.length_ofFn, hlen, ↓reduceIte, sub_sub_cancel]
            fun_prop (disch := intro u hu; exact (lt_of_lt_of_le hp₁0 hu.1).ne')
          have hQz_c : ContinuousOn fz (Set.Icc p₁ 1) := by
            dsimp only [fz]; unfold deletionProb; simp only [List.length_ofFn, hcz.1, ↓reduceIte, sub_sub_cancel]
            fun_prop (disch := intro u hu; exact (lt_of_lt_of_le hp₁0 hu.1).ne')
          refine ContinuousOn.congr (f := fun u => fv u * (Real.log (fv u / fz u) / Real.log 2)) ?_ (fun u hu => by
            rw [if_neg (not_le.mpr (hQv_pos u hu))]; rfl)
          exact hQv_c.mul (((hQv_c.div hQz_c fun u hu => (hQz_pos u hu).ne').log
            fun u hu => (div_pos (hQv_pos u hu) (hQz_pos u hu)).ne').div_const _)
        · have hQz0 : ∀ u, deletionProb (1 - p / u) (List.ofFn z.2) (List.ofFn w.2) = 0 := fun u => by
            unfold deletionProb; simp only [List.length_ofFn]
            by_cases hl : w.1.1 ≤ z.1.1
            · have hc0 : subseqCount (List.ofFn z.2) (List.ofFn w.2) = 0 := by
                by_contra hne; exact hcz ⟨hl, hne⟩
              simp [hl, hc0]
            · simp [hl]
          simp_rw [hQz0, div_zero, show log2 0 = 0 by simp [log2], mul_zero, ite_self]
          exact continuousOn_const
    · have h0 : ∀ u, deletionProb (1 - p / u) (List.ofFn (deleteRun z item.2).2) (List.ofFn w.2) = 0 := fun u => by
        unfold deletionProb; simp [List.length_ofFn, hlen]
      simp_rw [h0]; simp only [le_refl, ↓reduceIte]; exact continuousOn_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  -- Evaluate cascadeCondEntropy x p 1 = shannonEntropy (delOutLaw x p)
  have h1 : cascadeCondEntropy x p 1 =
      shannonEntropy (delOutLaw x (mul_nonneg hp₁0.le hp₂0.le) (mul_le_one₀ hp₁1.le hp₂0.le hp₂1.le)) := by
    unfold cascadeCondEntropy shannonEntropy delOutLaw delOutLawFromDelOut
    rw [Finset.sum_eq_single (⟨⟨n, Nat.lt_succ_self n⟩, x⟩ : DelOut n)]
    · have hd1 : deletionProb (1 - 1) (List.ofFn x) (List.ofFn x) = 1 := by
        unfold deletionProb
        simp only [List.length_ofFn, le_refl, ↓reduceIte, sub_self, Nat.sub_self, pow_zero,
          sub_zero, one_pow, mul_one]
        have hcnt : subseqCount (List.ofFn x) (List.ofFn x) = 1 := by
          rw [subseqCount_eq_card_masks]
          have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = List.ofFn x) = {fun _ => true} := by
            ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hD
              have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
                rw [← length_applyMask x D, hD, List.length_ofFn]
              have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
              funext i
              have hi : i ∈ Finset.univ.filter (fun i : Fin n => D i = true) := hall.symm ▸ Finset.mem_univ i
              exact (Finset.mem_filter.mp hi).2
            · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
          rw [hfilt, Finset.card_singleton]
        simp [hcnt]
      rw [hd1, one_mul, div_one]
    · intro z _ hz
      have hd0 : deletionProb (1 - 1) (List.ofFn x) (List.ofFn z.2) = 0 := by
        unfold deletionProb
        simp only [List.length_ofFn]
        have hle : z.1.1 ≤ n := by omega
        rw [if_pos hle]
        by_cases hlen : z.1.1 = n
        · have hcnt0 : subseqCount (List.ofFn x) (List.ofFn z.2) = 0 := by
            rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro D hD
            have hmask := (Finset.mem_filter.mp hD).2
            have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
              rw [← length_applyMask x D, hmask, List.length_ofFn, hlen]
            have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
              (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
            have hDtrue : D = fun _ => true := funext fun i =>
              (Finset.mem_filter.mp ((Finset.ext_iff.mp hall i).mpr (Finset.mem_univ i))).2
            subst hDtrue
            have hof : List.ofFn x = List.ofFn z.2 := by simpa [applyMask, List.ofFn_eq_map] using hmask
            apply hz
            cases z with
            | mk kz fz =>
              have hk : kz = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hlen
              subst hk; congr 1; funext j
              have := congr_arg (fun l : List Bool => l[j.1]?) hof.symm
              rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos j.2, dif_pos j.2] at this
              exact Option.some.inj this
          simp [hcnt0]
        · have hsub_pos : n - z.1.1 ≠ 0 := by omega
          simp [sub_self, zero_pow hsub_pos]
      rw [hd0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
