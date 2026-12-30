import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.Kernel
import Mathlib.Tactic

/-!
# Section IV: Sharpened Shared-`τ` Bound via Induced 4-PIR Subcode (Theorem 4)

Formalizes Theorem 4 (`thm:shared-tau`):
In any (possibly non-systematic) binary `5`-server PIR code normalized as `C : NormalizedPirCode s r 5`,
each bit `i` has four nonempty disjoint parity parts `T_{i,0}, ..., T_{i,3}` and a fifth recovery
`(S_{i,4}, T_{i,4})`, with `τ_i := ∑ α : Fin 4, indVec (T_{i,α})`.
Fixing `τ` with `I_τ := {i | τ_i = τ}` nonempty, `W := supp (P * τ)`, and
`d₁ := finrank (span {a_i|_{Wᶜ} | i ∈ I_τ})`:
1. If `d₁ = 0`, then `I_τ.card ≤ r - (supp τ).card ≤ r - 4`.
2. If `d₁ ≥ 1`, then the submatrix `M_τ` of `P` on rows `Wᶜ` and columns `supp τ` admits a linear
   row-projection `B * M_τ` forming a binary `4`-server PIR generator matrix of dimension `d₁` and
   length `(supp τ).card`, whence
   `I_τ.card ≤ r - r_PIR(d₁, 4) ≤ r - ⌈√(2 d₁ + 1/4) + 1/2⌉₊ - 1 ≤ r - 3`.
In particular, `I_τ.card ≤ r - 3` unconditionally, so `τ_i` takes at least `⌈s / (r - 3)⌉`
distinct values whenever `r ≥ 4`.
-/

open Finset BigOperators
open scoped Classical

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-- Support of a binary vector `v : Fin m → ZMod 2`. -/
def vecSupp {m : ℕ} (v : Fin m → ZMod 2) : Finset (Fin m) :=
  Finset.univ.filter (fun j => v j ≠ 0)

/-- In a normalized 5-server PIR code, pick for each bit `i` an ordering of its 5 recoveries so
that the first 4 have nonempty parity parts `T`. -/
noncomputable def fourNonemptyOrder {s r : ℕ} (C : NormalizedPirCode s r 5) (i : Fin s) :
    Equiv.Perm (Fin 5) :=
  if h : ∃ a₀ : Fin 5, C.T i a₀ = ∅ then
    Equiv.swap (Classical.choose h) ⟨4, by omega⟩
  else
    Equiv.refl (Fin 5)

lemma fourNonemptyOrder_nonempty {s r : ℕ} (C : NormalizedPirCode s r 5) (i : Fin s)
    (a : Fin 4) : (C.T i (fourNonemptyOrder C i ⟨a.val, by omega⟩)).Nonempty := by
  unfold fourNonemptyOrder
  split_ifs with h
  · set a₀ := Classical.choose h
    have ha₀ : C.T i a₀ = ∅ := Classical.choose_spec h
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have heq := at_most_one_empty_T C i hemp ha₀
    have hsw : Equiv.swap a₀ (⟨4, by omega⟩ : Fin 5) ⟨a.val, by omega⟩ = a₀ := heq
    have hinj := (Equiv.swap a₀ (⟨4, by omega⟩ : Fin 5)).injective (hsw.trans (Equiv.swap_apply_right a₀ _).symm)
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  · push Not at h
    exact h _

/-- The 4-recovery parity sum `τ_i = ∑ α : Fin 4, indVec (T_{i,α})` for bit `i`. -/
noncomputable def tauVec {s r : ℕ} (C : NormalizedPirCode s r 5) (i : Fin s) : Fin r → ZMod 2 :=
  ∑ a : Fin 4, indVec (C.T i (fourNonemptyOrder C i ⟨a.val, by omega⟩))

lemma vecSupp_tauVec {s r : ℕ} (C : NormalizedPirCode s r 5) (i : Fin s) :
    vecSupp (tauVec C i) =
      Finset.univ.biUnion (fun a : Fin 4 => C.T i (fourNonemptyOrder C i ⟨a.val, by omega⟩)) := by
  ext j
  simp only [vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, tauVec,
    Finset.sum_apply, indVec]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    refine Finset.sum_eq_zero fun a _ => ?_
    simp [hall a]
  · rintro ⟨a₀, ha₀⟩
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro b _ hba
      have hne_ord : fourNonemptyOrder C i ⟨a₀.val, by omega⟩ ≠
          fourNonemptyOrder C i ⟨b.val, by omega⟩ :=
        (fourNonemptyOrder C i).injective.ne (fun h => hba (Fin.ext (by simpa using congrArg Fin.val h)).symm)
      have hnot : j ∉ C.T i (fourNonemptyOrder C i ⟨b.val, by omega⟩) :=
        Finset.disjoint_left.mp (C.hT_disj i hne_ord) ha₀
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ a₀) h

lemma four_le_card_vecSupp_tauVec {s r : ℕ} (C : NormalizedPirCode s r 5) (i : Fin s) :
    4 ≤ (vecSupp (tauVec C i)).card := by
  rw [vecSupp_tauVec, Finset.card_biUnion]
  · calc 4 = ∑ _a : Fin 4, 1 := by simp
      _ ≤ ∑ a : Fin 4, (C.T i (fourNonemptyOrder C i ⟨a.val, by omega⟩)).card :=
        Finset.sum_le_sum fun a _ => Finset.card_pos.mpr (fourNonemptyOrder_nonempty C i a)
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    exact C.hT_disj i ((fourNonemptyOrder C i).injective.ne
      (fun h => hab (Fin.ext (by simpa using congrArg Fin.val h))))

/-- Restriction of a vector `v : Fin s → ZMod 2` to a subset `U : Finset (Fin s)`. -/
def restrictVec {s : ℕ} (U : Finset (Fin s)) (v : Fin s → ZMod 2) : U → ZMod 2 :=
  fun x => v x.val

/-- Theorem 4 (`thm:shared-tau`): Sharpened shared-`τ` multiplicity bound via induced `4`-PIR subcode. -/
theorem theorem4_shared_tau {s r : ℕ} (C : NormalizedPirCode s r 5) (τ : Fin r → ZMod 2)
    (hne : (Finset.univ.filter (fun i : Fin s => tauVec C i = τ)).Nonempty) :
    let I_τ := Finset.univ.filter (fun i : Fin s => tauVec C i = τ)
    let W := vecSupp (C.P.mulVec τ)
    let d₁ := Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((fun i : Fin s => restrictVec Wᶜ (colVec C.A i)) '' (I_τ : Set (Fin s))))
    (d₁ = 0 → I_τ.card ≤ r - (vecSupp τ).card ∧ r - (vecSupp τ).card ≤ r - 4) ∧
    (1 ≤ d₁ →
      (∃ (B : Matrix (Fin d₁) ↥(Wᶜ) (ZMod 2)),
        let M_τ : Matrix ↥(Wᶜ) (vecSupp τ) (ZMod 2) := Matrix.of fun w j => C.P w.val j.val
        let e : Fin (vecSupp τ).card ≃ vecSupp τ := ((vecSupp τ).equivFinOfCardEq rfl).symm
        IsPirCode d₁ (vecSupp τ).card 4 (Matrix.of fun m c => (B * M_τ) m (e c))) ∧
      I_τ.card ≤ r - r_pir d₁ 4 ∧
      I_τ.card ≤ r - (Nat.ceil (Real.sqrt (2 * (d₁ : ℝ) + 1 / 4) + 1 / 2) + 1) ∧
      I_τ.card ≤ r - 3) ∧
    I_τ.card ≤ r - 3 := by
  intro I_τ W d₁
  -- Note `4 ≤ (vecSupp τ).card ≤ r`.
  rcases hne with ⟨i₀, hi₀⟩
  have hτ_eq0 : tauVec C i₀ = τ := (Finset.mem_filter.mp hi₀).2
  have h4_le : 4 ≤ (vecSupp τ).card := by
    rw [← hτ_eq0]; exact four_le_card_vecSupp_tauVec C i₀
  have hτ_le_r : (vecSupp τ).card ≤ r := by
    calc (vecSupp τ).card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := by simp
  -- Step 1: For every `i ∈ I_τ`, `W = ⋃_{a : Fin 4} S_{i, a}`, and `a_i|_W ∈ V_bar_W`.
  have hW_eq : ∀ i ∈ I_τ,
      W = Finset.univ.biUnion (fun a : Fin 4 => C.S i (fourNonemptyOrder C i ⟨a.val, by omega⟩)) := by
    intro i hi
    have hτi : tauVec C i = τ := (Finset.mem_filter.mp hi).2
    have hPτ : C.P.mulVec τ =
        ∑ a : Fin 4, indVec (C.S i (fourNonemptyOrder C i ⟨a.val, by omega⟩)) := by
      rw [← hτi, tauVec, Matrix.mulVec_sum]
      simp_rw [C.hrec]
      rw [Finset.sum_add_distrib]
      have h4a : ∑ _a : Fin 4, colVec C.A i = 0 := by
        ext ℓ
        simp only [Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Pi.zero_apply]
        have h4 : ((4 : ℕ) : ZMod 2) = 0 := by decide
        rw [h4, zero_mul]
      rw [h4a, zero_add]
    ext ℓ
    simp only [W, vecSupp, Finset.mem_filter, Finset.mem_univ, true_and, hPτ, Finset.sum_apply,
      indVec, Finset.mem_biUnion]
    constructor
    · intro hne_ℓ
      by_contra hall
      push Not at hall
      apply hne_ℓ
      refine Finset.sum_eq_zero fun a _ => by simp [hall a]
    · rintro ⟨a₀, ha₀⟩
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro b _ hba
        have hne_ord := (fourNonemptyOrder C i).injective.ne
          (show (⟨a₀.val, by omega⟩ : Fin 5) ≠ ⟨b.val, by omega⟩ from
            fun h => hba (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this.symm)))
        have hnot := Finset.disjoint_left.mp (C.hS_disj i hne_ord) ha₀
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ a₀) h
  -- Subspace `V_bar_W ≤ (W → ZMod 2)` = image of `{t | supp t ⊆ (vecSupp τ)ᶜ}` under `t ↦ (P * t)|_W`.
  let restW : (Fin s → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
    { toFun := restrictVec W
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let restWc : (Fin s → ZMod 2) →ₗ[ZMod 2] (↥(Wᶜ) → ZMod 2) :=
    { toFun := restrictVec Wᶜ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let embedBar : (↥((vecSupp τ)ᶜ) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
    { toFun := fun v j => if h : j ∈ (vecSupp τ)ᶜ then v ⟨j, h⟩ else 0
      map_add' := fun v₁ v₂ => by
        ext j; by_cases h : j ∈ (vecSupp τ)ᶜ <;> simp only [Pi.add_apply, h, ↓reduceDIte, add_zero]
      map_smul' := fun c v => by
        ext j; by_cases h : j ∈ (vecSupp τ)ᶜ <;> simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, h, ↓reduceDIte, mul_zero] }
  let mapBarW : (↥((vecSupp τ)ᶜ) → ZMod 2) →ₗ[ZMod 2] (W → ZMod 2) :=
    restW.comp (C.P.mulVecLin.comp embedBar)
  let V_bar_W : Submodule (ZMod 2) (W → ZMod 2) := LinearMap.range mapBarW
  have hdim_Vbar : Module.finrank (ZMod 2) V_bar_W ≤ r - (vecSupp τ).card := by
    have h1 := LinearMap.finrank_range_le mapBarW
    rw [Module.finrank_pi, Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at h1
    exact h1
  -- For every `i ∈ I_τ`, `restW (colVec C.A i) ∈ V_bar_W`.
  have hai_in_Vbar : ∀ i ∈ I_τ, restW (colVec C.A i) ∈ V_bar_W := by
    intro i hi
    have hτi : tauVec C i = τ := (Finset.mem_filter.mp hi).2
    let idx5 := fourNonemptyOrder C i ⟨4, by omega⟩
    let t5 := indVec (C.T i idx5)
    -- `T i idx5 ⊆ (vecSupp τ)ᶜ` and `S i idx5` is disjoint from `W`.
    have hT5_sub : C.T i idx5 ⊆ (vecSupp τ)ᶜ := by
      intro j hj
      rw [Finset.mem_compl, ← hτi, vecSupp_tauVec, Finset.mem_biUnion]
      push Not
      intro a _
      have hne_ord := (fourNonemptyOrder C i).injective.ne
        (show (⟨a.val, by omega⟩ : Fin 5) ≠ ⟨4, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)
      exact Finset.disjoint_left.mp (C.hT_disj i hne_ord.symm) hj
    have hS5_disj : Disjoint (C.S i idx5) W := by
      rw [hW_eq i hi, Finset.disjoint_biUnion_right]
      intro a _
      have hne_ord := (fourNonemptyOrder C i).injective.ne
        (show (⟨4, by omega⟩ : Fin 5) ≠ ⟨a.val, by omega⟩ by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)
      exact C.hS_disj i hne_ord
    refine ⟨fun j => t5 j.val, ?_⟩
    have hembed : embedBar (fun j => t5 j.val) = t5 := by
      ext j
      by_cases hj : j ∈ (vecSupp τ)ᶜ
      · simp only [embedBar, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte]
      · simp only [embedBar, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte, t5, indVec]
        have hnot : j ∉ C.T i idx5 := fun hmem => hj (hT5_sub hmem)
        simp [hnot]
    ext ⟨ℓ, hℓW⟩
    change (C.P.mulVec (embedBar (fun j => t5 j.val))) ℓ = colVec C.A i ℓ
    rw [hembed]
    have hrec5 := congrFun (C.hrec i idx5) ℓ
    have hnotS : ℓ ∉ C.S i idx5 := Finset.disjoint_right.mp hS5_disj hℓW
    simp only [t5, Pi.add_apply, indVec, hnotS, ↓reduceIte, add_zero] at hrec5 ⊢
    exact hrec5
  -- Linear independence of `{colVec C.A i | i ∈ I_τ}` gives `I_τ.card ≤ d₁ + finrank V_bar_W`.
  let U_Wc : Submodule (ZMod 2) (↥(Wᶜ) → ZMod 2) :=
    Submodule.span (ZMod 2) ((fun i : Fin s => restrictVec Wᶜ (colVec C.A i)) '' (I_τ : Set (Fin s)))
  have hI_le_sum : I_τ.card ≤ d₁ + Module.finrank (ZMod 2) V_bar_W := by
    let spanA : Submodule (ZMod 2) (Fin s → ZMod 2) :=
      Submodule.span (ZMod 2) ((fun i : Fin s => colVec C.A i) '' (I_τ : Set (Fin s)))
    have hA_li : LinearIndependent (ZMod 2) (fun i : Fin s => colVec C.A i) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmul : C.A.mulVec c = 0 := by
        ext ℓ
        have h := congrFun hc ℓ
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colVec, Pi.zero_apply] at h
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
        rw [← h]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hc0 := congrArg C.A⁻¹.mulVec hmul
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C.A C.hA, Matrix.one_mulVec,
          Matrix.mulVec_zero] at hc0
      intro i; exact congrFun hc0 i
    have hspanA_dim : Module.finrank (ZMod 2) spanA = I_τ.card := by
      have hli_sub : LinearIndependent (ZMod 2) (fun i : I_τ => colVec C.A i.val) :=
        hA_li.comp Subtype.val Subtype.val_injective
      have hrange_eq : Set.range (fun i : I_τ => colVec C.A i.val) =
          (fun i : Fin s => colVec C.A i) '' (I_τ : Set (Fin s)) := by
        ext v; simp
      rw [show spanA = Submodule.span (ZMod 2) (Set.range (fun i : I_τ => colVec C.A i.val)) by
        simp [spanA, hrange_eq]]
      rw [finrank_span_eq_card hli_sub, Fintype.card_coe]
    -- Map `spanA →ₗ U_Wc × V_bar_W` via `v ↦ (restWc v, restW v)` is injective!
    let prodMap : (Fin s → ZMod 2) →ₗ[ZMod 2] (↥(Wᶜ) → ZMod 2) × (W → ZMod 2) :=
      restWc.prod restW
    have hprod_inj : Function.Injective prodMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      ext ℓ
      by_cases hℓ : ℓ ∈ W
      · exact congrFun (Prod.mk.inj hv).2 ⟨ℓ, hℓ⟩
      · exact congrFun (Prod.mk.inj hv).1 ⟨ℓ, Finset.mem_compl.mpr hℓ⟩
    have hmaps_into : Submodule.map prodMap spanA ≤ U_Wc.prod V_bar_W := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨?_, hai_in_Vbar i hi⟩
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    have h1 : Module.finrank (ZMod 2) spanA = Module.finrank (ZMod 2) (Submodule.map prodMap spanA) :=
      (LinearEquiv.ofInjective (prodMap.domRestrict spanA) (fun a b h =>
        Subtype.ext (hprod_inj h))).finrank_eq.trans (by
          have hrange_eq : LinearMap.range (prodMap.domRestrict spanA) = Submodule.map prodMap spanA := by
            ext x; simp [Submodule.mem_map]
          rw [hrange_eq])
    have h2 : Module.finrank (ZMod 2) (Submodule.map prodMap spanA) ≤
        Module.finrank (ZMod 2) (U_Wc.prod V_bar_W) := Submodule.finrank_mono hmaps_into
    have h3 : Module.finrank (ZMod 2) (U_Wc.prod V_bar_W) =
        d₁ + Module.finrank (ZMod 2) V_bar_W := by
      have heq : (U_Wc.prod V_bar_W) ≃ₗ[ZMod 2] (U_Wc × V_bar_W) :=
        { toFun := fun ⟨⟨x, y⟩, hx, hy⟩ => (⟨x, hx⟩, ⟨y, hy⟩)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ => ⟨(x, y), hx, hy⟩
          left_inv := fun ⟨⟨_, _⟩, _, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
      rw [heq.finrank_eq, Module.finrank_prod]
    omega
  -- Part 1: `d₁ = 0`.
  have hpart1 : d₁ = 0 → I_τ.card ≤ r - (vecSupp τ).card ∧ r - (vecSupp τ).card ≤ r - 4 := by
    intro hd0
    refine ⟨by omega, by omega⟩
  -- Part 2: `1 ≤ d₁`.
  have hpart2 : 1 ≤ d₁ →
      (∃ (B : Matrix (Fin d₁) ↥(Wᶜ) (ZMod 2)),
        let M_τ : Matrix ↥(Wᶜ) (vecSupp τ) (ZMod 2) := Matrix.of fun w j => C.P w.val j.val
        let e : Fin (vecSupp τ).card ≃ vecSupp τ := ((vecSupp τ).equivFinOfCardEq rfl).symm
        IsPirCode d₁ (vecSupp τ).card 4 (Matrix.of fun m c => (B * M_τ) m (e c))) ∧
      I_τ.card ≤ r - r_pir d₁ 4 ∧
      I_τ.card ≤ r - (Nat.ceil (Real.sqrt (2 * (d₁ : ℝ) + 1 / 4) + 1 / 2) + 1) ∧
      I_τ.card ≤ r - 3 := by
    intro hd1
    -- Extract a subset `J ⊆ I_τ` of cardinality `d₁` whose restrictions `a_i|_{Wᶜ}` are linearly independent.
    obtain ⟨Bset, hBsub, hBspan, hBli⟩ :=
      exists_linearIndependent (ZMod 2) ((fun i : Fin s => restrictVec Wᶜ (colVec C.A i)) '' (I_τ : Set (Fin s)))
    have hB_card : Fintype.card Bset = d₁ := by
      have hspan_eq : Submodule.span (ZMod 2) Bset = U_Wc := hBspan
      let bas : Module.Basis Bset (ZMod 2) U_Wc :=
        Module.Basis.mk (v := fun x : Bset => (⟨x.val, Submodule.subset_span (hBsub x.property)⟩ : U_Wc))
          (by
            have h1 := hBli
            rw [Fintype.linearIndependent_iff] at h1 ⊢
            intro c hc
            apply h1 c
            simpa using congrArg Subtype.val hc)
          (by
            rintro ⟨v, hv⟩ _
            rw [← hspan_eq] at hv
            rw [Finsupp.mem_span_iff_linearCombination] at hv
            rcases hv with ⟨c, hc⟩
            rw [Finsupp.mem_span_range_iff_exists_finsupp]
            refine ⟨c, Subtype.ext ?_⟩
            rw [Finsupp.sum, Submodule.coe_sum]
            rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
            simpa using hc)
      rw [← Module.finrank_eq_card_basis bas]
    let eB : Fin d₁ ≃ Bset := (Fintype.equivFinOfCardEq hB_card).symm
    -- For each `m : Fin d₁`, pick `idx m ∈ I_τ` with `restrictVec Wᶜ (colVec C.A (idx m)) = (eB m).val`.
    have hex_idx : ∀ m : Fin d₁, ∃ i ∈ I_τ, restrictVec Wᶜ (colVec C.A i) = (eB m).val := fun m =>
      hBsub (eB m).property
    choose idx hidx_mem hidx_eq using hex_idx
    -- Linearly independent family `v : Fin d₁ → (Wᶜ → ZMod 2)` given by `v m = (eB m).val`.
    let v : Fin d₁ → (↥(Wᶜ) → ZMod 2) := fun m => (eB m).val
    have hv_li : LinearIndependent (ZMod 2) v := hBli.comp eB eB.injective
    -- Extend `v` to a basis of `Wᶜ → ZMod 2` and define the linear projection `proj : (Wᶜ → ZMod 2) →ₗ (Fin d₁ → ZMod 2)`.
    have hproj_exists : ∃ proj : (↥(Wᶜ) → ZMod 2) →ₗ[ZMod 2] (Fin d₁ → ZMod 2),
        ∀ m : Fin d₁, proj (v m) = Pi.single m 1 := by
      let bU : Module.Basis (Fin d₁) (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) :=
        Module.Basis.span hv_li
      let fU : Submodule.span (ZMod 2) (Set.range v) →ₗ[ZMod 2] (Fin d₁ → ZMod 2) :=
        bU.constr (ZMod 2) (fun m => Pi.single m 1)
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span (ZMod 2) (Set.range v))
      let proj : (↥(Wᶜ) → ZMod 2) →ₗ[ZMod 2] (Fin d₁ → ZMod 2) :=
        fU.comp (Submodule.linearProjOfIsCompl _ _ hQ)
      refine ⟨proj, fun m => ?_⟩
      have hmem : v m ∈ Submodule.span (ZMod 2) (Set.range v) := Submodule.subset_span ⟨m, rfl⟩
      have hproj_id : Submodule.linearProjOfIsCompl _ _ hQ (v m) = ⟨v m, hmem⟩ :=
        Submodule.linearProjOfIsCompl_apply_left hQ ⟨v m, hmem⟩
      change fU (Submodule.linearProjOfIsCompl _ _ hQ (v m)) = Pi.single m 1
      rw [hproj_id]
      have hbm : bU m = ⟨v m, hmem⟩ := by simp [bU, Module.Basis.span_apply]
      rw [← hbm, Module.Basis.constr_basis]
    rcases hproj_exists with ⟨proj, hproj⟩
    -- Matrix representation `B : Matrix (Fin d₁) ↥(Wᶜ) (ZMod 2)` of `proj`.
    let B : Matrix (Fin d₁) ↥(Wᶜ) (ZMod 2) := Matrix.of fun m w => proj (Pi.single w 1) m
    have hB_mulVec : ∀ x : ↥(Wᶜ) → ZMod 2, B.mulVec x = proj x := by
      intro x
      have hx : x = ∑ w : ↥(Wᶜ), x w • Pi.single w (1 : ZMod 2) := by
        ext w'; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      ext m
      simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Finset.sum_apply, map_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun w _ => mul_comm _ _
    let M_τ : Matrix ↥(Wᶜ) (vecSupp τ) (ZMod 2) := Matrix.of fun w j => C.P w.val j.val
    let e : Fin (vecSupp τ).card ≃ vecSupp τ := ((vecSupp τ).equivFinOfCardEq rfl).symm
    let G4 : Matrix (Fin d₁) (Fin (vecSupp τ).card) (ZMod 2) :=
      Matrix.of fun m c => (B * M_τ) m (e c)
    have hG4 : IsPirCode d₁ (vecSupp τ).card 4 G4 := by
      intro m
      let i := idx m
      have hi : i ∈ I_τ := hidx_mem m
      have hτi : tauVec C i = τ := (Finset.mem_filter.mp hi).2
      let R4 : Fin 4 → Finset (Fin (vecSupp τ).card) := fun a =>
        Finset.univ.filter fun c => (e c).val ∈ C.T i (fourNonemptyOrder C i ⟨a.val, by omega⟩)
      refine ⟨R4, ?_, ?_⟩
      · intro a b hab
        rw [Finset.disjoint_left]
        intro c hc1 hc2
        simp only [R4, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        have hne_ord := (fourNonemptyOrder C i).injective.ne
          (show (⟨a.val, by omega⟩ : Fin 5) ≠ ⟨b.val, by omega⟩ from
            fun h => hab (Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this)))
        exact Finset.disjoint_left.mp (C.hT_disj i hne_ord) hc1 hc2
      · intro a
        let idx_a := fourNonemptyOrder C i ⟨a.val, by omega⟩
        -- Columns of `G4` in `R4 a` sum to `proj (restrictVec Wᶜ (P * indVec (T i idx_a)))`.
        have hsum_col : ∑ c ∈ R4 a, colVec G4 c =
            proj (restrictVec Wᶜ (C.P.mulVec (indVec (C.T i idx_a)))) := by
          rw [← hB_mulVec]
          ext m'
          simp only [Finset.sum_apply, colVec, G4, Matrix.of_apply, Matrix.mul_apply, M_τ,
            Matrix.mulVec, dotProduct, restrictVec]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          -- Show `∑ c ∈ R4 a, C.P w.val (e c).val = ∑ j : Fin r, C.P w.val j * indVec (C.T i idx_a) j`.
          have hT_sub : C.T i idx_a ⊆ vecSupp τ := by
            rw [← hτi, vecSupp_tauVec]
            intro j hj
            exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hj⟩
          calc ∑ c ∈ R4 a, C.P w.val (e c).val
              = ∑ j ∈ C.T i idx_a, C.P w.val j := by
                refine Finset.sum_bij (fun c _ => (e c).val) ?_ ?_ ?_ ?_
                · intro c hc; exact (Finset.mem_filter.mp hc).2
                · intro c₁ _ c₂ _ h; exact e.injective (Subtype.ext h)
                · intro j hj
                  refine ⟨e.symm ⟨j, hT_sub hj⟩, ?_, by simp⟩
                  simp only [R4, Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa using hj
                · intro _ _; rfl
            _ = ∑ j : Fin r, if j ∈ C.T i idx_a then C.P w.val j else 0 := by
                rw [Finset.sum_ite_mem, Finset.univ_inter]
            _ = ∑ j : Fin r, C.P w.val j * indVec (C.T i idx_a) j :=
                Finset.sum_congr rfl fun j _ => by simp [indVec]
        rw [hsum_col, C.hrec i idx_a]
        -- Since `S i idx_a ⊆ W`, `restrictVec Wᶜ (indVec (S i idx_a)) = 0`.
        have hS_sub_W : C.S i idx_a ⊆ W := by
          rw [hW_eq i hi]
          intro ℓ hℓ
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hℓ⟩
        have hrest_eq : restrictVec Wᶜ (colVec C.A i + indVec (C.S i idx_a)) = v m := by
          ext ⟨ℓ, hℓWc⟩
          have hnotS : ℓ ∉ C.S i idx_a := fun hmem => (Finset.mem_compl.mp hℓWc) (hS_sub_W hmem)
          change colVec C.A i ℓ + indVec (C.S i idx_a) ℓ = (v m) ⟨ℓ, hℓWc⟩
          simp only [indVec, hnotS, ↓reduceIte, add_zero]
          exact congrFun (hidx_eq m) ⟨ℓ, hℓWc⟩
        rw [hrest_eq, hproj m]
    -- Deduce `d₁ + r_pir d₁ 4 ≤ (vecSupp τ).card` and the chain of inequalities.
    have hN_le : N_pir d₁ 4 ≤ (vecSupp τ).card := N_pir_le_of_pirCode G4 hG4
    have hd_le_N : d₁ ≤ N_pir d₁ 4 := s_le_N_pir (by omega)
    have hr4_le : d₁ + r_pir d₁ 4 ≤ (vecSupp τ).card := by unfold r_pir; omega
    have hr4_bounds := r_pir_four_lower hd1
    refine ⟨⟨B, hG4⟩, by omega, by omega, by omega⟩
  -- Combine Parts 1 and 2 for unconditional `I_τ.card ≤ r - 3`.
  refine ⟨hpart1, hpart2, ?_⟩
  by_cases hd0 : d₁ = 0
  · have := hpart1 hd0; omega
  · have := hpart2 (by omega); omega

/-- Corollary of Theorem 4: whenever `r ≥ 4`, the vectors `τ_i` take at least `⌈s / (r - 3)⌉`
(i.e. `(s + (r - 3) - 1) / (r - 3)`) distinct values. -/
theorem theorem4_distinct_tau_lower {s r : ℕ} (hr : 4 ≤ r) (C : NormalizedPirCode s r 5) :
    (s + (r - 3) - 1) / (r - 3) ≤ ((Finset.univ : Finset (Fin s)).image (tauVec C)).card := by
  let img := (Finset.univ : Finset (Fin s)).image (tauVec C)
  have hpart : s = ∑ τ ∈ img, (Finset.univ.filter (fun i : Fin s => tauVec C i = τ)).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := tauVec C) (s := Finset.univ) (t := img)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))
    simpa [Fintype.card_fin] using h1
  have hle : s ≤ img.card * (r - 3) := by
    rw [hpart]
    calc ∑ τ ∈ img, (Finset.univ.filter (fun i : Fin s => tauVec C i = τ)).card
        ≤ ∑ _τ ∈ img, (r - 3) := by
          refine Finset.sum_le_sum fun τ hτ => ?_
          rcases Finset.mem_image.mp hτ with ⟨i, _, hi⟩
          have hne : (Finset.univ.filter (fun j : Fin s => tauVec C j = τ)).Nonempty :=
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          exact (theorem4_shared_tau C τ hne).2.2
      _ = img.card * (r - 3) := by simp
  have hpos : 0 < r - 3 := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hpos]
  change s + (r - 3) - 1 ≤ (r - 3) * img.card + (r - 3 - 1)
  rw [mul_comm (r - 3) img.card]
  omega

end InfoTheory.PaperProofs.LiftedAffinePirCodes
