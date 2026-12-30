import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.GroupMoments

/-!
# Symplectic Quotient Isomorphism, Distance Lifting, Theorem 1(4), and Corollary 1

Formalizes the symplectic quotient isomorphism `D / S ≃ₗ[ZMod 2] PauliVec k` for any binary
`[[n, k]]` stabilizer code `S ≤ sympDual S`, the lifted stabilizer code `π⁻¹(T)` for an outer
isotropic subspace `T : OuterStab k k'`, the exact distance-lifting identity (`eq:dist-lift-stab`),
and the full stabilizer-code instantiations of Theorem 1(4) (`thm:stab-gf` Part 4) and
Corollary 1 (`cor:singleton-rains`).
-/

open scoped BigOperators Classical
open Real Finset

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

/-! ### Part 1: Induced symplectic form on `PauliCoset S = D / S` -/

/-- Well-definedness of `symp` on `PauliCoset S = (sympDual S) ⧸ stabInDual S`. -/
private lemma symp_quot_well_defined {n : ℕ} (S : PauliSubspace n) (_hiso : S ≤ sympDual S)
    {x₁ x₂ y₁ y₂ : sympDual S}
    (hx : x₁ - x₂ ∈ stabInDual S) (hy : y₁ - y₂ ∈ stabInDual S) :
    symp x₁.1 y₁.1 = symp x₂.1 y₂.1 := by
  have hxS : x₁.1 - x₂.1 ∈ S := hx
  have hyS : y₁.1 - y₂.1 ∈ S := hy
  have h1 : symp (x₁.1 - x₂.1) y₁.1 = 0 := mem_sympDual_iff.mp y₁.2 _ hxS
  have h2 : symp x₂.1 (y₁.1 - y₂.1) = 0 := by
    rw [symp_comm]
    exact mem_sympDual_iff.mp x₂.2 _ hyS
  have hx_eq : x₁.1 = (x₁.1 - x₂.1) + x₂.1 := by abel
  have hy_eq : y₁.1 = (y₁.1 - y₂.1) + y₂.1 := by abel
  calc symp x₁.1 y₁.1
      = symp ((x₁.1 - x₂.1) + x₂.1) y₁.1 := by rw [← hx_eq]
    _ = symp (x₁.1 - x₂.1) y₁.1 + symp x₂.1 y₁.1 := symp_add_left _ _ _
    _ = symp x₂.1 y₁.1 := by rw [h1, zero_add]
    _ = symp x₂.1 ((y₁.1 - y₂.1) + y₂.1) := by rw [← hy_eq]
    _ = symp x₂.1 (y₁.1 - y₂.1) + symp x₂.1 y₂.1 := symp_add_right _ _ _
    _ = symp x₂.1 y₂.1 := by rw [h2, zero_add]

/-- Induced nondegenerate symplectic form on `PauliCoset S = D / S`. -/
noncomputable def quotSymp {n : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (C₁ C₂ : PauliCoset S) : ZMod 2 :=
  Quotient.liftOn₂ C₁ C₂ (fun x y : sympDual S => symp x.1 y.1) (by
    intro x₁ y₁ x₂ y₂ hx hy
    have hx' : x₁ - x₂ ∈ stabInDual S := (Submodule.quotientRel_def (stabInDual S)).mp hx
    have hy' : y₁ - y₂ ∈ stabInDual S := (Submodule.quotientRel_def (stabInDual S)).mp hy
    exact symp_quot_well_defined S hiso hx' hy')

lemma quotSymp_mk {n : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S) (x y : sympDual S) :
    quotSymp S hiso (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = symp x.1 y.1 := rfl

/-- A symplectic linear isomorphism `D / S ≃ₗ[ZMod 2] PauliVec k` preserving the induced
symplectic form. -/
structure SympQuotEquiv {n : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S) (k : ℕ) where
  equiv : PauliCoset S ≃ₗ[ZMod 2] PauliVec k
  map_symp : ∀ C₁ C₂ : PauliCoset S, symp (equiv C₁) (equiv C₂) = quotSymp S hiso C₁ C₂

lemma SympQuotEquiv.map_symp_mk {n k : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (x y : sympDual S) :
    symp (e.equiv (Submodule.Quotient.mk x)) (e.equiv (Submodule.Quotient.mk y)) = symp x.1 y.1 := by
  rw [e.map_symp, quotSymp_mk]

/-! ### Part 2: Hyperbolic-pair basis and existence of `SympQuotEquiv` -/

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

/-- Every nondegenerate symplectic subspace `W ≤ PauliVec n` of dimension `d` has a symplectic
basis of `r` mutually orthogonal hyperbolic pairs `(u_i, v_i)` with `2 * r = d`. -/
private lemma exists_symp_basis_subspace {n : ℕ} :
    ∀ (d : ℕ) (W : PauliSubspace n),
      Module.finrank (ZMod 2) W = d →
      (∀ w ∈ W, (∀ w' ∈ W, symp w w' = 0) → w = 0) →
      ∃ (r : ℕ) (u v : Fin r → PauliVec n),
        2 * r = d ∧
        (∀ i, u i ∈ W ∧ v i ∈ W) ∧
        (∀ i j, symp (u i) (u j) = 0) ∧
        (∀ i j, symp (v i) (v j) = 0) ∧
        (∀ i j, symp (u i) (v j) = if i = j then 1 else 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W hdim hnd
    by_cases hd0 : d = 0
    · refine ⟨0, Fin.elim0, Fin.elim0, by omega, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    · have hne_bot : W ≠ ⊥ := fun h => hd0 (by rw [← hdim, h, finrank_bot])
      obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      have hex_y : ∃ y ∈ W, symp x y ≠ 0 := by
        by_contra hall; push Not at hall; exact hx0 (hnd x hxW hall)
      obtain ⟨y, hyW, hxy_ne⟩ := hex_y
      have hxy1 : symp x y = 1 := by
        rcases zmod2_eq_zero_or_one (symp x y) with h | h
        · exact absurd h hxy_ne
        · exact h
      let H : PauliSubspace n := Submodule.span (ZMod 2) {x, y}
      let W' : PauliSubspace n := W ⊓ sympDual H
      have hW'_mem : ∀ w, w ∈ W' ↔ w ∈ W ∧ symp x w = 0 ∧ symp y w = 0 := by
        intro w
        simp only [W', Submodule.mem_inf, mem_sympDual_iff, H]
        constructor
        · rintro ⟨hwW, hwH⟩
          exact ⟨hwW, hwH x (Submodule.subset_span (by simp)),
            hwH y (Submodule.subset_span (by simp))⟩
        · rintro ⟨hwW, hxw, hyw⟩
          refine ⟨hwW, fun u hu => ?_⟩
          induction hu using Submodule.span_induction with
          | mem z hz =>
            rcases hz with rfl | rfl
            · exact hxw
            · exact hyw
          | zero => simp [symp, symp1]
          | add a b _ _ ha hb => rw [symp_add_left, ha, hb, add_zero]
          | smul c a _ ha => rw [symp_smul_left, ha, mul_zero]
      have hH_le_W : H ≤ W := Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)
      have hH_inf : H ⊓ W' = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hw.1
        have hwW' := (hW'_mem _).mp hw.2
        have h1 : symp x (a • x + b • y) = b := by
          rw [symp_add_right, symp_comm x (a • x), symp_smul_left, symp_self, mul_zero, zero_add,
            symp_comm x (b • y), symp_smul_left, symp_comm, hxy1, mul_one]
        have h2 : symp y (a • x + b • y) = a := by
          rw [symp_add_right, symp_comm y (a • x), symp_smul_left, hxy1, mul_one,
            symp_comm y (b • y), symp_smul_left, symp_self, mul_zero, add_zero]
        have hb0 : b = 0 := by rw [← h1]; exact hwW'.2.1
        have ha0 : a = 0 := by rw [← h2]; exact hwW'.2.2
        simp [ha0, hb0]
      have hH_sup : H ⊔ W' = W := by
        apply le_antisymm
        · exact sup_le hH_le_W inf_le_left
        · intro w hwW
          let h : PauliVec n := symp y w • x + symp x w • y
          have hhH : h ∈ H := Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          have hw'_mem : w - h ∈ W' := by
            rw [hW'_mem]
            refine ⟨W.sub_mem hwW (hH_le_W hhH), ?_, ?_⟩
            · have hsub : w - h = w + h := by
                ext j <;> simp [CharTwo.sub_eq_add]
              rw [hsub, symp_add_right]
              have : symp x h = symp x w := by
                dsimp only [h]
                rw [symp_add_right, symp_comm x (_ • x), symp_smul_left, symp_self, mul_zero,
                  zero_add, symp_comm x (_ • y), symp_smul_left, symp_comm y x, hxy1, mul_one]
              rw [this]; exact CharTwo.add_self_eq_zero _
            · have hsub : w - h = w + h := by
                ext j <;> simp [CharTwo.sub_eq_add]
              rw [hsub, symp_add_right]
              have : symp y h = symp y w := by
                dsimp only [h]
                rw [symp_add_right, symp_comm y (_ • x), symp_smul_left, hxy1, mul_one,
                  symp_comm y (_ • y), symp_smul_left, symp_self, mul_zero, add_zero]
              rw [this]; exact CharTwo.add_self_eq_zero _
          have hw_eq : w = h + (w - h) := by abel
          rw [hw_eq]
          exact Submodule.add_mem_sup hhH hw'_mem
      have hH_dim : Module.finrank (ZMod 2) H = 2 := by
        have hli : LinearIndependent (ZMod 2) ![x, y] := by
          rw [linearIndependent_fin2]
          refine ⟨fun hy0 => ?_, fun c hcx => ?_⟩
          · change y = 0 at hy0
            rw [hy0] at hxy1; simp [symp, symp1] at hxy1
          · change c • y = x at hcx
            have h1 : symp x (c • y) = c := by
              rw [symp_comm, symp_smul_left, symp_comm, hxy1, mul_one]
            have h0 : symp x (c • y) = 0 := by rw [hcx, symp_self]
            have hc0 : c = 0 := by rw [← h1, h0]
            rw [hc0, zero_smul] at hcx
            exact hx0 hcx.symm
        have hspan : Submodule.span (ZMod 2) (Set.range ![x, y]) = H := by
          dsimp only [H]
          congr 1; ext z; simp; tauto
        rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
      have hW'_dim : Module.finrank (ZMod 2) W' = d - 2 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq H W'
        rw [hH_sup, hH_inf, hdim, hH_dim, finrank_bot, add_zero] at h
        omega
      have hW'_nd : ∀ w ∈ W', (∀ w' ∈ W', symp w w' = 0) → w = 0 := by
        intro w hwW' horth
        apply hnd w hwW'.1
        intro z hzW
        rw [← hH_sup] at hzW
        obtain ⟨h, hhH, w', hw'W', rfl⟩ := Submodule.mem_sup.mp hzW
        rw [symp_add_right]
        have h1 : symp w h = 0 := by
          rw [symp_comm]
          exact mem_sympDual_iff.mp hwW'.2 h hhH
        rw [h1, horth w' hw'W', add_zero]
      have hd_ge2 : 2 ≤ d := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq H W'
        rw [hH_sup, hH_inf, hdim, hH_dim, finrank_bot, add_zero] at h
        omega
      obtain ⟨r', u', v', hr', huvW', huu', hvv', huv'⟩ := ih (d - 2) (by omega) W' hW'_dim hW'_nd
      refine ⟨r' + 1, Fin.cons x u', Fin.cons y v', by omega, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ⟨hxW, hyW⟩ (fun j => ⟨(huvW' j).1.1, (huvW' j).2.1⟩) i
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (symp_self x) (fun j' => ((hW'_mem _).mp (huvW' j').1).2.1) j
        · refine Fin.cases (by rw [symp_comm]; exact ((hW'_mem _).mp (huvW' i').1).2.1)
            (fun j' => huu' i' j') j
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (symp_self y) (fun j' => ((hW'_mem _).mp (huvW' j').2).2.2) j
        · refine Fin.cases (by rw [symp_comm]; exact ((hW'_mem _).mp (huvW' i').2).2.2)
            (fun j' => hvv' i' j') j
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (by simp [hxy1]) (fun j' => by
            simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
            exact ((hW'_mem _).mp (huvW' j').2).2.1) j
        · refine Fin.cases (by
            simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
            rw [symp_comm]; exact ((hW'_mem _).mp (huvW' i').1).2.2)
            (fun j' => by
              simp only [Fin.cons_succ, Fin.succ_inj]
              exact huv' i' j') j

/-- Every binary `[[n, k]]` stabilizer code `S ≤ sympDual S` (`finrank S = n - k`, `k ≤ n`)
admits a symplectic linear isomorphism `D / S ≃ₗ[ZMod 2] PauliVec k`. -/
theorem exists_sympQuotEquiv {n k : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n) :
    Nonempty (SympQuotEquiv S hiso k) := by
  let D := sympDual S
  let S' : Submodule (ZMod 2) D := stabInDual S
  obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl S'
  let W : PauliSubspace n := W'.map D.subtype
  have hW_le_D : W ≤ D := by
    rintro _ ⟨x, _, rfl⟩; exact x.2
  have hSW_inf : S ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxS, ⟨y, hyW', rfl⟩⟩
    have hyS' : y ∈ S' := hxS
    have hybot : y ∈ S' ⊓ W' := ⟨hyS', hyW'⟩
    rw [hcompl.inf_eq_bot] at hybot
    have hy0 : y = 0 := (Submodule.mem_bot (ZMod 2)).mp hybot
    simp [hy0]
  have hSW_sup : S ⊔ W = D := by
    apply le_antisymm (sup_le hiso hW_le_D)
    intro x hxD
    have hmem : (⟨x, hxD⟩ : D) ∈ S' ⊔ W' := by rw [hcompl.sup_eq_top]; trivial
    obtain ⟨s, hsS', w, hwW', hsw⟩ := Submodule.mem_sup.mp hmem
    have hxeq : x = s.1 + w.1 := congrArg Subtype.val hsw.symm
    rw [hxeq]
    exact Submodule.add_mem_sup hsS' ⟨w, hwW', rfl⟩
  have hD_dim : Module.finrank (ZMod 2) D = n + k := by
    have h : Module.finrank (ZMod 2) D = 2 * n - Module.finrank (ZMod 2) S := sympDual_dim S
    rw [hdim] at h; omega
  have hW_dim : Module.finrank (ZMod 2) W = 2 * k := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq S W
    rw [hSW_sup, hSW_inf, hD_dim, hdim, finrank_bot, add_zero] at h
    omega
  have hW_nd : ∀ w ∈ W, (∀ w' ∈ W, symp w w' = 0) → w = 0 := by
    intro w hwW horth
    have hw_in_DD : w ∈ sympDual D := by
      rw [mem_sympDual_iff]
      intro z hzD
      rw [← hSW_sup] at hzD
      obtain ⟨s, hsS, w', hw'W, rfl⟩ := Submodule.mem_sup.mp hzD
      rw [symp_add_left]
      have h1 : symp s w = 0 := mem_sympDual_iff.mp (hW_le_D hwW) s hsS
      have h2 : symp w' w = 0 := by rw [symp_comm]; exact horth w' hw'W
      rw [h1, h2, add_zero]
    rw [show sympDual D = S from sympDual_sympDual S] at hw_in_DD
    have hwbot : w ∈ S ⊓ W := ⟨hw_in_DD, hwW⟩
    rw [hSW_inf] at hwbot
    exact (Submodule.mem_bot (ZMod 2)).mp hwbot
  obtain ⟨r, u, v, hr, huvW, huu, hvv, huv⟩ := exists_symp_basis_subspace (2 * k) W hW_dim hW_nd
  have hrk : r = k := by omega
  subst hrk
  -- Map `PauliVec r →ₗ[ZMod 2] PauliCoset S` via `a ↦ mk ⟨∑ i, (a i).1 • u i + (a i).2 • v i, _⟩`:
  let φ_vec : PauliVec r →ₗ[ZMod 2] PauliVec n :=
    { toFun := fun a => ∑ i : Fin r, ((a i).1 • u i + (a i).2 • v i)
      map_add' := fun a b => by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_smul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by abel
      map_smul' := fun c a => by
        simp only [RingHom.id_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
          Finset.smul_sum, smul_add, smul_smul, smul_eq_mul] }
  have hφ_memW : ∀ a : PauliVec r, φ_vec a ∈ W := fun a => by
    change ∑ i : Fin r, ((a i).1 • u i + (a i).2 • v i) ∈ W
    exact Submodule.sum_mem _ fun i _ =>
      W.add_mem (W.smul_mem _ (huvW i).1) (W.smul_mem _ (huvW i).2)
  have hφ_symp : ∀ a b : PauliVec r, symp (φ_vec a) (φ_vec b) = symp a b := by
    intro a b
    have hsum_left : ∀ (f : Fin r → PauliVec n) (y : PauliVec n),
        symp (∑ i : Fin r, f i) y = ∑ i : Fin r, symp (f i) y := by
      intro f y
      change sympForm n (∑ i : Fin r, f i) y = ∑ i : Fin r, sympForm n (f i) y
      rw [map_sum, LinearMap.sum_apply]
    have hsum_right : ∀ (x : PauliVec n) (f : Fin r → PauliVec n),
        symp x (∑ j : Fin r, f j) = ∑ j : Fin r, symp x (f j) := by
      intro x f
      change sympForm n x (∑ j : Fin r, f j) = ∑ j : Fin r, sympForm n x (f j)
      rw [map_sum]
    change symp (∑ i : Fin r, ((a i).1 • u i + (a i).2 • v i))
      (∑ j : Fin r, ((b j).1 • u j + (b j).2 • v j)) = ∑ i : Fin r, symp1 (a i) (b i)
    rw [hsum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_right]
    have hsmul_r : ∀ (c : ZMod 2) (x y : PauliVec n), symp x (c • y) = c * symp x y :=
      fun c x y => by rw [symp_comm, symp_smul_left, symp_comm]
    rw [Finset.sum_eq_single i]
    · rw [symp_add_left, symp_add_right, symp_add_right]
      simp only [symp_smul_left, hsmul_r, huu, hvv, huv, ↓reduceIte,
        mul_zero, mul_one, zero_add, add_zero]
      rw [symp_comm (v i) (u i), huv]
      simp [symp1]; ring
    · intro j _ hji
      rw [symp_add_left, symp_add_right, symp_add_right]
      simp only [symp_smul_left, hsmul_r, huu, hvv, huv, hji.symm, ↓reduceIte,
        mul_zero, add_zero]
      rw [symp_comm (v i) (u j), huv]; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  let φ : PauliVec r →ₗ[ZMod 2] PauliCoset S :=
    { toFun := fun a => Submodule.Quotient.mk ⟨φ_vec a, hW_le_D (hφ_memW a)⟩
      map_add' := fun a b => by
        rw [← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact map_add φ_vec a b
      map_smul' := fun c a => by
        rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact map_smul φ_vec c a }
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmemS : φ_vec a ∈ S := (Submodule.Quotient.mk_eq_zero (stabInDual S)).mp ha
    have hbot : φ_vec a ∈ S ⊓ W := ⟨hmemS, hφ_memW a⟩
    rw [hSW_inf] at hbot
    have hzero : φ_vec a = 0 := (Submodule.mem_bot (ZMod 2)).mp hbot
    have hnd_a : ∀ b : PauliVec r, sympForm r a b = 0 := by
      intro b
      rw [sympForm_apply, ← hφ_symp a b, hzero]
      simp [symp, symp1]
    exact (sympForm_nondegenerate r).1 a hnd_a
  have hcoset_dim : Module.finrank (ZMod 2) (PauliCoset S) = 2 * r := by
    have h := Submodule.finrank_quotient_add_finrank (stabInDual S)
    have hS'_dim : Module.finrank (ZMod 2) (stabInDual S) = n - r := by
      have hcard : Nat.card (stabInDual S) = Nat.card S := by
        refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hiso x.2⟩, x.2⟩,
          fun _ => rfl, fun _ => rfl⟩
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := stabInDual S),
        Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S), Nat.card_zmod] at hcard
      have heq := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard
      rw [heq, hdim]
    have hD_dim' : Module.finrank (ZMod 2) (sympDual S) = n + r := hD_dim
    change Module.finrank (ZMod 2) (PauliCoset S) + Module.finrank (ZMod 2) (stabInDual S) =
      Module.finrank (ZMod 2) (sympDual S) at h
    rw [hD_dim', hS'_dim] at h; omega
  have hφ_bij : Function.Bijective φ := by
    refine ⟨hφ_inj, ?_⟩
    exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_pauliVec, hcoset_dim]) |>.mp hφ_inj
  let e_inv : PauliVec r ≃ₗ[ZMod 2] PauliCoset S := LinearEquiv.ofBijective φ hφ_bij
  refine ⟨⟨e_inv.symm, fun C₁ C₂ => ?_⟩⟩
  obtain ⟨a₁, rfl⟩ := e_inv.surjective C₁
  obtain ⟨a₂, rfl⟩ := e_inv.surjective C₂
  simp only [LinearEquiv.symm_apply_apply]
  change symp a₁ a₂ = quotSymp S hiso (φ a₁) (φ a₂)
  change symp a₁ a₂ = symp (φ_vec a₁) (φ_vec a₂)
  exact (hφ_symp a₁ a₂).symm

/-! ### Part 3: Lifted stabilizer code `π⁻¹(T)` and distance lifting (`eq:dist-lift-stab`) -/

/-- Lifted stabilizer code `S̃ = π⁻¹(e⁻¹(T)) ≤ sympDual S` for an outer isotropic subspace
`T : OuterStab k k'`. -/
def liftedStab {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') : PauliSubspace n :=
  ((T.1.comap e.equiv.toLinearMap).comap (stabInDual S).mkQ).map (sympDual S).subtype

lemma mem_liftedStab_iff {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') (x : PauliVec n) :
    x ∈ liftedStab e T ↔ ∃ hx : x ∈ sympDual S, e.equiv (Submodule.Quotient.mk ⟨x, hx⟩) ∈ T.1 := by
  simp only [liftedStab, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mkQ_apply, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨⟨y, hyD⟩, hyT, rfl⟩
    exact ⟨hyD, hyT⟩
  · rintro ⟨hxD, hxT⟩
    exact ⟨⟨x, hxD⟩, hxT, rfl⟩

lemma le_liftedStab {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') :
    S ≤ liftedStab e T := by
  intro x hxS
  rw [mem_liftedStab_iff]
  refine ⟨hiso hxS, ?_⟩
  have h0 : (Submodule.Quotient.mk ⟨x, hiso hxS⟩ : PauliCoset S) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hxS
  rw [h0, map_zero]
  exact T.1.zero_mem

lemma liftedStab_le_dual {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') :
    liftedStab e T ≤ sympDual S := by
  intro x hx
  exact ((mem_liftedStab_iff e T x).mp hx).1

/-- Exact symplectic dual of the lifted stabilizer code: `S̃^⊥ = π⁻¹(e⁻¹(T^⊥))`. -/
lemma mem_sympDual_liftedStab_iff {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') (x : PauliVec n) :
    x ∈ sympDual (liftedStab e T) ↔
      ∃ hx : x ∈ sympDual S, e.equiv (Submodule.Quotient.mk ⟨x, hx⟩) ∈ sympDual T.1 := by
  constructor
  · intro hx
    have hxD : x ∈ sympDual S := by
      rw [mem_sympDual_iff]
      intro s hsS
      exact mem_sympDual_iff.mp hx s (le_liftedStab e T hsS)
    refine ⟨hxD, ?_⟩
    rw [mem_sympDual_iff]
    intro v hvT
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (stabInDual S) (e.equiv.symm v)
    have hyv : e.equiv (Submodule.Quotient.mk y) = v := by rw [hy, LinearEquiv.apply_symm_apply]
    have hy_lift : y.1 ∈ liftedStab e T := (mem_liftedStab_iff e T y.1).mpr ⟨y.2, hyv.symm ▸ hvT⟩
    rw [← hyv, e.map_symp_mk]
    exact mem_sympDual_iff.mp hx y.1 hy_lift
  · rintro ⟨hxD, hxT⟩
    rw [mem_sympDual_iff]
    intro y hy
    obtain ⟨hyD, hyT⟩ := (mem_liftedStab_iff e T y).mp hy
    rw [← e.map_symp_mk ⟨y, hyD⟩ ⟨x, hxD⟩]
    exact mem_sympDual_iff.mp hxT _ hyT

/-- The lifted stabilizer code `S̃ = π⁻¹(e⁻¹(T))` is isotropic. -/
theorem liftedStab_isotropic {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') :
    liftedStab e T ≤ sympDual (liftedStab e T) := by
  intro x hx
  obtain ⟨hxD, hxT⟩ := (mem_liftedStab_iff e T x).mp hx
  exact (mem_sympDual_liftedStab_iff e T x).mpr ⟨hxD, T.2.1 hxT⟩

/-- Dimension of the lifted stabilizer code: `dim S̃ = (n - k) + (k - k') = n - k'`. -/
theorem liftedStab_dim {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n) (hk'k : k' ≤ k)
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') :
    Module.finrank (ZMod 2) (liftedStab e T) = n - k' := by
  let f : liftedStab e T →ₗ[ZMod 2] T.1 :=
    { toFun := fun x => ⟨e.equiv (Submodule.Quotient.mk ⟨x.1, liftedStab_le_dual e T x.2⟩),
        ((mem_liftedStab_iff e T x.1).mp x.2).2⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change e.equiv (Submodule.Quotient.mk (⟨x.1, liftedStab_le_dual e T x.2⟩ +
          ⟨y.1, liftedStab_le_dual e T y.2⟩)) = _
        rw [Submodule.Quotient.mk_add, map_add]; rfl
      map_smul' := fun c x => by
        apply Subtype.ext
        change e.equiv (Submodule.Quotient.mk (c • ⟨x.1, liftedStab_le_dual e T x.2⟩)) = _
        rw [Submodule.Quotient.mk_smul, map_smul]; rfl }
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hvT⟩
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective (stabInDual S) (e.equiv.symm v)
    have hyv : e.equiv (Submodule.Quotient.mk y) = v := by rw [hy, LinearEquiv.apply_symm_apply]
    refine ⟨⟨y.1, (mem_liftedStab_iff e T y.1).mpr ⟨y.2, hyv.symm ▸ hvT⟩⟩, ?_⟩
    apply Subtype.ext; exact hyv
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker f) = n - k := by
    have hcard : Nat.card (LinearMap.ker f) = Nat.card S := by
      refine Nat.card_congr
        ⟨fun x => ⟨x.1.1, by
            have h0 : e.equiv (Submodule.Quotient.mk ⟨x.1.1, liftedStab_le_dual e T x.1.2⟩) = 0 :=
              congrArg Subtype.val x.2
            exact (Submodule.Quotient.mk_eq_zero (stabInDual S)).mp
              (e.equiv.injective (h0.trans (map_zero _).symm))⟩,
         fun x => ⟨⟨x.1, le_liftedStab e T x.2⟩, by
            rw [LinearMap.mem_ker]
            apply Subtype.ext
            change e.equiv (Submodule.Quotient.mk ⟨x.1, hiso x.2⟩) = 0
            rw [(Submodule.Quotient.mk_eq_zero (stabInDual S)).mpr x.2, map_zero]⟩,
         fun _ => rfl, fun _ => rfl⟩
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker f),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := S), Nat.card_zmod] at hcard
    rw [Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard, hdim]
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, T.2.2, hker_dim] at hrk
  omega

/-- **Distance-lifting equivalence (`eq:dist-lift-stab`):** the lifted stabilizer code
`S̃ = π⁻¹(e⁻¹(T))` has minimum distance `≥ d` iff every logical vector `v ∈ T^⊥ \ T`
has coset-leader weight `≥ d`. -/
theorem liftedStab_dist_ge_iff {n k k' d : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') :
    (∀ x ∈ sympDual (liftedStab e T), x ∉ liftedStab e T → d ≤ pauliWeight x) ↔
      (∀ v ∈ stabHitSet T, d ≤ cosetWeight S (e.equiv.symm v)) := by
  constructor
  · intro hdist v hv
    obtain ⟨x, hxC, hwx⟩ := exists_coset_leader S (e.equiv.symm v)
    have hmk : Submodule.Quotient.mk x = e.equiv.symm v := (Finset.mem_filter.mp hxC).2
    have heq : e.equiv (Submodule.Quotient.mk x) = v := by
      rw [hmk, LinearEquiv.apply_symm_apply]
    have hx_dual : x.1 ∈ sympDual (liftedStab e T) :=
      (mem_sympDual_liftedStab_iff e T x.1).mpr ⟨x.2, heq.symm ▸ hv.1⟩
    have hx_not : x.1 ∉ liftedStab e T := by
      intro hx_in
      obtain ⟨_, hvT⟩ := (mem_liftedStab_iff e T x.1).mp hx_in
      exact hv.2 (heq ▸ hvT)
    rw [← hwx]
    exact hdist x.1 hx_dual hx_not
  · intro hcoset x hx_dual hx_not
    obtain ⟨hxD, hv_dual⟩ := (mem_sympDual_liftedStab_iff e T x).mp hx_dual
    let v : PauliVec k := e.equiv (Submodule.Quotient.mk ⟨x, hxD⟩)
    have hv_not : v ∉ T.1 := fun hvT => hx_not ((mem_liftedStab_iff e T x).mpr ⟨hxD, hvT⟩)
    have h1 : d ≤ cosetWeight S (e.equiv.symm v) := hcoset v ⟨hv_dual, hv_not⟩
    have h2 : e.equiv.symm v = Submodule.Quotient.mk ⟨x, hxD⟩ := LinearEquiv.symm_apply_apply _ _
    rw [h2] at h1
    exact h1.trans (cosetWeight_le S ⟨x, hxD⟩)

/-- Exact equality form of the distance-lifting identity (`eq:dist-lift-stab`):
for `1 ≤ k' ≤ k`, `min_{x ∈ S̃^⊥ \ S̃} |x| = min_{v ∈ T^⊥ \ T} w(e⁻¹(v))`. -/
theorem liftedStab_min_dist_eq {n k k' : ℕ} {S : PauliSubspace n} {hiso : S ≤ sympDual S}
    (hk'1 : 1 ≤ k') (hk'k : k' ≤ k)
    (e : SympQuotEquiv S hiso k) (T : OuterStab k k') :
    let logicals : Finset (PauliVec n) :=
      Finset.univ.filter fun x => x ∈ sympDual (liftedStab e T) ∧ x ∉ liftedStab e T
    let outerHit : Finset (PauliVec k) :=
      Finset.univ.filter fun v => v ∈ stabHitSet T
    ∃ (hL : logicals.Nonempty) (hO : outerHit.Nonempty),
      logicals.inf' hL pauliWeight = outerHit.inf' hO (fun v => cosetWeight S (e.equiv.symm v)) := by
  intro logicals outerHit
  have hO : outerHit.Nonempty := by
    have hlt : Module.finrank (ZMod 2) T.1 < Module.finrank (ZMod 2) (sympDual T.1) := by
      rw [sympDual_dim, T.2.2]; omega
    have hne : T.1 ≠ sympDual T.1 := fun h => by
      have := congrArg (fun U : PauliSubspace k => Module.finrank (ZMod 2) U) h; omega
    have hnotle : ¬ sympDual T.1 ≤ T.1 := fun h => hne (le_antisymm T.2.1 h)
    rw [IsConcreteLE.not_le_iff_exists] at hnotle
    obtain ⟨v, hvD, hvT⟩ := hnotle
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD, hvT⟩⟩
  have hL : logicals.Nonempty := by
    obtain ⟨v, hv⟩ := hO
    have hvHit : v ∈ stabHitSet T := (Finset.mem_filter.mp hv).2
    obtain ⟨x, hxC, _⟩ := exists_coset_leader S (e.equiv.symm v)
    have hmk : Submodule.Quotient.mk x = e.equiv.symm v := (Finset.mem_filter.mp hxC).2
    have heq : e.equiv (Submodule.Quotient.mk x) = v := by
      rw [hmk, LinearEquiv.apply_symm_apply]
    refine ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · exact (mem_sympDual_liftedStab_iff e T x.1).mpr ⟨x.2, heq.symm ▸ hvHit.1⟩
    · intro hx_in
      obtain ⟨_, hvT⟩ := (mem_liftedStab_iff e T x.1).mp hx_in
      exact hvHit.2 (heq ▸ hvT)
  refine ⟨hL, hO, le_antisymm ?_ ?_⟩
  · apply Finset.le_inf' hO
    intro v hv
    have hvHit : v ∈ stabHitSet T := (Finset.mem_filter.mp hv).2
    obtain ⟨x, hxC, hwx⟩ := exists_coset_leader S (e.equiv.symm v)
    have hmk : Submodule.Quotient.mk x = e.equiv.symm v := (Finset.mem_filter.mp hxC).2
    have heq : e.equiv (Submodule.Quotient.mk x) = v := by
      rw [hmk, LinearEquiv.apply_symm_apply]
    have hxL : x.1 ∈ logicals := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_sympDual_liftedStab_iff e T x.1).mpr ⟨x.2, heq.symm ▸ hvHit.1⟩,
      fun hx_in => hvHit.2 (heq ▸ ((mem_liftedStab_iff e T x.1).mp hx_in).2)⟩
    rw [← hwx]
    exact Finset.inf'_le pauliWeight hxL
  · apply Finset.le_inf' hL
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    obtain ⟨hxD, hvD⟩ := (mem_sympDual_liftedStab_iff e T x).mp hx'.1
    let v : PauliVec k := e.equiv (Submodule.Quotient.mk ⟨x, hxD⟩)
    have hvO : v ∈ outerHit := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD,
      fun hvT => hx'.2 ((mem_liftedStab_iff e T x).mpr ⟨hxD, hvT⟩)⟩
    calc outerHit.inf' hO (fun u => cosetWeight S (e.equiv.symm u))
        ≤ cosetWeight S (e.equiv.symm v) := Finset.inf'_le _ hvO
      _ = cosetWeight S (Submodule.Quotient.mk ⟨x, hxD⟩) := by
          simp only [v, LinearEquiv.symm_apply_apply]
      _ ≤ pauliWeight x := cosetWeight_le S ⟨x, hxD⟩

/-! ### Part 4: Exact Theorem 1(4) and Corollary 1 on actual stabilizer codes `S : PauliSubspace n` -/

/-- **Theorem 1(4) (`thm:stab-gf` Part 4) — Random-Isotropic-Subspace Converse Bound on
an actual binary `[[n, k]]` stabilizer code `S ≤ sympDual S`:**
for any `1 ≤ k' ≤ k ≤ n`, `d ≥ 0`, if no binary `[[n, k']]` stabilizer code of minimum distance
`≥ d + 1` exists, then `N_{≤ d} = |{C ∈ (D / S) \ {0} : w(C) ≤ d}|` satisfies
`N_{≤ d} ≥ (4^k - 1) / (2^{k+k'} - 2^{k-k'}) ≥ 2^{k - k'}` and
`L(z) ≥ 1 + ((4^k - 1) / (2^{k+k'} - 2^{k-k'})) * z^d`. -/
theorem thm_stab_gf_part4 {n k k' d : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n)
    (hk'1 : 1 ≤ k') (hk'k : k' ≤ k)
    (hno_code : ∀ S' : PauliSubspace n, S' ≤ sympDual S' →
      Module.finrank (ZMod 2) S' = n - k' →
      ∃ x ∈ sympDual S', x ∉ S' ∧ pauliWeight x ≤ d)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    let Wd : Finset (PauliCoset S) := Finset.univ.filter fun C => C ≠ 0 ∧ cosetWeight S C ≤ d
    ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) ≤ (Wd.card : ℝ) ∧
    (2 : ℝ) ^ (k - k') ≤ ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) ∧
    1 + ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) * z ^ d ≤
      cosetGF S z := by
  intro Wd
  obtain ⟨e⟩ := exists_sympQuotEquiv S hiso hdim hk
  let w : PauliVec k → ℕ := fun v => cosetWeight S (e.equiv.symm v)
  have hw0 : w 0 = 0 := by simp [w, map_zero, cosetWeight_zero]
  have hno_outer : ∀ T : OuterStab k k', ∃ v ∈ stabHitSet T, w v ≤ d := by
    intro T
    have hlift_iso := liftedStab_isotropic e T
    have hlift_dim := liftedStab_dim hdim hk hk'k e T
    obtain ⟨x, hxD, hxnot, hwx⟩ := hno_code (liftedStab e T) hlift_iso hlift_dim
    by_contra hall
    push Not at hall
    have hge : ∀ v ∈ stabHitSet T, d + 1 ≤ cosetWeight S (e.equiv.symm v) := fun v hv => hall v hv
    have hdist := (liftedStab_dist_ge_iff e T).mpr hge x hxD hxnot
    omega
  have hconv := stab_random_isotropic_converse hk'1 hk'k w hw0 hno_outer hz0 hz1
  have hcard_eq : (Finset.univ.filter fun v : PauliVec k => v ≠ 0 ∧ w v ≤ d).card = Wd.card := by
    refine Finset.card_bij (fun v _ => e.equiv.symm v) ?_ ?_ ?_
    · intro v hv
      obtain ⟨_, hv0, hvw⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hvw⟩
      intro h0
      exact hv0 (e.equiv.symm.injective (h0.trans (map_zero _).symm))
    · intro v₁ _ v₂ _ h; exact e.equiv.symm.injective h
    · intro C hC
      obtain ⟨_, hC0, hCw⟩ := Finset.mem_filter.mp hC
      refine ⟨e.equiv C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
        LinearEquiv.symm_apply_apply _ _⟩
      · intro h0
        exact hC0 (e.equiv.injective (h0.trans (map_zero _).symm))
      · simpa only [w, LinearEquiv.symm_apply_apply] using hCw
  have hsum_eq : ∑ v : PauliVec k, z ^ w v = cosetGF S z := by
    unfold cosetGF
    exact Equiv.sum_comp e.equiv.symm.toEquiv (fun C => z ^ cosetWeight S C)
  dsimp only at hconv
  rw [hcard_eq, hsum_eq] at hconv
  exact hconv

/-- **Corollary 1(1) (`cor:singleton-rains` Part 1, Quantum Singleton):**
instantiated on an actual binary `[[n, k]]` stabilizer code `S ≤ sympDual S`, using the cited
Quantum Singleton nonexistence bound directly on `PauliSubspace n`, with the proper `2 * d ≤ n`
guard (fixing `1 ≤ n - 2 * d + 1`). -/
theorem cor_singleton_rains_singleton_stab {n k d : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n)
    (hd : 1 ≤ d) (h2d : 2 * d ≤ n) (h2 : n - 2 * d + 1 ≤ k)
    (hsingleton : ∀ S' : PauliSubspace n, S' ≤ sympDual S' →
      Module.finrank (ZMod 2) S' = n - (n - 2 * d + 1) →
      ∃ x ∈ sympDual S', x ∉ S' ∧ pauliWeight x ≤ d)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    1 + (2 : ℝ) ^ (k - (n - 2 * d + 1)) * z ^ d ≤ cosetGF S z := by
  have _ := hd; have _ := h2d
  have h := thm_stab_gf_part4 S hiso hdim hk (by omega : 1 ≤ n - 2 * d + 1) h2 hsingleton hz0 hz1
  nlinarith [h.2.1, h.2.2, pow_nonneg hz0.le d]

/-- **Corollary 1(2) (`cor:singleton-rains` Part 2, Rains shadow bound):**
instantiated on an actual binary `[[n, k]]` stabilizer code `S ≤ sympDual S`, using the cited
Rains shadow nonexistence bound directly on `PauliSubspace n`. -/
theorem cor_singleton_rains_shadow_stab {n k : ℕ} (S : PauliSubspace n) (hiso : S ≤ sympDual S)
    (hdim : Module.finrank (ZMod 2) S = n - k) (hk : k ≤ n) (hk1 : 1 ≤ k)
    (hrains : ∀ S' : PauliSubspace n, S' ≤ sympDual S' →
      Module.finrank (ZMod 2) S' = n - 1 →
      ∃ x ∈ sympDual S', x ∉ S' ∧ pauliWeight x ≤ 2 * ((n + 1) / 6) + 2)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    let dR := 2 * ((n + 1) / 6) + 2
    1 + ((4 : ℝ) ^ k - 1) / (3 * (2 : ℝ) ^ (k - 1)) * z ^ dR ≤ cosetGF S z ∧
    (2 : ℝ) ^ (k - 1) ≤ ((4 : ℝ) ^ k - 1) / (3 * (2 : ℝ) ^ (k - 1)) ∧
    (2 ≤ k → (2 : ℝ) ^ (k - 1) < ((4 : ℝ) ^ k - 1) / (3 * (2 : ℝ) ^ (k - 1))) := by
  intro dR
  have h := thm_stab_gf_part4 S hiso hdim hk (le_refl 1) hk1 hrains hz0 hz1
  have hden : (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k - 1) = 3 * (2 : ℝ) ^ (k - 1) := by
    have hpow : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, pow_add]; ring
    linarith
  rw [hden] at h
  refine ⟨by simpa [dR] using h.2.2, h.2.1, fun hk2 => ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  have h4 : (4 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) := by
    have : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [this, show 2 * k = 2 + (k - 1) + (k - 1) by omega, pow_add, pow_add]; norm_num
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  linarith

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
