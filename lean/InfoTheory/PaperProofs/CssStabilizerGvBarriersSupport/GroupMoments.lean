import InfoTheory.PaperProofs.CssStabilizerGvBarriersSupport.BarrierBounds

/-!
# Symplectic and General-Linear Hitting Moments, Random-Subspace Converse, and Corollary 1

Formalizes Lemma 1 (`lem:sp-second-moment`), Theorem 1(4) (`thm:stab-gf` Part 4),
Corollary 1 (`cor:singleton-rains`), and the full Lemma 2 (`lem:gl-neg-corr`)
of `css-stabilizer-gv-barriers`:
- Witt's symplectic basis-extension / transitivity of `Sp(2m, 𝔽₂)` on nonzero vectors,
  non-commuting pairs (`[x, y] = 1`), and commuting distinct nonzero pairs (`[x, y] = 0`).
- **Lemma 1 (`lem:sp-second-moment`):** Exact `Sp(2m, 𝔽₂)` hitting probabilities
  `p = (2^{m+K} - 2^{m-K})/(4^m - 1)`, `q_1 = 2^{K-m}`,
  `q_0 = (2^{m+K-1} - 2^{m-K} - 1)/(2^{2m-1} - 2)`, `q_0 < q_1`, and
  `(q_1 - p)/p = (1 - 2^{2(K-m)})/(2^{2K} - 1) < 1/(2^{2K} - 1)`.
- **Theorem 1(4) (`thm:stab-gf` Part 4):** Random-isotropic-subspace lower bound on
  `N_{≤ d}` and `L(z)`.
- **Corollary 1 (`cor:singleton-rains`):** Finite-`n` Quantum Singleton and Rains shadow
  lower bounds on `L(z)`.
- **Lemma 2 (`lem:gl-neg-corr`):** Exact `GL(m, 𝔽₂)` uniform one-hit and two-hit
  probabilities `p_X = M_X/(2^m - 1)`, `q_X = M_X(M_X - 1)/((2^m - 1)(2^m - 2)) ≤ p_X^2`
  (strict for `K < m`), and identical formulas for `A_Z`.
-/

open scoped BigOperators Classical
open Real Finset

namespace InfoTheory.PaperProofs.CssStabilizerGvBarriers

/-! ### Part 1: Symplectic automorphisms `Sp(2m, 𝔽₂)` and Witt transitivity -/

/-- A symplectic automorphism of `PauliVec m`: a linear equivalence preserving `symp`. -/
structure SympAut (m : ℕ) where
  equiv : PauliVec m ≃ₗ[ZMod 2] PauliVec m
  map_symp' : ∀ x y : PauliVec m, symp (equiv x) (equiv y) = symp x y

namespace SympAut

def symm {m : ℕ} (g : SympAut m) : SympAut m where
  equiv := g.equiv.symm
  map_symp' x y := by
    have h := g.map_symp' (g.equiv.symm x) (g.equiv.symm y)
    simp only [LinearEquiv.apply_symm_apply] at h
    exact h.symm

def trans {m : ℕ} (g₁ g₂ : SympAut m) : SympAut m where
  equiv := g₁.equiv.trans g₂.equiv
  map_symp' x y := by
    change symp (g₂.equiv (g₁.equiv x)) (g₂.equiv (g₁.equiv y)) = symp x y
    rw [g₂.map_symp', g₁.map_symp']

end SympAut

/-- A symplectic basis of a subspace `W ≤ PauliVec m` of dimension `2 r`:
`r` mutually orthogonal hyperbolic pairs `(u_i, v_i)` spanning `W`. -/
private lemma exists_symp_basis_of_nondeg {m : ℕ} :
    ∀ (d : ℕ) (W : PauliSubspace m),
      Module.finrank (ZMod 2) W = d →
      (∀ w ∈ W, (∀ w' ∈ W, symp w w' = 0) → w = 0) →
      ∃ (r : ℕ) (u v : Fin r → PauliVec m),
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
    · -- Pick nonzero `x ∈ W`:
      have hne_bot : W ≠ ⊥ := fun h => hd0 (by rw [← hdim, h, finrank_bot])
      obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      -- By nondegeneracy on `W`, pick `y ∈ W` with `symp x y = 1`:
      have hex_y : ∃ y ∈ W, symp x y ≠ 0 := by
        by_contra hall; push_neg at hall; exact hx0 (hnd x hxW hall)
      obtain ⟨y, hyW, hxy_ne⟩ := hex_y
      have hxy1 : symp x y = 1 := by
        rcases zmod2_cases (symp x y) with h | h
        · exact absurd h hxy_ne
        · exact h
      -- Let `W' := {w ∈ W | symp x w = 0 ∧ symp y w = 0}`:
      let H : PauliSubspace m := Submodule.span (ZMod 2) {x, y}
      let W' : PauliSubspace m := W ⊓ sympDual H
      have hW'_mem : ∀ w, w ∈ W' ↔ w ∈ W ∧ symp x w = 0 ∧ symp y w = 0 := by
        intro w
        simp only [W', Submodule.mem_inf, mem_sympDual_iff, H]
        constructor
        · rintro ⟨hwW, hwH⟩
          exact ⟨hwW, hwH x (Submodule.subset_span (by simp)), hwH y (Submodule.subset_span (by simp))⟩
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
      -- `x` and `y` are linearly independent, so `dim H = 2` and `W = H ⊕ W'`, hence `dim W' = d - 2`:
      have hH_le_W : H ≤ W := Submodule.span_le.mpr (by rintro z (rfl | rfl) <;> assumption)
      have hH_inf : H ⊓ W' = ⊥ := by
        rw [eq_bot_iff]
        intro w hw
        have hwH : w ∈ H := hw.1
        have hwW' := (hW'_mem w).mp hw.2
        -- Every `w ∈ H` is `a • x + b • y`:
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hwH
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
        apply le_antisymm (sup_le hH_le_W inf_le_left)
        intro w hwW
        let u : PauliVec m := symp y w • x + symp x w • y
        have huH : u ∈ H := Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have hwuW' : w + u ∈ W' := by
          rw [hW'_mem]
          refine ⟨W.add_mem hwW (hH_le_W huH), ?_, ?_⟩
          · rw [symp_add_right, symp_add_right, symp_comm x (_ • x), symp_smul_left, symp_self, mul_zero, zero_add,
              symp_comm x (_ • y), symp_smul_left, symp_comm y x, hxy1, mul_one]
            rcases zmod2_cases (symp x w) with h | h <;> simp [h, zmod2_one_add_one]
          · rw [symp_add_right, symp_add_right, symp_comm y (_ • x), symp_smul_left, hxy1, mul_one,
              symp_comm y (_ • y), symp_smul_left, symp_self, mul_zero, add_zero]
            rcases zmod2_cases (symp y w) with h | h <;> simp [h, zmod2_one_add_one]
        have heq : w = u + (w + u) := by
          ext j
          · simp only [Pi.add_apply, Prod.fst_add]
            rcases zmod2_cases (u j).1 with h | h <;> rcases zmod2_cases (w j).1 with hw | hw <;>
              simp [h, hw, zmod2_one_add_one]
          · simp only [Pi.add_apply, Prod.snd_add]
            rcases zmod2_cases (u j).2 with h | h <;> rcases zmod2_cases (w j).2 with hw | hw <;>
              simp [h, hw, zmod2_one_add_one]
        rw [heq]; exact Submodule.add_mem_sup huH hwuW'
      have hH_dim : Module.finrank (ZMod 2) H = 2 := by
        have hlin : LinearIndependent (ZMod 2) ![x, y] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h1 : symp x (c 0 • x + c 1 • y) = 0 := by
            have heq : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
            rw [heq]; simp [symp, symp1]
          have h2 : symp y (c 0 • x + c 1 • y) = 0 := by
            have heq : c 0 • x + c 1 • y = 0 := by simpa [Fin.sum_univ_two] using hc
            rw [heq]; simp [symp, symp1]
          rw [symp_add_right, symp_comm x (c 0 • x), symp_smul_left, symp_self, mul_zero, zero_add,
            symp_comm x (c 1 • y), symp_smul_left, symp_comm, hxy1, mul_one] at h1
          rw [symp_add_right, symp_comm y (c 0 • x), symp_smul_left, hxy1, mul_one,
            symp_comm y (c 1 • y), symp_smul_left, symp_self, mul_zero, add_zero] at h2
          intro i; fin_cases i
          · exact h2
          · exact h1
        have hspanH : Submodule.span (ZMod 2) (Set.range ![x, y]) = H := by
          congr 1; ext z
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp
          · rintro (rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
        rw [← hspanH, finrank_span_eq_card hlin]; simp
      have hW'_dim : Module.finrank (ZMod 2) W' = d - 2 := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq H W'
        rw [hH_sup, hH_inf, hdim, hH_dim, finrank_bot, add_zero] at hsum
        omega
      have hd2 : 2 ≤ d := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq H W'
        rw [hH_sup, hH_inf, hdim, hH_dim, finrank_bot, add_zero] at hsum
        omega
      -- `symp` is nondegenerate on `W'`:
      have hW'_nd : ∀ w ∈ W', (∀ w' ∈ W', symp w w' = 0) → w = 0 := by
        intro w hwW' hkill
        apply hnd w hwW'.1
        intro z hzW
        rw [← hH_sup] at hzW
        obtain ⟨h, hhH, w', hw'W', rfl⟩ := Submodule.mem_sup.mp hzW
        rw [symp_add_right, symp_comm w h, mem_sympDual_iff.mp hwW'.2 h hhH, zero_add, hkill w' hw'W']
      -- Apply induction hypothesis to `W'`:
      obtain ⟨r, u', v', h2r, hmem', huu', hvv', huv'⟩ := ih (d - 2) (by omega) W' hW'_dim hW'_nd
      refine ⟨r + 1, Fin.cons x u', Fin.cons y v', by omega, ?_, ?_, ?_, ?_⟩
      · intro i; refine Fin.cases ⟨hxW, hyW⟩ (fun j => ⟨(hmem' j).1.1, (hmem' j).2.1⟩) i
      · intro i j
        refine Fin.cases (Fin.cases (symp_self x) (fun k => ((hW'_mem _).mp (hmem' k).1).2.1) j)
          (fun l => Fin.cases (by rw [symp_comm]; exact ((hW'_mem _).mp (hmem' l).1).2.1) (fun k => huu' l k) j) i
      · intro i j
        refine Fin.cases (Fin.cases (symp_self y) (fun k => ((hW'_mem _).mp (hmem' k).2).2.2) j)
          (fun l => Fin.cases (by rw [symp_comm]; exact ((hW'_mem _).mp (hmem' l).2).2.2) (fun k => hvv' l k) j) i
      · intro i j
        refine Fin.cases (Fin.cases (by simp [hxy1]) (fun k => by simp [Ne.symm (Fin.succ_ne_zero k), ((hW'_mem _).mp (hmem' k).2).2.1]) j)
          (fun l => Fin.cases (by simp [Fin.succ_ne_zero]; rw [symp_comm]; exact ((hW'_mem _).mp (hmem' l).1).2.2)
            (fun k => by simp [huv' l k]) j) i

/-- Construct a `SympAut m` mapping the standard symplectic basis to any symplectic basis `(u, v)`. -/
private lemma exists_sympAut_of_basis {m : ℕ} (u v : Fin m → PauliVec m)
    (huu : ∀ i j, symp (u i) (u j) = 0)
    (hvv : ∀ i j, symp (v i) (v j) = 0)
    (huv : ∀ i j, symp (u i) (v j) = if i = j then 1 else 0) :
    ∃ g : SympAut m, ∀ i : Fin m,
      g.equiv (Pi.single i ((1, 0) : Pauli1)) = u i ∧
      g.equiv (Pi.single i ((0, 1) : Pauli1)) = v i := by
  let f : PauliVec m →ₗ[ZMod 2] PauliVec m :=
    { toFun := fun x => ∑ i : Fin m, ((x i).1 • u i + (x i).2 • v i)
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_add, smul_smul, smul_eq_mul] }
  have hf_symp : ∀ x y : PauliVec m, symp (f x) (f y) = symp x y := by
    intro x y
    change symp (∑ i : Fin m, ((x i).1 • u i + (x i).2 • v i))
      (∑ j : Fin m, ((y j).1 • u j + (y j).2 • v j)) = symp x y
    have hsum_l : ∀ (s : Finset (Fin m)) (a : Fin m → PauliVec m) (w : PauliVec m),
        symp (∑ i ∈ s, a i) w = ∑ i ∈ s, symp (a i) w := by
      intro s a w
      induction s using Finset.induction_on with
      | empty => simp [symp, symp1]
      | @insert k t hkt ih => rw [Finset.sum_insert hkt, Finset.sum_insert hkt, symp_add_left, ih]
    have hsum_r : ∀ (s : Finset (Fin m)) (w : PauliVec m) (b : Fin m → PauliVec m),
        symp w (∑ j ∈ s, b j) = ∑ j ∈ s, symp w (b j) := by
      intro s w b; rw [symp_comm, hsum_l]; exact Finset.sum_congr rfl fun j _ => symp_comm _ _
    have hsr : ∀ (c : ZMod 2) (a b : PauliVec m), symp a (c • b) = c * symp a b := fun c a b => by
      rw [symp_comm, symp_smul_left, symp_comm]
    rw [hsum_l]
    simp_rw [hsum_r]
    change ∑ i : Fin m, ∑ j : Fin m, symp ((x i).1 • u i + (x i).2 • v i) ((y j).1 • u j + (y j).2 • v j) =
      ∑ i : Fin m, symp1 (x i) (y i)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [symp_add_left, symp_add_right, symp_add_right]
      simp only [symp_smul_left, hsr, huu i i, hvv i i, huv i i, symp_comm (v i) (u i), ite_true]
      unfold symp1; ring
    · intro j _ hji
      rw [symp_add_left, symp_add_right, symp_add_right]
      have hne : i ≠ j := hji.symm
      simp only [symp_smul_left, hsr, huu i j, hvv i j, huv i j, huv j i, symp_comm (v i) (u j), hne, hji, ite_false]
      ring
    · intro h; exact absurd (Finset.mem_univ i) h
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply (sympForm_nondegenerate m).1 x
    intro y
    change symp x y = 0
    rw [← hf_symp x y, hx]
    simp [symp, symp1]
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hf_inj
  refine ⟨⟨LinearEquiv.ofBijective f hf_bij, hf_symp⟩, fun i => ⟨?_, ?_⟩⟩
  · change f (Pi.single i ((1, 0) : Pauli1)) = u i
    change ∑ j : Fin m, (((Pi.single i ((1, 0) : Pauli1) : PauliVec m) j).1 • u j +
      ((Pi.single i ((1, 0) : Pauli1) : PauliVec m) j).2 • v j) = u i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Pi.single_eq_of_ne hji]; simp
    · intro h; exact absurd (Finset.mem_univ i) h
  · change f (Pi.single i ((0, 1) : Pauli1)) = v i
    change ∑ j : Fin m, (((Pi.single i ((0, 1) : Pauli1) : PauliVec m) j).1 • u j +
      ((Pi.single i ((0, 1) : Pauli1) : PauliVec m) j).2 • v j) = v i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [Pi.single_eq_of_ne hji]; simp
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Witt transitivity on non-commuting pairs (`symp x y = 1`). -/
theorem exists_sympAut_pair_one {m : ℕ} {x y x' y' : PauliVec m}
    (h1 : symp x y = 1) (h2 : symp x' y' = 1) :
    ∃ g : SympAut m, g.equiv x = x' ∧ g.equiv y = y' := by
  -- For any pair `(a, b)` with `symp a b = 1`, build `g : SympAut m` mapping `(e_0,X, e_0,Z) ↦ (a, b)`:
  have hcanon : ∀ (a b : PauliVec m), symp a b = 1 →
      ∃ g : SympAut m, ∃ hm : 0 < m,
        g.equiv (Pi.single ⟨0, hm⟩ ((1, 0) : Pauli1)) = a ∧
        g.equiv (Pi.single ⟨0, hm⟩ ((0, 1) : Pauli1)) = b := by
    intro a b hab
    have hm : 0 < m := by
      by_contra h0; push_neg at h0
      have hm0 : m = 0 := by omega
      subst hm0; simp [symp] at hab
    let H : PauliSubspace m := Submodule.span (ZMod 2) {a, b}
    let W' : PauliSubspace m := sympDual H
    have hH_dim : Module.finrank (ZMod 2) H = 2 := by
      have hlin : LinearIndependent (ZMod 2) ![a, b] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h1 : symp a (c 0 • a + c 1 • b) = 0 := by
          have heq : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
          rw [heq]; simp [symp, symp1]
        have h2 : symp b (c 0 • a + c 1 • b) = 0 := by
          have heq : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
          rw [heq]; simp [symp, symp1]
        rw [symp_add_right, symp_comm a (c 0 • a), symp_smul_left, symp_self, mul_zero, zero_add,
          symp_comm a (c 1 • b), symp_smul_left, symp_comm, hab, mul_one] at h1
        rw [symp_add_right, symp_comm b (c 0 • a), symp_smul_left, hab, mul_one,
          symp_comm b (c 1 • b), symp_smul_left, symp_self, mul_zero, add_zero] at h2
        intro i; fin_cases i
        · exact h2
        · exact h1
      have hspanH : Submodule.span (ZMod 2) (Set.range ![a, b]) = H := by
        congr 1; ext z
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [← hspanH, finrank_span_eq_card hlin]; simp
    have hW'_dim : Module.finrank (ZMod 2) W' = 2 * m - 2 := by
      rw [sympDual_dim, hH_dim]
    have hW'_nd : ∀ w ∈ W', (∀ w' ∈ W', symp w w' = 0) → w = 0 := by
      intro w hwW' hkill
      have hH_inf : H ⊓ W' = ⊥ := by
        rw [eq_bot_iff]; intro z hz
        obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hz.1
        have hza : symp a (c • a + d • b) = 0 := hz.2 a (Submodule.subset_span (by simp))
        have hzb : symp b (c • a + d • b) = 0 := hz.2 b (Submodule.subset_span (by simp))
        have hd0 : d = 0 := by
          rw [symp_add_right, symp_comm a (c • a), symp_smul_left, symp_self, mul_zero, zero_add,
            symp_comm a (d • b), symp_smul_left, symp_comm, hab, mul_one] at hza; exact hza
        have hc0 : c = 0 := by
          rw [symp_add_right, symp_comm b (c • a), symp_smul_left, hab, mul_one,
            symp_comm b (d • b), symp_smul_left, symp_self, mul_zero, add_zero] at hzb; exact hzb
        simp [hc0, hd0]
      have hsup : H ⊔ W' = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq H W'
        rw [hH_inf, hH_dim, hW'_dim, finrank_bot, add_zero] at hsum
        rw [finrank_pauliVec]; omega
      apply (sympForm_nondegenerate m).1 w
      intro z
      have hz_top : z ∈ H ⊔ W' := hsup.symm ▸ Submodule.mem_top
      obtain ⟨h, hhH, w', hw'W', rfl⟩ := Submodule.mem_sup.mp hz_top
      change symp w (h + w') = 0
      rw [symp_add_right, symp_comm w h, mem_sympDual_iff.mp hwW' h hhH, zero_add, hkill w' hw'W']
    obtain ⟨r, u', v', h2r, hmem', huu', hvv', huv'⟩ := exists_symp_basis_of_nondeg (2 * m - 2) W' hW'_dim hW'_nd
    have hrm : r + 1 = m := by omega
    let u : Fin m → PauliVec m := fun i => (Fin.cons a u' : Fin (r + 1) → PauliVec m) (i.cast hrm.symm)
    let v : Fin m → PauliVec m := fun i => (Fin.cons b v' : Fin (r + 1) → PauliVec m) (i.cast hrm.symm)
    have ha_orth : ∀ k : Fin r, symp a (u' k) = 0 ∧ symp a (v' k) = 0 := fun k =>
      ⟨(hmem' k).1 a (Submodule.subset_span (by simp)), (hmem' k).2 a (Submodule.subset_span (by simp))⟩
    have hb_orth : ∀ k : Fin r, symp b (u' k) = 0 ∧ symp b (v' k) = 0 := fun k =>
      ⟨(hmem' k).1 b (Submodule.subset_span (by simp)), (hmem' k).2 b (Submodule.subset_span (by simp))⟩
    obtain ⟨g, hg⟩ := exists_sympAut_of_basis u v
      (fun i j => by
        dsimp only [u]
        refine Fin.cases (Fin.cases (symp_self a) (fun k => (ha_orth k).1) (j.cast hrm.symm))
          (fun l => Fin.cases (by rw [symp_comm]; exact (ha_orth l).1) (fun k => huu' l k) (j.cast hrm.symm))
          (i.cast hrm.symm))
      (fun i j => by
        dsimp only [v]
        refine Fin.cases (Fin.cases (symp_self b) (fun k => (hb_orth k).2) (j.cast hrm.symm))
          (fun l => Fin.cases (by rw [symp_comm]; exact (hb_orth l).2) (fun k => hvv' l k) (j.cast hrm.symm))
          (i.cast hrm.symm))
      (fun i j => by
        dsimp only [u, v]
        have hcast_eq : (i = j) ↔ (i.cast hrm.symm = j.cast hrm.symm) := by
          constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
        rw [if_congr hcast_eq rfl rfl]
        refine Fin.cases (Fin.cases (by simp [hab]) (fun k => by simp [Ne.symm (Fin.succ_ne_zero k), (ha_orth k).2]) (j.cast hrm.symm))
          (fun l => Fin.cases (by simp [Fin.succ_ne_zero]; rw [symp_comm]; exact (hb_orth l).1)
            (fun k => by simp [huv' l k]) (j.cast hrm.symm))
          (i.cast hrm.symm))
    refine ⟨g, hm, ?_, ?_⟩
    · simpa [u] using (hg ⟨0, hm⟩).1
    · simpa [v] using (hg ⟨0, hm⟩).2
  obtain ⟨g₁, hm, hg₁x, hg₁y⟩ := hcanon x y h1
  obtain ⟨g₂, _, hg₂x, hg₂y⟩ := hcanon x' y' h2
  refine ⟨g₁.symm.trans g₂, ?_, ?_⟩
  · change g₂.equiv (g₁.equiv.symm x) = x'
    rw [← hg₁x, LinearEquiv.symm_apply_apply, hg₂x]
  · change g₂.equiv (g₁.equiv.symm y) = y'
    rw [← hg₁y, LinearEquiv.symm_apply_apply, hg₂y]

/-- Witt transitivity on single nonzero vectors (`x ≠ 0, x' ≠ 0`). -/
theorem exists_sympAut_single {m : ℕ} {x x' : PauliVec m} (hx : x ≠ 0) (hx' : x' ≠ 0) :
    ∃ g : SympAut m, g.equiv x = x' := by
  have hex : ∀ a : PauliVec m, a ≠ 0 → ∃ b : PauliVec m, symp a b = 1 := by
    intro a ha
    have hne : ∃ b : PauliVec m, symp a b ≠ 0 := by
      by_contra hall; push_neg at hall; exact ha ((sympForm_nondegenerate m).1 a hall)
    obtain ⟨b, hb⟩ := hne
    rcases zmod2_cases (symp a b) with h | h
    · exact absurd h hb
    · exact ⟨b, h⟩
  obtain ⟨y, hy⟩ := hex x hx
  obtain ⟨y', hy'⟩ := hex x' hx'
  obtain ⟨g, hgx, _⟩ := exists_sympAut_pair_one hy hy'
  exact ⟨g, hgx⟩

/-- Witt transitivity on commuting distinct nonzero pairs (`symp x y = 0`). -/
theorem exists_sympAut_pair_zero {m : ℕ} {x y x' y' : PauliVec m}
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) (h0 : symp x y = 0)
    (hx' : x' ≠ 0) (hy' : y' ≠ 0) (hxy' : x' ≠ y') (h0' : symp x' y' = 0) :
    ∃ g : SympAut m, g.equiv x = x' ∧ g.equiv y = y' := by
  -- For any commuting distinct nonzero `(a, b)`, find `a', b'` forming two orthogonal hyperbolic pairs:
  have hcanon : ∀ (a b : PauliVec m), a ≠ 0 → b ≠ 0 → a ≠ b → symp a b = 0 →
      ∃ g : SympAut m, ∃ hm : 1 < m,
        g.equiv (Pi.single ⟨0, by omega⟩ ((1, 0) : Pauli1)) = a ∧
        g.equiv (Pi.single ⟨1, hm⟩ ((1, 0) : Pauli1)) = b := by
    intro a b ha hb hab hsymp0
    -- Linear map `φ(w) = (symp a w, symp b w)` is surjective onto `ZMod 2 × ZMod 2`:
    let φ : PauliVec m →ₗ[ZMod 2] Pauli1 :=
      { toFun := fun w => (symp a w, symp b w)
        map_add' := fun w₁ w₂ => Prod.ext (symp_add_right a w₁ w₂) (symp_add_right b w₁ w₂)
        map_smul' := fun c w => Prod.ext
          (by simp only [RingHom.id_apply, Prod.smul_fst, smul_eq_mul]; rw [symp_comm, symp_smul_left, symp_comm])
          (by simp only [RingHom.id_apply, Prod.smul_snd, smul_eq_mul]; rw [symp_comm, symp_smul_left, symp_comm]) }
    -- Its kernel is `sympDual (span {a, b})`, which has codimension 2 since `a, b` are linearly independent:
    have hlin : LinearIndependent (ZMod 2) ![a, b] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have heq : c 0 • a + c 1 • b = 0 := by simpa [Fin.sum_univ_two] using hc
      rcases zmod2_cases (c 0) with hc0 | hc0 <;> rcases zmod2_cases (c 1) with hc1 | hc1
      · intro i; fin_cases i
        · simpa using hc0
        · simpa using hc1
      · simp [hc0, hc1] at heq; exact absurd heq hb
      · simp [hc0, hc1] at heq; exact absurd heq ha
      · simp [hc0, hc1] at heq
        have hba : a = b := by
          ext j
          · have hj := congrArg (fun v : PauliVec m => (v j).1) heq
            simp only [Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero] at hj
            rcases zmod2_cases (a j).1 with ha1 | ha1 <;> rcases zmod2_cases (b j).1 with hb1 | hb1 <;>
              simp [ha1, hb1, zmod2_one_add_one] at hj ⊢
          · have hj := congrArg (fun v : PauliVec m => (v j).2) heq
            simp only [Pi.add_apply, Prod.snd_add, Pi.zero_apply, Prod.snd_zero] at hj
            rcases zmod2_cases (a j).2 with ha2 | ha2 <;> rcases zmod2_cases (b j).2 with hb2 | hb2 <;>
              simp [ha2, hb2, zmod2_one_add_one] at hj ⊢
        exact absurd hba hab
    have hker_eq : LinearMap.ker φ = sympDual (Submodule.span (ZMod 2) {a, b}) := by
      ext w
      simp only [LinearMap.mem_ker, mem_sympDual_iff, φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero]
      constructor
      · rintro ⟨haw, hbw⟩ u hu
        induction hu using Submodule.span_induction with
        | mem z hz => rcases hz with rfl | rfl <;> assumption
        | zero => simp [symp, symp1]
        | add u₁ u₂ _ _ h₁ h₂ => rw [symp_add_left, h₁, h₂, add_zero]
        | smul c u _ h => rw [symp_smul_left, h, mul_zero]
      · intro h
        exact ⟨h a (Submodule.subset_span (by simp)), h b (Submodule.subset_span (by simp))⟩
    have hspan_dim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {a, b}) = 2 := by
      have hspan : Submodule.span (ZMod 2) (Set.range ![a, b]) = Submodule.span (ZMod 2) {a, b} := by
        congr 1; ext z
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [← hspan, finrank_span_eq_card hlin]; simp
    have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range φ) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker φ
      rw [hker_eq, sympDual_dim, hspan_dim, finrank_pauliVec] at hrn
      have hm2 : 2 ≤ 2 * m := by
        have hle := Submodule.finrank_le (Submodule.span (ZMod 2) {a, b})
        rw [hspan_dim, finrank_pauliVec] at hle; exact hle
      omega
    have hφ_surj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [hrange_dim, Module.finrank_prod, Module.finrank_self]
    obtain ⟨a', ha'⟩ := hφ_surj (1, 0)
    obtain ⟨b0, hb0⟩ := hφ_surj (0, 1)
    have ha'1 : symp a a' = 1 := congrArg Prod.fst ha'
    have ha'2 : symp b a' = 0 := congrArg Prod.snd ha'
    have hb01 : symp a b0 = 0 := congrArg Prod.fst hb0
    have hb02 : symp b b0 = 1 := congrArg Prod.snd hb0
    let b' : PauliVec m := b0 + symp a' b0 • a
    have hb'1 : symp a b' = 0 := by
      dsimp only [b']; rw [symp_add_right, hb01, zero_add, symp_comm a (_ • a), symp_smul_left, symp_self, mul_zero]
    have hb'2 : symp b b' = 1 := by
      dsimp only [b']; rw [symp_add_right, hb02, symp_comm b (_ • a), symp_smul_left, hsymp0, mul_zero, add_zero]
    have ha'b' : symp a' b' = 0 := by
      dsimp only [b']; rw [symp_add_right, symp_comm a' (_ • a), symp_smul_left, ha'1, mul_one]
      rcases zmod2_cases (symp a' b0) with h | h <;> simp [h, zmod2_one_add_one]
    -- Now `span {a, a', b, b'}` has dimension 4, so `m ≥ 2` and `W' = (span {a, a', b, b'})^⊥` is nondegenerate of dim `2m - 4`:
    let H4 : PauliSubspace m := Submodule.span (ZMod 2) {a, a', b, b'}
    let W' : PauliSubspace m := sympDual H4
    have hH4_lin : LinearIndependent (ZMod 2) ![a, a', b, b'] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hpair : ∀ w : PauliVec m, symp w (∑ i : Fin 4, c i • ![a, a', b, b'] i) = 0 := fun w => by
        rw [hc]; simp [symp, symp1]
      have h0 := hpair a'
      have h1 := hpair a
      have h2 := hpair b'
      have h3 := hpair b
      have hsr : ∀ (t : ZMod 2) (u v : PauliVec m), symp u (t • v) = t * symp u v := fun t u v => by
        rw [symp_comm, symp_smul_left, symp_comm]
      have ha'a : symp a' a = 1 := by rw [symp_comm]; exact ha'1
      have ha'b : symp a' b = 0 := by rw [symp_comm]; exact ha'2
      have hb'a : symp b' a = 0 := by rw [symp_comm]; exact hb'1
      have hb'b : symp b' b = 1 := by rw [symp_comm]; exact hb'2
      have hb'a' : symp b' a' = 0 := by rw [symp_comm]; exact ha'b'
      have hba : symp b a = 0 := by rw [symp_comm]; exact hsymp0
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ, symp_add_right, hsr] at h0 h1 h2 h3
      rw [ha'a, symp_self, ha'b, ha'b'] at h0
      rw [symp_self, ha'1, hsymp0, hb'1] at h1
      rw [hb'a, hb'a', hb'b, symp_self] at h2
      rw [hba, ha'2, symp_self, hb'2] at h3
      intro i; fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
    have hH4_span : Submodule.span (ZMod 2) (Set.range ![a, a', b, b']) = H4 := by
      congr 1; ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hH4_dim : Module.finrank (ZMod 2) H4 = 4 := by
      rw [← hH4_span, finrank_span_eq_card hH4_lin]; simp
    have hm : 1 < m := by
      have hle := Submodule.finrank_le H4
      rw [hH4_dim, finrank_pauliVec] at hle; omega
    have hW'_dim : Module.finrank (ZMod 2) W' = 2 * m - 4 := by
      rw [sympDual_dim, hH4_dim]
    have hH4_inf : H4 ⊓ W' = ⊥ := by
      rw [eq_bot_iff]; intro w hw
      have hw4 : w ∈ Submodule.span (ZMod 2) (Set.range ![a, a', b, b']) := hH4_span.symm ▸ hw.1
      rw [Submodule.mem_span_range_iff_exists_fun] at hw4
      obtain ⟨c, rfl⟩ := hw4
      have hkill : ∀ u ∈ H4, symp u (∑ i : Fin 4, c i • ![a, a', b, b'] i) = 0 := hw.2
      have h0 := hkill a' (Submodule.subset_span (by simp))
      have h1 := hkill a (Submodule.subset_span (by simp))
      have h2 := hkill b' (Submodule.subset_span (by simp))
      have h3 := hkill b (Submodule.subset_span (by simp))
      have hsr : ∀ (t : ZMod 2) (u v : PauliVec m), symp u (t • v) = t * symp u v := fun t u v => by
        rw [symp_comm, symp_smul_left, symp_comm]
      have ha'a : symp a' a = 1 := by rw [symp_comm]; exact ha'1
      have ha'b : symp a' b = 0 := by rw [symp_comm]; exact ha'2
      have hb'a : symp b' a = 0 := by rw [symp_comm]; exact hb'1
      have hb'b : symp b' b = 1 := by rw [symp_comm]; exact hb'2
      have hb'a' : symp b' a' = 0 := by rw [symp_comm]; exact ha'b'
      have hba : symp b a = 0 := by rw [symp_comm]; exact hsymp0
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ, symp_add_right, hsr] at h0 h1 h2 h3
      rw [ha'a, symp_self, ha'b, ha'b'] at h0
      rw [symp_self, ha'1, hsymp0, hb'1] at h1
      rw [hb'a, hb'a', hb'b, symp_self] at h2
      rw [hba, ha'2, symp_self, hb'2] at h3
      simp only [mul_zero, mul_one, zero_add, add_zero] at h0 h1 h2 h3
      simp [Fin.sum_univ_four, h0, h1, h2, h3]
    have hW'_nd : ∀ w ∈ W', (∀ w' ∈ W', symp w w' = 0) → w = 0 := by
      intro w hwW' hkill
      have hsup : H4 ⊔ W' = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq H4 W'
        rw [hH4_inf, hH4_dim, hW'_dim, finrank_bot, add_zero] at hsum
        rw [finrank_pauliVec]; omega
      apply (sympForm_nondegenerate m).1 w
      intro z
      have hz_top : z ∈ H4 ⊔ W' := hsup.symm ▸ Submodule.mem_top
      obtain ⟨h, hhH, w', hw'W', rfl⟩ := Submodule.mem_sup.mp hz_top
      change symp w (h + w') = 0
      rw [symp_add_right, symp_comm w h, mem_sympDual_iff.mp hwW' h hhH, zero_add, hkill w' hw'W']
    obtain ⟨r, u', v', h2r, hmem', huu', hvv', huv'⟩ := exists_symp_basis_of_nondeg (2 * m - 4) W' hW'_dim hW'_nd
    have hrm : r + 2 = m := by omega
    let u : Fin m → PauliVec m := fun i => (Fin.cons a (Fin.cons b u' : Fin (r + 1) → PauliVec m) : Fin (r + 2) → PauliVec m) (i.cast hrm.symm)
    let v : Fin m → PauliVec m := fun i => (Fin.cons a' (Fin.cons b' v' : Fin (r + 1) → PauliVec m) : Fin (r + 2) → PauliVec m) (i.cast hrm.symm)
    have h_orth : ∀ k : Fin r,
        symp a (u' k) = 0 ∧ symp a (v' k) = 0 ∧
        symp a' (u' k) = 0 ∧ symp a' (v' k) = 0 ∧
        symp b (u' k) = 0 ∧ symp b (v' k) = 0 ∧
        symp b' (u' k) = 0 ∧ symp b' (v' k) = 0 := fun k =>
      ⟨(hmem' k).1 a (Submodule.subset_span (by simp)), (hmem' k).2 a (Submodule.subset_span (by simp)),
       (hmem' k).1 a' (Submodule.subset_span (by simp)), (hmem' k).2 a' (Submodule.subset_span (by simp)),
       (hmem' k).1 b (Submodule.subset_span (by simp)), (hmem' k).2 b (Submodule.subset_span (by simp)),
       (hmem' k).1 b' (Submodule.subset_span (by simp)), (hmem' k).2 b' (Submodule.subset_span (by simp))⟩
    obtain ⟨g, hg⟩ := exists_sympAut_of_basis u v
      (fun i j => by
        dsimp only [u]
        refine Fin.cases
          (Fin.cases (symp_self a) (Fin.cases hsymp0 (fun k => (h_orth k).1)) (j.cast hrm.symm))
          (Fin.cases
            (Fin.cases (by rw [symp_comm]; exact hsymp0) (Fin.cases (symp_self b) (fun k => (h_orth k).2.2.2.2.1)) (j.cast hrm.symm))
            (fun l => Fin.cases (by rw [symp_comm]; exact (h_orth l).1)
              (Fin.cases (by rw [symp_comm]; exact (h_orth l).2.2.2.2.1) (fun k => huu' l k)) (j.cast hrm.symm)))
          (i.cast hrm.symm))
      (fun i j => by
        dsimp only [v]
        refine Fin.cases
          (Fin.cases (symp_self a') (Fin.cases ha'b' (fun k => (h_orth k).2.2.2.1)) (j.cast hrm.symm))
          (Fin.cases
            (Fin.cases (by rw [symp_comm]; exact ha'b') (Fin.cases (symp_self b') (fun k => (h_orth k).2.2.2.2.2.2.2)) (j.cast hrm.symm))
            (fun l => Fin.cases (by rw [symp_comm]; exact (h_orth l).2.2.2.1)
              (Fin.cases (by rw [symp_comm]; exact (h_orth l).2.2.2.2.2.2.2) (fun k => hvv' l k)) (j.cast hrm.symm)))
          (i.cast hrm.symm))
      (fun i j => by
        dsimp only [u, v]
        have hcast_eq : (i = j) ↔ (i.cast hrm.symm = j.cast hrm.symm) := by
          constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)
        rw [if_congr hcast_eq rfl rfl]
        refine Fin.cases
          (Fin.cases (by simp [ha'1]) (Fin.cases (by simp [Ne.symm (Fin.succ_ne_zero _), hb'1]) (fun k => by simp [Ne.symm (Fin.succ_ne_zero _), (h_orth k).2.1])) (j.cast hrm.symm))
          (Fin.cases
            (Fin.cases (by simp [Fin.succ_ne_zero, ha'2]) (Fin.cases (by simp [hb'2]) (fun k => by
              rw [if_neg (fun h => Fin.succ_ne_zero k (Fin.succ_inj.mp h).symm)]
              exact (h_orth k).2.2.2.2.2.1)) (j.cast hrm.symm))
            (fun l => Fin.cases (by simp [Fin.succ_ne_zero]; rw [symp_comm]; exact (h_orth l).2.2.1)
              (Fin.cases (by simp [Fin.succ_ne_zero]; rw [symp_comm]; exact (h_orth l).2.2.2.2.2.2.1) (fun k => by simp [huv' l k])) (j.cast hrm.symm)))
          (i.cast hrm.symm))
    refine ⟨g, hm, ?_, ?_⟩
    · have h0' := (hg ⟨0, by omega⟩).1
      dsimp only [u] at h0'
      rw [show (⟨0, by omega⟩ : Fin m).cast hrm.symm = (0 : Fin (r + 2)) from Fin.ext rfl] at h0'
      simpa using h0'
    · have h1 := (hg ⟨1, hm⟩).1
      dsimp only [u] at h1
      rw [show (⟨1, hm⟩ : Fin m).cast hrm.symm = Fin.succ (0 : Fin (r + 1)) from Fin.ext rfl] at h1
      simpa using h1
  obtain ⟨g₁, hm, hg₁x, hg₁y⟩ := hcanon x y hx hy hxy h0
  obtain ⟨g₂, _, hg₂x, hg₂y⟩ := hcanon x' y' hx' hy' hxy' h0'
  refine ⟨g₁.symm.trans g₂, ?_, ?_⟩
  · change g₂.equiv (g₁.equiv.symm x) = x'
    rw [← hg₁x, LinearEquiv.symm_apply_apply, hg₂x]
  · change g₂.equiv (g₁.equiv.symm y) = y'
    rw [← hg₁y, LinearEquiv.symm_apply_apply, hg₂y]

/-! ### Part 2: Outer isotropic ensemble and Lemma 1 (`lem:sp-second-moment`) -/

/-- Ensemble of `(m - K)`-dimensional isotropic subspaces of `PauliVec m`. -/
def OuterStab (m K : ℕ) :=
  {T : PauliSubspace m // T ≤ sympDual T ∧ Module.finrank (ZMod 2) T = m - K}

noncomputable instance instFintypeOuterStab (m K : ℕ) : Fintype (OuterStab m K) := by
  haveI : Finite (PauliSubspace m) := Finite.of_injective (SetLike.coe : PauliSubspace m → Set (PauliVec m)) SetLike.coe_injective
  unfold OuterStab
  exact Fintype.ofFinite _

/-- Logical hit set `T^⊥ \ T` for an outer stabilizer `T`. -/
def stabHitSet {m K : ℕ} (T : OuterStab m K) : Set (PauliVec m) :=
  (sympDual T.1 : Set (PauliVec m)) \ (T.1 : Set (PauliVec m))

/-- Action of `SympAut m` on `OuterStab m K`. -/
def mapOuterStab {m K : ℕ} (g : SympAut m) (T : OuterStab m K) : OuterStab m K := by
  refine ⟨T.1.map g.equiv.toLinearMap, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [mem_sympDual_iff]
    rintro _ ⟨v, hv, rfl⟩
    change symp (g.equiv v) (g.equiv u) = 0
    rw [g.map_symp']
    exact mem_sympDual_iff.mp (T.2.1 hu) v hv
  · rw [g.equiv.finrank_map_eq, T.2.2]

lemma mapOuterStab_dual {m K : ℕ} (g : SympAut m) (T : OuterStab m K) :
    sympDual (mapOuterStab g T).1 = (sympDual T.1).map g.equiv.toLinearMap := by
  ext y
  simp only [mem_sympDual_iff, Submodule.mem_map, mapOuterStab]
  constructor
  · intro hy
    refine ⟨g.equiv.symm y, fun u hu => ?_, g.equiv.apply_symm_apply y⟩
    have := hy (g.equiv u) ⟨u, hu, rfl⟩
    have hsym := g.map_symp' u (g.equiv.symm y)
    rw [g.equiv.apply_symm_apply] at hsym
    rw [← hsym]; exact this
  · rintro ⟨x, hx, rfl⟩ _ ⟨u, hu, rfl⟩
    change symp (g.equiv u) (g.equiv x) = 0
    rw [g.map_symp']; exact hx u hu

def outerStabPerm {m K : ℕ} (g : SympAut m) : OuterStab m K ≃ OuterStab m K where
  toFun := mapOuterStab g
  invFun := mapOuterStab g.symm
  left_inv T := Subtype.ext (by
    change (T.1.map g.equiv.toLinearMap).map g.equiv.symm.toLinearMap = T.1
    rw [← Submodule.map_comp, show g.equiv.symm.toLinearMap.comp g.equiv.toLinearMap = LinearMap.id from
      LinearMap.ext fun x => g.equiv.symm_apply_apply x, Submodule.map_id])
  right_inv T := Subtype.ext (by
    change (T.1.map g.equiv.symm.toLinearMap).map g.equiv.toLinearMap = T.1
    rw [← Submodule.map_comp, show g.equiv.toLinearMap.comp g.equiv.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x => g.equiv.apply_symm_apply x, Submodule.map_id])

lemma outerStabPerm_hit_iff {m K : ℕ} (g : SympAut m) (T : OuterStab m K) (x : PauliVec m) :
    g.equiv x ∈ stabHitSet (outerStabPerm g T) ↔ x ∈ stabHitSet T := by
  have hmem (U : PauliSubspace m) : g.equiv x ∈ U.map g.equiv.toLinearMap ↔ x ∈ U := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ => g.equiv.injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  change (g.equiv x ∈ sympDual (mapOuterStab g T).1 ∧ g.equiv x ∉ (mapOuterStab g T).1) ↔
    (x ∈ sympDual T.1 ∧ x ∉ T.1)
  rw [mapOuterStab_dual, hmem]; exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hx => h2 ((hmem T.1).mpr hx)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun hx => h2 ((hmem T.1).mp hx)⟩⟩

lemma outerStab_nonempty {m K : ℕ} (hK : K ≤ m) : Nonempty (OuterStab m K) := by
  -- The first `m - K` pure-X coordinate vectors span an `(m - K)`-dimensional isotropic subspace!
  let T : PauliSubspace m :=
    Submodule.span (ZMod 2) (Set.range (fun i : Fin (m - K) => (Pi.single ⟨i.1, by omega⟩ ((1, 0) : Pauli1) : PauliVec m)))
  have hlin : LinearIndependent (ZMod 2)
      (fun i : Fin (m - K) => (Pi.single ⟨i.1, by omega⟩ ((1, 0) : Pauli1) : PauliVec m)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hi := congrFun hc ⟨i.1, by omega⟩
    have hsum : (∑ j : Fin (m - K), c j • (Pi.single ⟨j.1, by omega⟩ ((1, 0) : Pauli1) : PauliVec m)) ⟨i.1, by omega⟩ =
        (c i, 0) := by
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : (⟨i.1, by omega⟩ : Fin m) ≠ ⟨j.1, by omega⟩ := fun h => hji (Fin.ext (congrArg Fin.val h).symm)
        simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum] at hi
    exact congrArg Prod.fst hi
  refine ⟨⟨T, ?_, ?_⟩⟩
  · intro u hu
    rw [mem_sympDual_iff]
    intro v hv
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        unfold symp
        refine Finset.sum_eq_zero fun l _ => ?_
        dsimp only
        by_cases hli : l = ⟨i.1, by omega⟩
        · by_cases hlj : l = ⟨j.1, by omega⟩
          · rw [Pi.single_apply, Pi.single_apply, if_pos hlj, if_pos hli]; simp [symp1]
          · rw [Pi.single_apply, Pi.single_apply, if_neg hlj, if_pos hli]; simp [symp1]
        · by_cases hlj : l = ⟨j.1, by omega⟩
          · rw [Pi.single_apply, Pi.single_apply, if_pos hlj, if_neg hli]; simp [symp1]
          · rw [Pi.single_apply, Pi.single_apply, if_neg hlj, if_neg hli]; simp [symp1]
      | zero => simp [symp, symp1]
      | add a b _ _ ha hb => rw [symp_add_left, ha, hb, add_zero]
      | smul c a _ ha => rw [symp_smul_left, ha, mul_zero]
    | zero => simp [symp, symp1]
    | add a b _ _ ha hb => rw [symp_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [symp_comm, symp_smul_left, symp_comm, ha, mul_zero]
  · rw [finrank_span_eq_card hlin, Fintype.card_fin]

lemma stabHitSet_card {m K : ℕ} (hK : K ≤ m) (T : OuterStab m K) :
    (Finset.univ.filter fun x : PauliVec m => x ∈ stabHitSet T).card = 2 ^ (m + K) - 2 ^ (m - K) := by
  have hsub : (Finset.univ.filter fun x : PauliVec m => x ∈ T.1) ⊆
      (Finset.univ.filter fun x : PauliVec m => x ∈ sympDual T.1) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2.1 (Finset.mem_filter.mp hx).2⟩
  have heq : (Finset.univ.filter fun x : PauliVec m => x ∈ stabHitSet T) =
      (Finset.univ.filter fun x : PauliVec m => x ∈ sympDual T.1) \
      (Finset.univ.filter fun x : PauliVec m => x ∈ T.1) := by
    ext x; simp [stabHitSet]
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hcT : (Finset.univ.filter fun x : PauliVec m => x ∈ T.1).card = 2 ^ (m - K) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, pauliSubspace_card, T.2.2]
  have hcD : (Finset.univ.filter fun x : PauliVec m => x ∈ sympDual T.1).card = 2 ^ (m + K) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, pauliSubspace_card, sympDual_dim, T.2.2]
    congr 1; omega
  rw [hcT, hcD]

/-- Uniform single-hit probability `p(x) = |{T | x ∈ T^⊥ \ T}| / |OuterStab m K|`. -/
noncomputable def spHitProb (m K : ℕ) (x : PauliVec m) : ℝ :=
  ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card : ℝ) /
    (Fintype.card (OuterStab m K) : ℝ)

/-- Uniform two-hit joint probability `P(x ∈ T^⊥ \ T ∧ y ∈ T^⊥ \ T)`. -/
noncomputable def spJointProb (m K : ℕ) (x y : PauliVec m) : ℝ :=
  ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card : ℝ) /
    (Fintype.card (OuterStab m K) : ℝ)

/-- Uniform conditional second-hit probability `q(y | x) = P(x, y ∈ T^⊥ \ T) / P(x ∈ T^⊥ \ T)`. -/
noncomputable def spCondProb (m K : ℕ) (x y : PauliVec m) : ℝ :=
  spJointProb m K x y / spHitProb m K x

/-- **Lemma 1 (`lem:sp-second-moment`) — Exact `Sp(2m, 𝔽₂)` Hitting Moments:**
for `1 ≤ K < m` and distinct nonzero `x, y ∈ PauliVec m`,
- `p = (2^{m+K} - 2^{m-K}) / (4^m - 1)`,
- `q(y | x) = 2^{K - m}` if `symp x y = 1`,
- `q(y | x) = (2^{m+K-1} - 2^{m-K} - 1) / (2^{2m-1} - 2)` if `symp x y = 0`,
- `q_0 < q_1`, and `(q_1 - p) / p = (1 - 2^{2(K-m)}) / (2^{2K} - 1) < 1 / (2^{2K} - 1)`. -/
theorem sp_second_moment {m K : ℕ} (hK1 : 1 ≤ K) (hKm : K < m)
    {x y : PauliVec m} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    spHitProb m K x = ((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) / ((4 : ℝ) ^ m - 1) ∧
    (symp x y = 1 → spCondProb m K x y = ((2 : ℝ) ^ (m - K))⁻¹) ∧
    (symp x y = 0 → spCondProb m K x y =
      ((2 : ℝ) ^ (m + K - 1) - (2 : ℝ) ^ (m - K) - 1) / ((2 : ℝ) ^ (2 * m - 1) - 2)) ∧
    ((2 : ℝ) ^ (m + K - 1) - (2 : ℝ) ^ (m - K) - 1) / ((2 : ℝ) ^ (2 * m - 1) - 2) <
      ((2 : ℝ) ^ (m - K))⁻¹ ∧
    (((2 : ℝ) ^ (m - K))⁻¹ - ((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) / ((4 : ℝ) ^ m - 1)) /
      (((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) / ((4 : ℝ) ^ m - 1)) =
      (1 - ((2 : ℝ) ^ (2 * (m - K)))⁻¹) / ((2 : ℝ) ^ (2 * K) - 1) ∧
    (1 - ((2 : ℝ) ^ (2 * (m - K)))⁻¹) / ((2 : ℝ) ^ (2 * K) - 1) <
      1 / ((2 : ℝ) ^ (2 * K) - 1) := by
  haveI : Nonempty (OuterStab m K) := outerStab_nonempty (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card (OuterStab m K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Part A: Exact single-hit count via double counting + `Sp(2m, 𝔽₂)` transitivity:
  have hsingle_inv : ∀ a b : PauliVec m, a ≠ 0 → b ≠ 0 →
      (Finset.univ.filter fun T : OuterStab m K => a ∈ stabHitSet T).card =
      (Finset.univ.filter fun T : OuterStab m K => b ∈ stabHitSet T).card := by
    intro a b ha hb
    obtain ⟨g, hgab⟩ := exists_sympAut_single ha hb
    refine Finset.card_bij (fun T _ => outerStabPerm g T)
      (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hgab, outerStabPerm_hit_iff]; exact (Finset.mem_filter.mp hT).2⟩)
      (fun _ _ _ _ h => (outerStabPerm g).injective h)
      (fun T hT => ⟨(outerStabPerm g).symm T,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hT).2
          rw [← hgab, ← (outerStabPerm g).apply_symm_apply T, outerStabPerm_hit_iff] at this
          exact this⟩,
        (outerStabPerm g).apply_symm_apply T⟩)
  set Vnz : Finset (PauliVec m) := Finset.univ.filter fun v : PauliVec m => v ≠ 0
  have hVnz_card : Vnz.card = 4 ^ m - 1 := by
    have heq : Vnz = Finset.univ.erase (0 : PauliVec m) := by ext v; simp [Vnz]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Fintype.card (PauliVec m) = 4 ^ m := by
      simp [PauliVec, Pauli1, Fintype.card_pi, ZMod.card]
    rw [hcard]
  have hdouble1 : Vnz.card * (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card =
      Fintype.card (OuterStab m K) * (2 ^ (m + K) - 2 ^ (m - K)) := by
    have hl : ∑ v ∈ Vnz, (Finset.univ.filter fun T : OuterStab m K => v ∈ stabHitSet T).card =
        Vnz.card * (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card := by
      calc _ = ∑ _v ∈ Vnz, (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card :=
            Finset.sum_congr rfl fun v hv => hsingle_inv v x (Finset.mem_filter.mp hv).2 hx
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    rw [← hl]
    have hswap : ∑ v ∈ Vnz, (Finset.univ.filter fun T : OuterStab m K => v ∈ stabHitSet T).card =
        ∑ T : OuterStab m K, (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = 0
      · subst hv; have h0 : (0 : PauliVec m) ∉ stabHitSet T := fun h => h.2 T.1.zero_mem
        simp [h0]
      · simp [hv]
    rw [hswap]
    simp_rw [stabHitSet_card (by omega : K ≤ m)]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hp_eq : spHitProb m K x = ((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) / ((4 : ℝ) ^ m - 1) := by
    unfold spHitProb
    have h4m : (1 : ℕ) ≤ 4 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h2le : 2 ^ (m - K) ≤ 2 ^ (m + K) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : ((4 : ℝ) ^ m - 1) * ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card : ℝ) =
        (Fintype.card (OuterStab m K) : ℝ) * ((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) := by
      have h1 : (Vnz.card : ℝ) * ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T).card : ℝ) =
          (Fintype.card (OuterStab m K) : ℝ) * ((2 ^ (m + K) - 2 ^ (m - K) : ℕ) : ℝ) := by exact_mod_cast hdouble1
      rw [hVnz_card, Nat.cast_sub h4m, Nat.cast_sub h2le] at h1
      push_cast at h1; exact h1
    have hden : (0 : ℝ) < (4 : ℝ) ^ m - 1 := by
      have : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
      linarith
    rw [div_eq_div_iff hN_pos.ne' hden.ne']; linarith
  -- Part B: Exact fiber counts for fixed `T` with `x ∈ stabHitSet T`:
  have hfiber : ∀ T : OuterStab m K, x ∈ stabHitSet T →
      (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ symp x v = 1).card = 2 ^ (m + K - 1) ∧
      (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ v ≠ x ∧ symp x v = 0).card =
        2 ^ (m + K - 1) - 2 ^ (m - K) - 1 := by
    intro T hxT
    -- Functional `ℓ_x : sympDual T.1 →ₗ[ZMod 2] ZMod 2` is nonzero since `x ∉ T = (T^⊥)^⊥`:
    let ℓ : sympDual T.1 →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => symp x v.1
        map_add' := fun u v => symp_add_right x u.1 v.1
        map_smul' := fun c v => by
          change symp x (c • v.1) = c • symp x v.1
          rw [symp_comm, symp_smul_left, symp_comm]; simp [smul_eq_mul] }
    have hℓ_ne : ℓ ≠ 0 := by
      intro h0
      have hx_in_TT : x ∈ sympDual (sympDual T.1) := by
        rw [mem_sympDual_iff]
        intro v hv
        have := congrFun (congrArg DFunLike.coe h0) ⟨v, hv⟩
        change symp x v = 0 at this; rwa [symp_comm] at this
      rw [sympDual_sympDual] at hx_in_TT
      exact hxT.2 hx_in_TT
    have hℓ_surj : Function.Surjective ℓ := by
      intro b
      rcases zmod2_cases b with rfl | rfl
      · exact ⟨0, map_zero ℓ⟩
      · have hex : ∃ v : sympDual T.1, ℓ v ≠ 0 := by
          by_contra hall; push_neg at hall; exact hℓ_ne (LinearMap.ext hall)
        obtain ⟨v, hv⟩ := hex
        rcases zmod2_cases (ℓ v) with h | h
        · exact absurd h hv
        · exact ⟨v, h⟩
    have hD_dim : Module.finrank (ZMod 2) (sympDual T.1) = m + K := by
      rw [sympDual_dim, T.2.2]; omega
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ℓ) = m + K - 1 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
      rw [LinearMap.range_eq_top.mpr hℓ_surj, finrank_top, Module.finrank_self, hD_dim] at hrn; omega
    have hker_card : (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 0).card =
        2 ^ (m + K - 1) := by
      have h1 : (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 0).card =
          Fintype.card (LinearMap.ker ℓ) := by
        refine Finset.card_bij (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2.1⟩, (Finset.mem_filter.mp hv).2.2⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg (fun z => z.1.1) h)
          (fun z _ => ⟨z.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.1.2, z.2⟩, rfl⟩)
      rw [h1, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_dim]
    have hD_card : (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1).card = 2 ^ (m + K) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, pauliSubspace_card, hD_dim]
    -- Every `v ∈ T^⊥` with `symp x v = 1` automatically satisfies `v ∉ T` (since `x ∈ T^⊥`):
    have h1_eq : (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ symp x v = 1) =
        (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, stabHitSet, Set.mem_diff, SetLike.mem_coe]
      constructor
      · rintro ⟨⟨hvD, _⟩, hv1⟩; exact ⟨hvD, hv1⟩
      · rintro ⟨hvD, hv1⟩
        refine ⟨⟨hvD, fun hvT => ?_⟩, hv1⟩
        have := mem_sympDual_iff.mp hxT.1 v hvT; rw [symp_comm] at this; rw [this] at hv1; exact absurd hv1 (by decide)
    have h1_card : (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ symp x v = 1).card = 2 ^ (m + K - 1) := by
      rw [h1_eq]
      have hdisj : Disjoint
          (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 0)
          (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 1) :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0.2] at h1; exact absurd h1.2 (by decide)
      have hunion : (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 0) ∪
          (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 1) =
          (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1) := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; rcases zmod2_cases (symp x v) with h0 | h1
          · left; exact ⟨h, h0⟩
          · right; exact ⟨h, h1⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, hD_card, hker_card] at hsum
      have hpow : 2 ^ (m + K) = 2 ^ (m + K - 1) + 2 ^ (m + K - 1) := by
        have h1 : m + K = (m + K - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, mul_two]
      omega
    -- For `symp x v = 0`: `T ⊆ ker ℓ` and `x ∈ ker ℓ \ T`:
    have h0_card : (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ v ≠ x ∧ symp x v = 0).card =
        2 ^ (m + K - 1) - 2 ^ (m - K) - 1 := by
      have hT_sub : (Finset.univ.filter fun v : PauliVec m => v ∈ T.1) ⊆
          (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 0) := by
        intro v hv
        have hvT := (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.2.1 hvT, by rw [symp_comm]; exact mem_sympDual_iff.mp hxT.1 v hvT⟩
      have hx_in : x ∈ (Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 0) \
          (Finset.univ.filter fun v : PauliVec m => v ∈ T.1) := by
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, symp_self]
        exact ⟨⟨SetLike.mem_coe.mp hxT.1, trivial⟩, fun h => hxT.2 (SetLike.mem_coe.mpr h)⟩
      have heq : (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ v ≠ x ∧ symp x v = 0) =
          ((Finset.univ.filter fun v : PauliVec m => v ∈ sympDual T.1 ∧ symp x v = 0) \
            (Finset.univ.filter fun v : PauliVec m => v ∈ T.1)).erase x := by
        ext v; simp [stabHitSet, and_assoc, and_comm, and_left_comm]
      have hcT : (Finset.univ.filter fun v : PauliVec m => v ∈ T.1).card = 2 ^ (m - K) := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, pauliSubspace_card, T.2.2]
      rw [heq, Finset.card_erase_of_mem hx_in, Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hker_card, hcT]
    exact ⟨h1_card, h0_card⟩
  -- Part C: Compute `spCondProb` for `symp x y = 1` and `symp x y = 0` by double counting over `T` hitting `x`:
  set Tx := Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T
  have hTx_pos : (0 : ℝ) < (Tx.card : ℝ) := by
    have hp_pos : 0 < spHitProb m K x := by
      rw [hp_eq]
      apply div_pos
      · have : (2 : ℝ) ^ (m - K) < (2 : ℝ) ^ (m + K) := pow_lt_pow_right₀ (by norm_num) (by omega)
        linarith
      · have : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega)
        linarith
    unfold spHitProb at hp_pos
    exact (div_pos_iff_of_pos_right hN_pos).mp hp_pos
  have hq1 : symp x y = 1 → spCondProb m K x y = ((2 : ℝ) ^ (m - K))⁻¹ := by
    intro hxy1
    -- All `v` with `symp x v = 1` have the same joint hit count with `x`:
    set S1 := Finset.univ.filter fun v : PauliVec m => symp x v = 1
    have hS1_card : S1.card = 2 ^ (2 * m - 1) := by
      let ℓx : PauliVec m →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun v => symp x v
          map_add' := fun u v => symp_add_right x u v
          map_smul' := fun c v => by rw [symp_comm, symp_smul_left, symp_comm]; simp [smul_eq_mul] }
      have hsurj : Function.Surjective ℓx := by
        intro b; rcases zmod2_cases b with rfl | rfl
        · exact ⟨0, map_zero ℓx⟩
        · exact ⟨y, hxy1⟩
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ℓx) = 2 * m - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ℓx
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, finrank_pauliVec] at hrn; omega
      have hker_card : (Finset.univ.filter fun v : PauliVec m => symp x v = 0).card = 2 ^ (2 * m - 1) := by
        have h1 : (Finset.univ.filter fun v : PauliVec m => symp x v = 0).card = Fintype.card (LinearMap.ker ℓx) := by
          refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
        rw [h1, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_dim]
      have hdisj : Disjoint (Finset.univ.filter fun v : PauliVec m => symp x v = 0) S1 :=
        Finset.disjoint_filter.mpr fun _ _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
      have hunion : (Finset.univ.filter fun v : PauliVec m => symp x v = 0) ∪ S1 = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S1]
        exact zmod2_cases (symp x v)
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, hker_card] at hsum
      have hcard : Fintype.card (PauliVec m) = 2 ^ (2 * m) := by
        rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_pauliVec]
      have hpow : 2 ^ (2 * m) = 2 ^ (2 * m - 1) + 2 ^ (2 * m - 1) := by
        have h1 : 2 * m = (2 * m - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ, mul_two]
      omega
    have hinv1 : ∀ v ∈ S1,
        (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ v ∈ stabHitSet T).card =
        (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card := by
      intro v hv
      obtain ⟨g, hgx, hgv⟩ := exists_sympAut_pair_one (Finset.mem_filter.mp hv).2 hxy1
      refine Finset.card_bij (fun T _ => outerStabPerm g T)
        (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hgx, ← hgv, outerStabPerm_hit_iff, outerStabPerm_hit_iff]
          exact (Finset.mem_filter.mp hT).2⟩)
        (fun _ _ _ _ h => (outerStabPerm g).injective h)
        (fun T hT => ⟨(outerStabPerm g).symm T,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hT).2
            rw [← hgx, ← hgv, ← (outerStabPerm g).apply_symm_apply T, outerStabPerm_hit_iff, outerStabPerm_hit_iff] at this
            exact this⟩,
          (outerStabPerm g).apply_symm_apply T⟩)
    have hdouble : S1.card * (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card =
        Tx.card * 2 ^ (m + K - 1) := by
      have hl : ∑ v ∈ S1, (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ v ∈ stabHitSet T).card =
          S1.card * (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card := by
        calc _ = ∑ _v ∈ S1, (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card :=
              Finset.sum_congr rfl hinv1
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      rw [← hl]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hr : ∑ T : OuterStab m K, ∑ v ∈ S1, (if x ∈ stabHitSet T ∧ v ∈ stabHitSet T then 1 else 0) =
          ∑ T ∈ Tx, (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ symp x v = 1).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hT : x ∈ stabHitSet T
        · rw [if_pos hT, Finset.card_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases h1 : symp x v = 1 <;> by_cases h2 : v ∈ stabHitSet T <;> simp [hT, h1, h2]
        · rw [if_neg hT]
          refine Finset.sum_eq_zero fun v _ => by simp [hT]
      rw [hr]
      calc ∑ T ∈ Tx, (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ symp x v = 1).card
          = ∑ _T ∈ Tx, 2 ^ (m + K - 1) := Finset.sum_congr rfl fun T hT => (hfiber T (Finset.mem_filter.mp hT).2).1
        _ = Tx.card * 2 ^ (m + K - 1) := by rw [Finset.sum_const, smul_eq_mul]
    unfold spCondProb spJointProb spHitProb
    rw [div_div_div_cancel_right₀ hN_pos.ne']
    have hcast : (2 : ℝ) ^ (2 * m - 1) *
        ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card : ℝ) =
        (Tx.card : ℝ) * (2 : ℝ) ^ (m + K - 1) := by
      have h1 : (S1.card : ℝ) *
          ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card : ℝ) =
          (Tx.card : ℝ) * ((2 ^ (m + K - 1) : ℕ) : ℝ) := by exact_mod_cast hdouble
      rw [hS1_card] at h1; push_cast at h1; exact h1
    have hpow : (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ (m + K - 1) * (2 : ℝ) ^ (m - K) := by
      rw [← pow_add]; congr 1; omega
    rw [div_eq_iff hTx_pos.ne']
    have h2ne : (2 : ℝ) ^ (m + K - 1) ≠ 0 := by positivity
    have h2mk : (2 : ℝ) ^ (m - K) ≠ 0 := by positivity
    rw [hpow] at hcast
    have hmul : (2 : ℝ) ^ (m - K) * ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card : ℝ) =
        (Tx.card : ℝ) := by
      apply mul_left_cancel₀ h2ne
      linarith
    field_simp [h2mk]
    linarith
  have hq0 : symp x y = 0 → spCondProb m K x y =
      ((2 : ℝ) ^ (m + K - 1) - (2 : ℝ) ^ (m - K) - 1) / ((2 : ℝ) ^ (2 * m - 1) - 2) := by
    intro hxy0
    set S0 := Finset.univ.filter fun v : PauliVec m => v ≠ 0 ∧ v ≠ x ∧ symp x v = 0
    have hS0_card : S0.card = 2 ^ (2 * m - 1) - 2 := by
      let ℓx : PauliVec m →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun v => symp x v
          map_add' := fun u v => symp_add_right x u v
          map_smul' := fun c v => by rw [symp_comm, symp_smul_left, symp_comm]; simp [smul_eq_mul] }
      have hsurj : Function.Surjective ℓx := by
        intro b; rcases zmod2_cases b with rfl | rfl
        · exact ⟨0, map_zero ℓx⟩
        · have hex : ∃ w : PauliVec m, symp x w ≠ 0 := by
            by_contra hall; push_neg at hall; exact hx ((sympForm_nondegenerate m).1 x hall)
          obtain ⟨w, hw⟩ := hex
          rcases zmod2_cases (symp x w) with h | h
          · exact absurd h hw
          · exact ⟨w, h⟩
      have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ℓx) = 2 * m - 1 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker ℓx
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, finrank_pauliVec] at hrn; omega
      have hker_card : (Finset.univ.filter fun v : PauliVec m => symp x v = 0).card = 2 ^ (2 * m - 1) := by
        have h1 : (Finset.univ.filter fun v : PauliVec m => symp x v = 0).card = Fintype.card (LinearMap.ker ℓx) := by
          refine Finset.card_bij (fun v hv => ⟨v, (Finset.mem_filter.mp hv).2⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun z _ => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩)
        rw [h1, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, hker_dim]
      have heq : S0 = ((Finset.univ.filter fun v : PauliVec m => symp x v = 0).erase 0).erase x := by
        ext v; simp [S0, and_assoc, and_comm, and_left_comm]
      have h0in : (0 : PauliVec m) ∈ Finset.univ.filter fun v : PauliVec m => symp x v = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [symp, symp1]⟩
      have hxin : x ∈ (Finset.univ.filter fun v : PauliVec m => symp x v = 0).erase 0 := by
        simp [hx, symp_self]
      rw [heq, Finset.card_erase_of_mem hxin, Finset.card_erase_of_mem h0in, hker_card]; omega
    have hinv0 : ∀ v ∈ S0,
        (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ v ∈ stabHitSet T).card =
        (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card := by
      intro v hv
      obtain ⟨hv0, hvx, hxv0⟩ := (Finset.mem_filter.mp hv).2
      obtain ⟨g, hgx, hgv⟩ := exists_sympAut_pair_zero hx hv0 hvx.symm hxv0 hx hy hxy hxy0
      refine Finset.card_bij (fun T _ => outerStabPerm g T)
        (fun T hT => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← hgx, ← hgv, outerStabPerm_hit_iff, outerStabPerm_hit_iff]
          exact (Finset.mem_filter.mp hT).2⟩)
        (fun _ _ _ _ h => (outerStabPerm g).injective h)
        (fun T hT => ⟨(outerStabPerm g).symm T,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hT).2
            rw [← hgx, ← hgv, ← (outerStabPerm g).apply_symm_apply T, outerStabPerm_hit_iff, outerStabPerm_hit_iff] at this
            exact this⟩,
          (outerStabPerm g).apply_symm_apply T⟩)
    have hdouble : S0.card * (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card =
        Tx.card * (2 ^ (m + K - 1) - 2 ^ (m - K) - 1) := by
      have hl : ∑ v ∈ S0, (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ v ∈ stabHitSet T).card =
          S0.card * (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card := by
        calc _ = ∑ _v ∈ S0, (Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card :=
              Finset.sum_congr rfl hinv0
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      rw [← hl]
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hr : ∑ T : OuterStab m K, ∑ v ∈ S0, (if x ∈ stabHitSet T ∧ v ∈ stabHitSet T then 1 else 0) =
          ∑ T ∈ Tx, (Finset.univ.filter fun v : PauliVec m => v ∈ stabHitSet T ∧ v ≠ x ∧ symp x v = 0).card := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ => ?_
        by_cases hT : x ∈ stabHitSet T
        · rw [if_pos hT, Finset.card_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv0 : v = 0
          · subst hv0; have : (0 : PauliVec m) ∉ stabHitSet T := fun h => h.2 T.1.zero_mem
            simp [this]
          · by_cases h1 : v ≠ x <;> by_cases h2 : symp x v = 0 <;> by_cases h3 : v ∈ stabHitSet T <;>
              simp [hT, hv0, h1, h2, h3]
        · rw [if_neg hT]
          refine Finset.sum_eq_zero fun v _ => by simp [hT]
      rw [hr]
      calc _ = ∑ _T ∈ Tx, (2 ^ (m + K - 1) - 2 ^ (m - K) - 1) :=
            Finset.sum_congr rfl fun T hT => (hfiber T (Finset.mem_filter.mp hT).2).2
        _ = Tx.card * (2 ^ (m + K - 1) - 2 ^ (m - K) - 1) := by rw [Finset.sum_const, smul_eq_mul]
    unfold spCondProb spJointProb spHitProb
    rw [div_div_div_cancel_right₀ hN_pos.ne']
    have h2m1_ge2 : 2 ≤ 2 ^ (2 * m - 1) := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (2 * m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmk_le : 2 ^ (m - K) + 1 ≤ 2 ^ (m + K - 1) := by
      have h1 : 2 ^ (m - K) * 2 ≤ 2 ^ (m + K - 1) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1 ≤ 2 ^ (m - K) := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hcast : ((2 : ℝ) ^ (2 * m - 1) - 2) *
        ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card : ℝ) =
        (Tx.card : ℝ) * ((2 : ℝ) ^ (m + K - 1) - (2 : ℝ) ^ (m - K) - 1) := by
      have h1 : (S0.card : ℝ) *
          ((Finset.univ.filter fun T : OuterStab m K => x ∈ stabHitSet T ∧ y ∈ stabHitSet T).card : ℝ) =
          (Tx.card : ℝ) * ((2 ^ (m + K - 1) - 2 ^ (m - K) - 1 : ℕ) : ℝ) := by exact_mod_cast hdouble
      rw [hS0_card, Nat.cast_sub h2m1_ge2, Nat.cast_sub (by omega : 1 ≤ 2 ^ (m + K - 1) - 2 ^ (m - K)),
        Nat.cast_sub (by omega : 2 ^ (m - K) ≤ 2 ^ (m + K - 1))] at h1
      push_cast at h1; exact h1
    have hden0 : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) - 2 := by
      have : (2 : ℝ) < (2 : ℝ) ^ (2 * m - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ < 2 ^ (2 * m - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [div_eq_div_iff hTx_pos.ne' hden0.ne']; linarith
  -- Part D: Algebraic inequalities `q_0 < q_1` and `(q_1 - p)/p = (1 - 2^{2(K-m)})/(2^{2K} - 1) < 1/(2^{2K} - 1)`:
  have hq0_lt_q1 : ((2 : ℝ) ^ (m + K - 1) - (2 : ℝ) ^ (m - K) - 1) / ((2 : ℝ) ^ (2 * m - 1) - 2) <
      ((2 : ℝ) ^ (m - K))⁻¹ := by
    have hden0 : (0 : ℝ) < (2 : ℝ) ^ (2 * m - 1) - 2 := by
      have : (2 : ℝ) < (2 : ℝ) ^ (2 * m - 1) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ < 2 ^ (2 * m - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [div_lt_iff₀ hden0]
    have hpow : (2 : ℝ) ^ (2 * m - 1) * ((2 : ℝ) ^ (m - K))⁻¹ = (2 : ℝ) ^ (m + K - 1) := by
      have h1 : (2 : ℝ) ^ (2 * m - 1) = (2 : ℝ) ^ (m + K - 1) * (2 : ℝ) ^ (m - K) := by
        rw [← pow_add]; congr 1; omega
      rw [h1]; field_simp [(by positivity : (2 : ℝ) ^ (m - K) ≠ 0)]
    have h2inv : 2 * ((2 : ℝ) ^ (m - K))⁻¹ ≤ 1 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (m - K) := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (m - K) := pow_le_pow_right₀ (by norm_num) (by omega)
      rw [mul_comm, ← div_eq_inv_mul, div_le_one (by positivity)]; exact this
    have h2mk_pos : (0 : ℝ) < (2 : ℝ) ^ (m - K) := by positivity
    linarith [show ((2 : ℝ) ^ (2 * m - 1) - 2) * ((2 : ℝ) ^ (m - K))⁻¹ =
      (2 : ℝ) ^ (m + K - 1) - 2 * ((2 : ℝ) ^ (m - K))⁻¹ by rw [sub_mul, hpow]]
  have hratio_eq : (((2 : ℝ) ^ (m - K))⁻¹ - ((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) / ((4 : ℝ) ^ m - 1)) /
      (((2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K)) / ((4 : ℝ) ^ m - 1)) =
      (1 - ((2 : ℝ) ^ (2 * (m - K)))⁻¹) / ((2 : ℝ) ^ (2 * K) - 1) := by
    have h4m : (4 : ℝ) ^ m = (2 : ℝ) ^ (m + K) * (2 : ℝ) ^ (m - K) := by
      have h1 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
      rw [h1, ← pow_add]; congr 1; omega
    have h2mK : (2 : ℝ) ^ (m + K) = (2 : ℝ) ^ (2 * K) * (2 : ℝ) ^ (m - K) := by
      rw [← pow_add]; congr 1; omega
    have h2sq : (2 : ℝ) ^ (2 * (m - K)) = ((2 : ℝ) ^ (m - K)) ^ 2 := by rw [mul_comm, pow_mul]
    have hden1 : (4 : ℝ) ^ m - 1 ≠ 0 := by
      have : (1 : ℝ) < (4 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega); linarith
    have hden2 : (2 : ℝ) ^ (m + K) - (2 : ℝ) ^ (m - K) ≠ 0 := by
      have : (2 : ℝ) ^ (m - K) < (2 : ℝ) ^ (m + K) := pow_lt_pow_right₀ (by norm_num) (by omega); linarith
    have hden3 : (2 : ℝ) ^ (2 * K) - 1 ≠ 0 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (2 * K) := one_lt_pow₀ (by norm_num) (by omega); linarith
    have h2ne : (2 : ℝ) ^ (m - K) ≠ 0 := by positivity
    set A : ℝ := (2 : ℝ) ^ (m - K)
    set B : ℝ := (2 : ℝ) ^ (2 * K)
    have h4m_eq : (4 : ℝ) ^ m = B * A ^ 2 := by rw [h4m, h2mK]; ring
    have h2mK_eq : (2 : ℝ) ^ (m + K) = B * A := h2mK
    have h2sq_eq : (2 : ℝ) ^ (2 * (m - K)) = A ^ 2 := h2sq
    rw [h4m_eq, h2mK_eq, h2sq_eq]
    have hA : A ≠ 0 := h2ne
    have hBA : B * A - A ≠ 0 := by rwa [← h2mK_eq]
    have hBA2 : B * A ^ 2 - 1 ≠ 0 := by rwa [← h4m_eq]
    have hB1 : B - 1 ≠ 0 := hden3
    rw [div_eq_div_iff (div_ne_zero hBA hBA2) hB1]
    have h1 : A⁻¹ - (B * A - A) / (B * A ^ 2 - 1) = (A ^ 2 - 1) / (A * (B * A ^ 2 - 1)) := by
      rw [inv_eq_one_div, div_sub_div _ _ hA hBA2]
      congr 1; ring
    have h2 : 1 - (A ^ 2)⁻¹ = (A ^ 2 - 1) / A ^ 2 := by
      rw [inv_eq_one_div, sub_div' (pow_ne_zero 2 hA)]; ring
    rw [h1, h2]
    field_simp [hA, hBA2]
  have hratio_lt : (1 - ((2 : ℝ) ^ (2 * (m - K)))⁻¹) / ((2 : ℝ) ^ (2 * K) - 1) <
      1 / ((2 : ℝ) ^ (2 * K) - 1) := by
    have hden : (0 : ℝ) < (2 : ℝ) ^ (2 * K) - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ (2 * K) := one_lt_pow₀ (by norm_num) (by omega); linarith
    exact div_lt_div_of_pos_right (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * (m - K)))]) hden
  exact ⟨hp_eq, hq1, hq0, hq0_lt_q1, hratio_eq, hratio_lt⟩

/-! ### Part 3: Theorem 1(4) (`thm:stab-gf` Part 4) and Corollary 1 (`cor:singleton-rains`) -/

/-- **Theorem 1(4) (`thm:stab-gf` Part 4) — Random-Isotropic-Subspace Converse Bound:**
for any `k ≥ 1`, `1 ≤ k' ≤ k`, `d ≥ 0`, and any weight function `w : PauliVec k → ℕ` with `w 0 = 0`
(representing `cosetWeight` on `D / S ≅ PauliVec k`): if every `(k - k')`-dimensional isotropic
subspace `T` of `PauliVec k` hits some nonzero vector of weight `≤ d` (i.e. no lifted `[[n, k']]`
stabilizer code has distance `≥ d + 1`), then `N_{≤ d} = |{x ≠ 0 | w x ≤ d}|` satisfies
`N_{≤ d} ≥ (4^k - 1) / (2^{k+k'} - 2^{k-k'}) ≥ 2^{k - k'}` and
`∑_x z^{w x} ≥ 1 + ((4^k - 1) / (2^{k+k'} - 2^{k-k'})) * z^d`. -/
theorem stab_random_isotropic_converse {k k' d : ℕ} (hk'1 : 1 ≤ k') (hk'k : k' ≤ k)
    (w : PauliVec k → ℕ) (hw0 : w 0 = 0)
    (hno_code : ∀ T : OuterStab k k', ∃ x ∈ stabHitSet T, w x ≤ d)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    let Wd : Finset (PauliVec k) := Finset.univ.filter fun x => x ≠ 0 ∧ w x ≤ d
    ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) ≤ (Wd.card : ℝ) ∧
    (2 : ℝ) ^ (k - k') ≤ ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) ∧
    1 + ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) * z ^ d ≤
      ∑ x : PauliVec k, z ^ w x := by
  intro Wd
  haveI : Nonempty (OuterStab k k') := outerStab_nonempty hk'k
  have hN_pos : (0 : ℝ) < (Fintype.card (OuterStab k k') : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Exact single-hit probability `p = (2^{k+k'} - 2^{k-k'}) / (4^k - 1)` for ALL `1 ≤ k' ≤ k`:
  have hp_val : ∀ x : PauliVec k, x ≠ 0 →
      spHitProb k k' x = ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) / ((4 : ℝ) ^ k - 1) := by
    intro x hx
    rcases eq_or_lt_of_le hk'k with rfl | hlt
    · -- `k' = k`: every `T` has `dim T = 0`, so `T = ⊥` and `stabHitSet T = {0}ᶜ`, hence `p = 1`:
      have hall : ∀ T : OuterStab k' k', x ∈ stabHitSet T := fun T => by
        have hT0 : T.1 = ⊥ := Submodule.finrank_eq_zero.mp (by simpa using T.2.2)
        refine ⟨?_, by rw [hT0]; exact hx⟩
        rw [hT0]; exact SetLike.mem_coe.mpr (mem_sympDual_iff.mpr fun u hu => by
          rw [(Submodule.mem_bot (ZMod 2)).mp hu]; simp [symp, symp1])
      unfold spHitProb
      have hfilt : (Finset.univ.filter fun T : OuterStab k' k' => x ∈ stabHitSet T) = Finset.univ := by
        ext T; simp [hall T]
      rw [hfilt, Finset.card_univ, div_self hN_pos.ne']
      have h4k : (4 : ℝ) ^ k' = (2 : ℝ) ^ (k' + k') := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, two_mul]
      have hne : (4 : ℝ) ^ k' - 1 ≠ 0 := by
        have : (1 : ℝ) < (4 : ℝ) ^ k' := one_lt_pow₀ (by norm_num) (by omega); linarith
      rw [Nat.sub_self, pow_zero, ← h4k, div_self hne]
    · -- Use `sp_second_moment`? Need another `y ≠ x`, which exists since `k ≥ 2` when `k' < k`:
      have hk2 : 2 ≤ k := by omega
      have hex_y : ∃ y : PauliVec k, y ≠ 0 ∧ x ≠ y := by
        have hcard : 4 ≤ Fintype.card (PauliVec k) := by
          have : Fintype.card (PauliVec k) = 4 ^ k := by simp [PauliVec, Pauli1, Fintype.card_pi, ZMod.card]
          rw [this]; calc 4 = 4 ^ 1 := (pow_one 4).symm
            _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hne : (Finset.univ.erase (0 : PauliVec k) |>.erase x).Nonempty := by
          apply Finset.card_pos.mp
          have h1 := Finset.card_erase_le (s := Finset.univ.erase (0 : PauliVec k)) (a := x)
          have h2 : (Finset.univ.erase (0 : PauliVec k)).card = Fintype.card (PauliVec k) - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          have h3 : (Finset.univ.erase (0 : PauliVec k) |>.erase x).card ≥ (Finset.univ.erase (0 : PauliVec k)).card - 1 := by
            by_cases h : x ∈ Finset.univ.erase (0 : PauliVec k)
            · rw [Finset.card_erase_of_mem h]
            · rw [Finset.erase_eq_of_notMem h]; omega
          omega
        obtain ⟨y, hy⟩ := hne
        exact ⟨y, (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1, (Finset.mem_erase.mp hy).1.symm⟩
      obtain ⟨y, hy, hxy⟩ := hex_y
      exact (sp_second_moment hk'1 hlt hx hy hxy).1
  -- Double count `1 ≤ E[|Wd ∩ stabHitSet T|] = p * |Wd|`:
  have hsum_ge : (Fintype.card (OuterStab k k') : ℝ) ≤
      ∑ T : OuterStab k k', ((Wd.filter fun x => x ∈ stabHitSet T).card : ℝ) := by
    calc (Fintype.card (OuterStab k k') : ℝ) = ∑ _T : OuterStab k k', (1 : ℝ) := by simp
      _ ≤ ∑ T : OuterStab k k', ((Wd.filter fun x => x ∈ stabHitSet T).card : ℝ) := by
        refine Finset.sum_le_sum fun T _ => ?_
        obtain ⟨x, hxT, hwx⟩ := hno_code T
        have hx0 : x ≠ 0 := fun h => hxT.2 (h.symm ▸ T.1.zero_mem)
        have hmem : x ∈ Wd.filter fun x => x ∈ stabHitSet T :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0, hwx⟩, hxT⟩
        exact_mod_cast Finset.one_le_card.mpr ⟨x, hmem⟩
  have hswap : ∑ T : OuterStab k k', ((Wd.filter fun x => x ∈ stabHitSet T).card : ℝ) =
      (Fintype.card (OuterStab k k') : ℝ) *
        (((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) / ((4 : ℝ) ^ k - 1)) * (Wd.card : ℝ) := by
    have hnat : ∑ T : OuterStab k k', (Wd.filter fun x => x ∈ stabHitSet T).card =
        ∑ x ∈ Wd, (Finset.univ.filter fun T : OuterStab k k' => x ∈ stabHitSet T).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    have hcast : ∑ T : OuterStab k k', ((Wd.filter fun x => x ∈ stabHitSet T).card : ℝ) =
        ∑ x ∈ Wd, ((Finset.univ.filter fun T : OuterStab k k' => x ∈ stabHitSet T).card : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    have hterm : ∀ x ∈ Wd, ((Finset.univ.filter fun T : OuterStab k k' => x ∈ stabHitSet T).card : ℝ) =
        (Fintype.card (OuterStab k k') : ℝ) * (((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) / ((4 : ℝ) ^ k - 1)) := by
      intro x hx
      have hp := hp_val x (Finset.mem_filter.mp hx).2.1
      unfold spHitProb at hp
      rw [← hp, mul_div_cancel₀ _ hN_pos.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hswap] at hsum_ge
  have hp_pos : 0 < ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) / ((4 : ℝ) ^ k - 1) := by
    apply div_pos
    · have : (2 : ℝ) ^ (k - k') < (2 : ℝ) ^ (k + k') := pow_lt_pow_right₀ (by norm_num) (by omega); linarith
    · have : (1 : ℝ) < (4 : ℝ) ^ k := one_lt_pow₀ (by norm_num) (by omega); linarith
  have h1 : ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) ≤ (Wd.card : ℝ) := by
    have hmul : 1 ≤ (((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) / ((4 : ℝ) ^ k - 1)) * (Wd.card : ℝ) := by
      have h' : (Fintype.card (OuterStab k k') : ℝ) * 1 ≤
          (Fintype.card (OuterStab k k') : ℝ) *
            ((((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) / ((4 : ℝ) ^ k - 1)) * (Wd.card : ℝ)) := by linarith
      exact le_of_mul_le_mul_left h' hN_pos
    have hinv : ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) =
        (((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) / ((4 : ℝ) ^ k - 1))⁻¹ := by rw [inv_div]
    rw [hinv, inv_le_iff_one_le_mul₀' hp_pos]; exact hmul
  have h2 : (2 : ℝ) ^ (k - k') ≤ ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) := by
    have hden : 0 < (2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k') := by
      have : (2 : ℝ) ^ (k - k') < (2 : ℝ) ^ (k + k') := pow_lt_pow_right₀ (by norm_num) (by omega); linarith
    rw [le_div_iff₀ hden]
    have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ (k - k') * (2 : ℝ) ^ (k + k') := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; omega
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - k') * (2 : ℝ) ^ (k - k') := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k - k') := one_le_pow₀ (by norm_num)
      nlinarith
    linarith [show (2 : ℝ) ^ (k - k') * ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) =
      (4 : ℝ) ^ k - (2 : ℝ) ^ (k - k') * (2 : ℝ) ^ (k - k') by rw [mul_sub, ← h4k]]
  have h3 : 1 + ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) * z ^ d ≤
      ∑ x : PauliVec k, z ^ w x := by
    have h0_notin : (0 : PauliVec k) ∉ Wd := fun h => (Finset.mem_filter.mp h).2.1 rfl
    have hsub : insert (0 : PauliVec k) Wd ⊆ Finset.univ := Finset.subset_univ _
    calc 1 + ((4 : ℝ) ^ k - 1) / ((2 : ℝ) ^ (k + k') - (2 : ℝ) ^ (k - k')) * z ^ d
        ≤ 1 + (Wd.card : ℝ) * z ^ d := by nlinarith [pow_nonneg hz0.le d]
      _ = z ^ w 0 + ∑ _x ∈ Wd, z ^ d := by rw [hw0, pow_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ z ^ w 0 + ∑ x ∈ Wd, z ^ w x :=
          add_le_add (le_refl _) (Finset.sum_le_sum fun x hx =>
            pow_le_pow_of_le_one hz0.le hz1 (Finset.mem_filter.mp hx).2.2)
      _ = ∑ x ∈ insert (0 : PauliVec k) Wd, z ^ w x := (Finset.sum_insert h0_notin).symm
      _ ≤ ∑ x : PauliVec k, z ^ w x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg hz0.le _
  exact ⟨h1, h2, h3⟩

/-- **Corollary 1 (`cor:singleton-rains`) — Finite-`n` Quantum Singleton & Rains Shadow Bounds on `L(z)`:**
1. *(Quantum Singleton)* Under the Quantum Singleton nonexistence hypothesis at `k' = n - 2d + 1`,
   `1 + 2^{k - n + 2d - 1} * z^d ≤ L(z)`.
2. *(Rains shadow bound)* With `d_R(n) = 2 * ((n + 1) / 6) + 2`, under Rains's nonexistence
   hypothesis at `k' = 1`, `1 + ((4^k - 1) / (3 * 2^{k-1})) * z^{d_R(n)} ≤ L(z)` and
   `2^{k-1} ≤ (4^k - 1) / (3 * 2^{k-1})` (strict whenever `k ≥ 2`). -/
theorem cor_singleton_rains_singleton {n k d : ℕ} (hd : 1 ≤ d) (h1 : 1 ≤ n - 2 * d + 1)
    (h2 : n - 2 * d + 1 ≤ k) (w : PauliVec k → ℕ) (hw0 : w 0 = 0)
    (hsingleton : ∀ T : OuterStab k (n - 2 * d + 1), ∃ x ∈ stabHitSet T, w x ≤ d)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    1 + (2 : ℝ) ^ (k - (n - 2 * d + 1)) * z ^ d ≤ ∑ x : PauliVec k, z ^ w x := by
  have h := stab_random_isotropic_converse h1 h2 w hw0 hsingleton hz0 hz1
  nlinarith [h.2.1, h.2.2, pow_nonneg hz0.le d]

theorem cor_singleton_rains_shadow {n k : ℕ} (hk1 : 1 ≤ k)
    (w : PauliVec k → ℕ) (hw0 : w 0 = 0)
    (hrains : ∀ T : OuterStab k 1, ∃ x ∈ stabHitSet T, w x ≤ 2 * ((n + 1) / 6) + 2)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) :
    let dR := 2 * ((n + 1) / 6) + 2
    1 + ((4 : ℝ) ^ k - 1) / (3 * (2 : ℝ) ^ (k - 1)) * z ^ dR ≤ ∑ x : PauliVec k, z ^ w x ∧
    (2 : ℝ) ^ (k - 1) ≤ ((4 : ℝ) ^ k - 1) / (3 * (2 : ℝ) ^ (k - 1)) ∧
    (2 ≤ k → (2 : ℝ) ^ (k - 1) < ((4 : ℝ) ^ k - 1) / (3 * (2 : ℝ) ^ (k - 1))) := by
  intro dR
  have h := stab_random_isotropic_converse (le_refl 1) hk1 w hw0 hrains hz0 hz1
  have hden : (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k - 1) = 3 * (2 : ℝ) ^ (k - 1) := by
    have hpow : (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) := by
      have : k + 1 = (k - 1) + 2 := by omega
      rw [this, pow_add]; ring
    linarith
  rw [hden] at h
  refine ⟨by simpa [dR] using h.2.2, h.2.1, fun hk2 => ?_⟩
  rw [lt_div_iff₀ (by positivity)]
  have h4 : (4 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) := by
    have : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [this, show 2 * k = 2 + (k - 1) + (k - 1) by omega, pow_add, pow_add]; norm_num
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ (k - 1) := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  linarith

/-! ### Part 4: Full Lemma 2 (`lem:gl-neg-corr`) — Exact `GL(m, 𝔽₂)` Negative Correlation -/

/-- The ensemble in Lemma 2: all orthogonal pairs `(T_X, T_Z)` in `𝔽₂ᵐ` with `dim T_X = m_X`,
`dim T_Z = m_Z`, `T_X ≤ T_Z^⊥`. -/
def OuterCSS (m mX mZ : ℕ) :=
  {P : BitSubspace m × BitSubspace m //
    Module.finrank (ZMod 2) P.1 = mX ∧ Module.finrank (ZMod 2) P.2 = mZ ∧ P.1 ≤ bitDual P.2}

noncomputable instance instFintypeOuterCSS (m mX mZ : ℕ) : Fintype (OuterCSS m mX mZ) := by
  haveI : Finite (BitSubspace m) := Finite.of_injective (SetLike.coe : BitSubspace m → Set (BitVector m)) SetLike.coe_injective
  unfold OuterCSS
  exact Fintype.ofFinite _

/-- Nontrivial `X`-logical hit set `A_X = T_Z^⊥ \ T_X`. -/
def xHitSet {m mX mZ : ℕ} (P : OuterCSS m mX mZ) : Set (BitVector m) :=
  (bitDual P.val.2 : Set (BitVector m)) \ (P.val.1 : Set (BitVector m))

/-- Nontrivial `Z`-logical hit set `A_Z = T_X^⊥ \ T_Z`. -/
def zHitSet {m mX mZ : ℕ} (P : OuterCSS m mX mZ) : Set (BitVector m) :=
  (bitDual P.val.1 : Set (BitVector m)) \ (P.val.2 : Set (BitVector m))

lemma outerCSS_nonempty {m mX mZ : ℕ} (h : mX + mZ ≤ m) : Nonempty (OuterCSS m mX mZ) := by
  let IX : Finset (Fin m) := Finset.univ.filter fun j : Fin m => j.1 < mX
  let IZ : Finset (Fin m) := Finset.univ.filter fun j : Fin m => mX ≤ j.1 ∧ j.1 < mX + mZ
  have hdim_coord : ∀ I : Finset (Fin m), Module.finrank (ZMod 2) (coordSubspace I) = I.card := by
    intro I
    have hlin : LinearIndependent (ZMod 2) (fun j : I => (Pi.single j.1 (1 : ZMod 2) : BitVector m)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have hi := congrFun hc i.1
      rw [Finset.sum_apply, Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h1 => hji (Subtype.ext h1.symm)
        simp [Pi.single_eq_of_ne hne]
      · intro h1; exact absurd (Finset.mem_univ i) h1
    have hspan : Submodule.span (ZMod 2) (Set.range (fun j : I => (Pi.single j.1 (1 : ZMod 2) : BitVector m))) =
        coordSubspace I := by
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩ k hk
        have hne : k ≠ j.1 := fun h1 => hk (h1 ▸ j.2)
        exact Pi.single_eq_of_ne hne _
      · intro x hx
        have hx_eq : x = ∑ j : I, x j.1 • (Pi.single j.1 (1 : ZMod 2) : BitVector m) := by
          ext k
          rw [Finset.sum_apply]
          by_cases hk : k ∈ I
          · rw [Finset.sum_eq_single ⟨k, hk⟩]
            · simp
            · intro j _ hjk
              have hne : k ≠ j.1 := fun h1 => hjk (Subtype.ext h1.symm)
              simp [Pi.single_eq_of_ne hne]
            · intro h1; exact absurd (Finset.mem_univ _) h1
          · rw [hx k hk]
            symm; refine Finset.sum_eq_zero fun j _ => ?_
            have hne : k ≠ j.1 := fun h1 => hk (h1 ▸ j.2)
            simp [Pi.single_eq_of_ne hne]
        rw [hx_eq]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [← hspan, finrank_span_eq_card hlin, Fintype.card_coe]
  have hIX_card : IX.card = mX := by
    have hcard : (Finset.univ : Finset (Fin mX)).card = mX := by simp
    rw [← hcard]
    refine Finset.card_bij (fun j hj => (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin mX))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h1 => Fin.ext (congrArg (Fin.val : Fin mX → ℕ) h1))
      (fun i _ => ⟨⟨i.1, by have := i.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, Fin.ext rfl⟩)
  have hIZ_card : IZ.card = mZ := by
    have hcard : (Finset.univ : Finset (Fin mZ)).card = mZ := by simp
    rw [← hcard]
    refine Finset.card_bij (fun j hj => (⟨j.1 - mX, by
        have := (Finset.mem_filter.mp hj).2; omega⟩ : Fin mZ))
      (fun _ _ => Finset.mem_univ _) (fun a ha b hb h1 => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.1 - mX = b.1 - mX := congrArg (Fin.val : Fin mZ → ℕ) h1
        exact Fin.ext (by omega))
      (fun i _ => ⟨⟨mX + i.1, by have hi := i.2; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Nat.le_add_right mX i.1, Nat.add_lt_add_left i.2 mX⟩⟩,
        Fin.ext (Nat.add_sub_cancel_left mX i.1)⟩)
  refine ⟨⟨⟨coordSubspace IX, coordSubspace IZ⟩, by rw [hdim_coord, hIX_card], by rw [hdim_coord, hIZ_card], ?_⟩⟩
  intro x hx y hy
  change y ⬝ᵥ x = 0
  unfold dotProduct
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.1 < mX
  · have hjZ : j ∉ IZ := by simp [IZ]; omega
    rw [hy j hjZ, zero_mul]
  · have hjX : j ∉ IX := by simp [IX]; omega
    rw [hx j hjX, mul_zero]

/-- Uniform one-hit probability `p_X(x) = P(x ∈ A_X)` over `OuterCSS m mX mZ`. -/
noncomputable def cssXHitProb (m mX mZ : ℕ) (x : BitVector m) : ℝ :=
  ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card : ℝ) /
    (Fintype.card (OuterCSS m mX mZ) : ℝ)

/-- Uniform two-hit joint probability `q_X(x, y) = P(x, y ∈ A_X)` over `OuterCSS m mX mZ`. -/
noncomputable def cssXJointProb (m mX mZ : ℕ) (x y : BitVector m) : ℝ :=
  ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card : ℝ) /
    (Fintype.card (OuterCSS m mX mZ) : ℝ)

/-- Uniform one-hit probability `p_Z(x) = P(x ∈ A_Z)` over `OuterCSS m mX mZ`. -/
noncomputable def cssZHitProb (m mX mZ : ℕ) (x : BitVector m) : ℝ :=
  ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ zHitSet P).card : ℝ) /
    (Fintype.card (OuterCSS m mX mZ) : ℝ)

/-- Uniform two-hit joint probability `q_Z(x, y) = P(x, y ∈ A_Z)` over `OuterCSS m mX mZ`. -/
noncomputable def cssZJointProb (m mX mZ : ℕ) (x y : BitVector m) : ℝ :=
  ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ zHitSet P ∧ y ∈ zHitSet P).card : ℝ) /
    (Fintype.card (OuterCSS m mX mZ) : ℝ)

private def mapOuterCSS_aux {m mX mZ : ℕ} (g : BitVector m ≃ₗ[ZMod 2] BitVector m)
    (P : OuterCSS m mX mZ) : OuterCSS m mX mZ := by
  let D := (bitDual P.val.2).map g.toLinearMap
  refine ⟨⟨P.val.1.map g.toLinearMap, bitDual D⟩, ?_, ?_, ?_⟩
  · rw [g.finrank_map_eq, P.property.1]
  · have hdim : Module.finrank (ZMod 2) P.val.2 ≤ m := by simpa using Submodule.finrank_le P.val.2
    rw [bitDual_dim, show Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) (bitDual P.val.2)
      from g.finrank_map_eq _, bitDual_dim, Nat.sub_sub_self hdim, P.property.2.1]
  · rw [bitDual_bitDual]; exact Submodule.map_mono P.property.2.2

private def outerCSSPerm_aux {m mX mZ : ℕ} (g : BitVector m ≃ₗ[ZMod 2] BitVector m) :
    OuterCSS m mX mZ ≃ OuterCSS m mX mZ where
  toFun := mapOuterCSS_aux g
  invFun := mapOuterCSS_aux g.symm
  left_inv P := Subtype.ext (by
    have h (U : BitSubspace m) : (U.map g.toLinearMap).map g.symm.toLinearMap = U := by
      rw [← Submodule.map_comp, show g.symm.toLinearMap.comp g.toLinearMap = LinearMap.id by ext x; simp,
        Submodule.map_id]
    apply Prod.ext
    · exact h _
    · change bitDual ((bitDual (bitDual ((bitDual P.val.2).map g.toLinearMap))).map g.symm.toLinearMap) = P.val.2
      rw [bitDual_bitDual, h, bitDual_bitDual])
  right_inv P := Subtype.ext (by
    have h (U : BitSubspace m) : (U.map g.symm.toLinearMap).map g.toLinearMap = U := by
      rw [← Submodule.map_comp, show g.toLinearMap.comp g.symm.toLinearMap = LinearMap.id by ext x; simp,
        Submodule.map_id]
    apply Prod.ext
    · exact h _
    · change bitDual ((bitDual (bitDual ((bitDual P.val.2).map g.symm.toLinearMap))).map g.toLinearMap) = P.val.2
      rw [bitDual_bitDual, h, bitDual_bitDual])

private lemma outerCSSPerm_aux_xHit_iff {m mX mZ : ℕ}
    (g : BitVector m ≃ₗ[ZMod 2] BitVector m) (P : OuterCSS m mX mZ) (x : BitVector m) :
    g x ∈ xHitSet (outerCSSPerm_aux g P) ↔ x ∈ xHitSet P := by
  have h (U : BitSubspace m) : g x ∈ U.map g.toLinearMap ↔ x ∈ U := by
    rw [Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hxy⟩ => g.injective hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  change (g x ∈ bitDual (bitDual ((bitDual P.val.2).map g.toLinearMap)) ∧
    g x ∉ P.val.1.map g.toLinearMap) ↔ x ∈ bitDual P.val.2 ∧ x ∉ P.val.1
  rw [bitDual_bitDual, h, h]

private lemma gl_extend_transport {m : ℕ} {ι : Type*} [Fintype ι]
    {v w : ι → BitVector m} (hv : LinearIndependent (ZMod 2) v)
    (hw : LinearIndependent (ZMod 2) w) :
    ∃ g : BitVector m ≃ₗ[ZMod 2] BitVector m, ∀ i, g (v i) = w i := by
  let b := Module.Basis.sumExtend hv
  let c := Module.Basis.sumExtend hw
  let _ := Fintype.ofFinite (Module.Basis.sumExtendIndex hv)
  let _ := Fintype.ofFinite (Module.Basis.sumExtendIndex hw)
  have hb := Module.finrank_eq_card_basis b
  have hc := Module.finrank_eq_card_basis c
  simp only [Fintype.card_sum] at hb hc
  have he : Fintype.card (Module.Basis.sumExtendIndex hv) =
      Fintype.card (Module.Basis.sumExtendIndex hw) := by omega
  let e := Equiv.sumCongr (Equiv.refl ι) (Fintype.equivOfCardEq he)
  refine ⟨b.equiv c e, fun i => ?_⟩
  have hl : b (Sum.inl i) = v i := by
    unfold b Module.Basis.sumExtend Module.Basis.sumExtendIndex
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    change (Module.Basis.extend hv.linearIndepOn_id)
      ((Equiv.Set.sumDiffSubset (hv.linearIndepOn_id.subset_extend (Set.subset_univ _)))
        (((Equiv.ofInjective v hv.injective).sumCongr (Equiv.refl _)) (Sum.inl i))) = v i
    simp [Equiv.Set.sumDiffSubset_apply_inl]
  have hr : c (Sum.inl i) = w i := by
    unfold c Module.Basis.sumExtend Module.Basis.sumExtendIndex
    rw [Module.Basis.reindex_apply, Equiv.symm_symm]
    change (Module.Basis.extend hw.linearIndepOn_id)
      ((Equiv.Set.sumDiffSubset (hw.linearIndepOn_id.subset_extend (Set.subset_univ _)))
        (((Equiv.ofInjective w hw.injective).sumCongr (Equiv.refl _)) (Sum.inl i))) = w i
    simp [Equiv.Set.sumDiffSubset_apply_inl]
  rw [← hl, ← hr, Module.Basis.equiv_apply]; rfl

/-- **Lemma 2 (`lem:gl-neg-corr`) — Exact `GL(m, 𝔽₂)` Negative Correlation for Outer CSS Codes:**
for `m ≥ 2`, `1 ≤ K ≤ m`, `mX + mZ = m - K`, and distinct nonzero `x, y ∈ BitVector m`,
with `M_X = 2^{m - m_Z} - 2^{m_X}`:
`p_X = M_X / (2^m - 1)` and `q_X = M_X (M_X - 1) / ((2^m - 1)(2^m - 2)) ≤ p_X^2`,
with strict inequality whenever `K < m`. (Identical formulas hold for `p_Z, q_Z` by symmetry.) -/
theorem gl_neg_corr {m K mX mZ : ℕ} (hm2 : 2 ≤ m) (hK1 : 1 ≤ K) (hKm : K ≤ m)
    (hsplit : mX + mZ = m - K)
    {x y : BitVector m} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    let MX : ℝ := (2 : ℝ) ^ (m - mZ) - (2 : ℝ) ^ mX
    cssXHitProb m mX mZ x = MX / ((2 : ℝ) ^ m - 1) ∧
    cssXJointProb m mX mZ x y = MX * (MX - 1) / (((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 2)) ∧
    cssXJointProb m mX mZ x y ≤ (cssXHitProb m mX mZ x) ^ 2 ∧
    (K < m → cssXJointProb m mX mZ x y < (cssXHitProb m mX mZ x) ^ 2) := by
  intro MX
  haveI : Nonempty (OuterCSS m mX mZ) := outerCSS_nonempty (by omega)
  have hN_pos : (0 : ℝ) < (Fintype.card (OuterCSS m mX mZ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMX_nat : ∀ P : OuterCSS m mX mZ,
      (Finset.univ.filter fun v : BitVector m => v ∈ xHitSet P).card = 2 ^ (m - mZ) - 2 ^ mX := by
    intro P
    have hsub : (Finset.univ.filter fun v : BitVector m => v ∈ P.1.1) ⊆
        (Finset.univ.filter fun v : BitVector m => v ∈ bitDual P.1.2) :=
      fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.2.2.2 (Finset.mem_filter.mp hv).2⟩
    have heq : (Finset.univ.filter fun v : BitVector m => v ∈ xHitSet P) =
        (Finset.univ.filter fun v : BitVector m => v ∈ bitDual P.1.2) \
        (Finset.univ.filter fun v : BitVector m => v ∈ P.1.1) := by ext v; simp [xHitSet]
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hc1 : (Finset.univ.filter fun v : BitVector m => v ∈ P.1.1).card = 2 ^ mX := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, bitSubspace_card, P.2.1]
    have hc2 : (Finset.univ.filter fun v : BitVector m => v ∈ bitDual P.1.2).card = 2 ^ (m - mZ) := by
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, bitSubspace_card, bitDual_dim, P.2.2.1]
    rw [hc1, hc2]
  -- Single-vector transitivity of `GL(m, 𝔽₂)`:
  have hsingle_inv : ∀ a b : BitVector m, a ≠ 0 → b ≠ 0 →
      (Finset.univ.filter fun P : OuterCSS m mX mZ => a ∈ xHitSet P).card =
      (Finset.univ.filter fun P : OuterCSS m mX mZ => b ∈ xHitSet P).card := by
    intro a b ha hb
    have hli1 : ∀ u : BitVector m, u ≠ 0 → LinearIndependent (ZMod 2) (fun _ : Fin 1 => u) := by
      intro u hu
      rw [Fintype.linearIndependent_iff]
      intro c hc i; fin_cases i
      have h0 : c 0 • u = 0 := by simpa using hc
      rcases zmod2_cases (c 0) with h | h
      · exact h
      · rw [h, one_smul] at h0; exact absurd h0 hu
    have hva := hli1 a ha
    have hvb := hli1 b hb
    obtain ⟨g, hg⟩ := gl_extend_transport hva hvb
    have hgab : g a = b := hg 0
    refine Finset.card_bij (fun P _ => outerCSSPerm_aux g P)
      (fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hgab, outerCSSPerm_aux_xHit_iff]; exact (Finset.mem_filter.mp hP).2⟩)
      (fun _ _ _ _ h => (outerCSSPerm_aux g).injective h)
      (fun P hP => ⟨(outerCSSPerm_aux g).symm P,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hP).2
          rw [← hgab, ← (outerCSSPerm_aux g).apply_symm_apply P, outerCSSPerm_aux_xHit_iff] at this
          exact this⟩,
        (outerCSSPerm_aux g).apply_symm_apply P⟩)
  -- Pair transitivity of `GL(m, 𝔽₂)`:
  have hpair_inv : ∀ a b c d : BitVector m, a ≠ 0 → b ≠ 0 → a ≠ b → c ≠ 0 → d ≠ 0 → c ≠ d →
      (Finset.univ.filter fun P : OuterCSS m mX mZ => a ∈ xHitSet P ∧ b ∈ xHitSet P).card =
      (Finset.univ.filter fun P : OuterCSS m mX mZ => c ∈ xHitSet P ∧ d ∈ xHitSet P).card := by
    intro a b c d ha hb hab hc hd hcd
    have hli : ∀ u v : BitVector m, u ≠ 0 → v ≠ 0 → u ≠ v →
        LinearIndependent (ZMod 2) ![u, v] := fun u v hu hv huv => by
      rw [linearIndependent_fin2]
      refine ⟨hv, fun t ht => ?_⟩
      rcases zmod2_cases t with rfl | rfl
      · rw [zero_smul] at ht; exact hu ht.symm
      · rw [one_smul] at ht; exact huv ht.symm
    obtain ⟨g, hg⟩ := gl_extend_transport (hli a b ha hb hab) (hli c d hc hd hcd)
    have hga : g a = c := hg 0
    have hgb : g b = d := hg 1
    refine Finset.card_bij (fun P _ => outerCSSPerm_aux g P)
      (fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← hga, ← hgb, outerCSSPerm_aux_xHit_iff, outerCSSPerm_aux_xHit_iff]
        exact (Finset.mem_filter.mp hP).2⟩)
      (fun _ _ _ _ h => (outerCSSPerm_aux g).injective h)
      (fun P hP => ⟨(outerCSSPerm_aux g).symm P,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hP).2
          rw [← hga, ← hgb, ← (outerCSSPerm_aux g).apply_symm_apply P,
            outerCSSPerm_aux_xHit_iff, outerCSSPerm_aux_xHit_iff] at this
          exact this⟩,
        (outerCSSPerm_aux g).apply_symm_apply P⟩)
  -- Double counting for `p_X`:
  set Vnz : Finset (BitVector m) := Finset.univ.erase 0
  have hVnz_card : Vnz.card = 2 ^ m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [BitVector, Fintype.card_pi, ZMod.card]
  have hdouble1 : Vnz.card * (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card =
      Fintype.card (OuterCSS m mX mZ) * (2 ^ (m - mZ) - 2 ^ mX) := by
    have hl : ∑ v ∈ Vnz, (Finset.univ.filter fun P : OuterCSS m mX mZ => v ∈ xHitSet P).card =
        Vnz.card * (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card := by
      calc _ = ∑ _v ∈ Vnz, (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card :=
            Finset.sum_congr rfl fun v hv => hsingle_inv v x (Finset.mem_erase.mp hv).1 hx
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    rw [← hl]
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hr : ∀ P : OuterCSS m mX mZ,
        ∑ v ∈ Vnz, (if v ∈ xHitSet P then 1 else 0) =
        (Finset.univ.filter fun v : BitVector m => v ∈ xHitSet P).card := by
      intro P
      rw [Finset.card_filter]
      have h0 : (0 : BitVector m) ∉ xHitSet P := fun h => h.2 P.1.1.zero_mem
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : BitVector m)), if_neg h0, zero_add]
    simp_rw [hr, hMX_nat]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hp_eq : cssXHitProb m mX mZ x = MX / ((2 : ℝ) ^ m - 1) := by
    unfold cssXHitProb
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have hMX_le : 2 ^ mX ≤ 2 ^ (m - mZ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : ((2 : ℝ) ^ m - 1) *
        ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card : ℝ) =
        (Fintype.card (OuterCSS m mX mZ) : ℝ) * MX := by
      have h1 : (Vnz.card : ℝ) * ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P).card : ℝ) =
          (Fintype.card (OuterCSS m mX mZ) : ℝ) * ((2 ^ (m - mZ) - 2 ^ mX : ℕ) : ℝ) := by exact_mod_cast hdouble1
      rw [hVnz_card, Nat.cast_sub h2m1, Nat.cast_sub hMX_le] at h1
      push_cast at h1; exact h1
    have hden : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by
      have : (1 : ℝ) < (2 : ℝ) ^ m := one_lt_pow₀ (by norm_num) (by omega); linarith
    rw [div_eq_div_iff hN_pos.ne' hden.ne']; linarith
  -- Double counting for `q_X` over ordered distinct pairs `(a, b) ∈ Vnz × Vnz` with `a ≠ b`:
  set Pairs : Finset (BitVector m × BitVector m) := (Vnz ×ˢ Vnz).filter fun p => p.1 ≠ p.2
  have hPairs_card : Pairs.card = (2 ^ m - 1) * (2 ^ m - 2) := by
    have h1 : Pairs.card = ∑ a ∈ Vnz, (Vnz.erase a).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [← Finset.card_filter, show Vnz.filter (fun b => a ≠ b) = Vnz.erase a by
        ext b; simp [ne_comm, and_comm]]
    rw [h1]
    have h2 : ∀ a ∈ Vnz, (Vnz.erase a).card = 2 ^ m - 2 := fun a ha => by
      rw [Finset.card_erase_of_mem ha, hVnz_card]; omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hVnz_card]
  have hdouble2 : Pairs.card *
      (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card =
      Fintype.card (OuterCSS m mX mZ) * ((2 ^ (m - mZ) - 2 ^ mX) * (2 ^ (m - mZ) - 2 ^ mX - 1)) := by
    have hl : ∑ p ∈ Pairs, (Finset.univ.filter fun P : OuterCSS m mX mZ => p.1 ∈ xHitSet P ∧ p.2 ∈ xHitSet P).card =
        Pairs.card * (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card := by
      calc _ = ∑ _p ∈ Pairs, (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card :=
            Finset.sum_congr rfl fun p hp => by
              obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
              obtain ⟨h1, h2⟩ := Finset.mem_product.mp hmem
              exact hpair_inv p.1 p.2 x y (Finset.mem_erase.mp h1).1 (Finset.mem_erase.mp h2).1 hne hx hy hxy
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    rw [← hl]
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have hr : ∀ P : OuterCSS m mX mZ,
        ∑ p ∈ Pairs, (if p.1 ∈ xHitSet P ∧ p.2 ∈ xHitSet P then 1 else 0) =
        (2 ^ (m - mZ) - 2 ^ mX) * (2 ^ (m - mZ) - 2 ^ mX - 1) := by
      intro P
      set A := Finset.univ.filter fun v : BitVector m => v ∈ xHitSet P
      have hA_sub : A ⊆ Vnz := fun v hv => Finset.mem_erase.mpr
        ⟨fun h0 => (Finset.mem_filter.mp hv).2.2 (h0.symm ▸ P.1.1.zero_mem), Finset.mem_univ _⟩
      have hsum_eq : ∑ p ∈ Pairs, (if p.1 ∈ xHitSet P ∧ p.2 ∈ xHitSet P then 1 else 0) =
          ((A ×ˢ A).filter fun p => p.1 ≠ p.2).card := by
        rw [Finset.card_filter, ← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_product, Pairs, A, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨⟨_, _⟩, hne⟩, ha, hb⟩; exact ⟨⟨ha, hb⟩, hne⟩
        · rintro ⟨⟨ha, hb⟩, hne⟩
          exact ⟨⟨⟨hA_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩),
            hA_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)⟩, hne⟩, ha, hb⟩
      rw [hsum_eq, Finset.card_filter, Finset.sum_product]
      have hrow : ∀ a ∈ A, ∑ b ∈ A, (if a ≠ b then 1 else 0) = A.card - 1 := fun a ha => by
        rw [← Finset.card_filter, show A.filter (fun b => a ≠ b) = A.erase a by ext b; simp [ne_comm, and_comm],
          Finset.card_erase_of_mem ha]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul, hMX_nat P]
    simp_rw [hr]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hq_eq : cssXJointProb m mX mZ x y = MX * (MX - 1) / (((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 2)) := by
    unfold cssXJointProb
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
    have h2m2 : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hMX_ge1 : 1 ≤ 2 ^ (m - mZ) - 2 ^ mX := by
      have h1 : 2 ^ mX * 2 ≤ 2 ^ (m - mZ) := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 1 ≤ 2 ^ mX := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hMX_le : 2 ^ mX ≤ 2 ^ (m - mZ) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcast : (((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 2)) *
        ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card : ℝ) =
        (Fintype.card (OuterCSS m mX mZ) : ℝ) * (MX * (MX - 1)) := by
      have h1 : (Pairs.card : ℝ) *
          ((Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ xHitSet P ∧ y ∈ xHitSet P).card : ℝ) =
          (Fintype.card (OuterCSS m mX mZ) : ℝ) *
            (((2 ^ (m - mZ) - 2 ^ mX) * (2 ^ (m - mZ) - 2 ^ mX - 1) : ℕ) : ℝ) := by exact_mod_cast hdouble2
      rw [hPairs_card, Nat.cast_mul, Nat.cast_sub h2m1, Nat.cast_sub h2m2,
        Nat.cast_mul, Nat.cast_sub hMX_ge1, Nat.cast_sub hMX_le] at h1
      push_cast at h1; exact h1
    have hden : (0 : ℝ) < ((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 2) := by
      have h1 : (2 : ℝ) < (2 : ℝ) ^ m := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
          _ < 2 ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
      nlinarith
    rw [div_eq_div_iff hN_pos.ne' hden.ne']; linarith
  -- Negative correlation `q_X ≤ p_X^2` (strict when `K < m`):
  have h2m_gt2 : (2 : ℝ) < (2 : ℝ) ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ < 2 ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hMX_pos : 0 < MX := by
    dsimp only [MX]
    have : (2 : ℝ) ^ mX < (2 : ℝ) ^ (m - mZ) := pow_lt_pow_right₀ (by norm_num) (by omega); linarith
  have hMX_le_all : MX ≤ (2 : ℝ) ^ m - 1 := by
    dsimp only [MX]
    have h1 : (2 : ℝ) ^ (m - mZ) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ mX := one_le_pow₀ (by norm_num)
    linarith
  have hneg_corr : cssXJointProb m mX mZ x y ≤ (cssXHitProb m mX mZ x) ^ 2 := by
    have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
    rw [hq_eq, hp_eq, div_pow, div_le_div_iff₀ (by nlinarith) (sq_pos_of_pos h2m1_pos)]
    have hid : MX ^ 2 * (((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 2)) - MX * (MX - 1) * ((2 : ℝ) ^ m - 1) ^ 2 =
        MX * ((2 : ℝ) ^ m - 1) * (((2 : ℝ) ^ m - 1) - MX) := by ring
    have hnn : 0 ≤ MX * ((2 : ℝ) ^ m - 1) * (((2 : ℝ) ^ m - 1) - MX) :=
      mul_nonneg (mul_nonneg hMX_pos.le h2m1_pos.le) (by linarith)
    linarith
  have hstrict : K < m → cssXJointProb m mX mZ x y < (cssXHitProb m mX mZ x) ^ 2 := by
    intro hKlt
    have hMX_lt : MX < (2 : ℝ) ^ m - 1 := by
      dsimp only [MX]
      by_cases hmZ0 : mZ = 0
      · have hmX_pos : 0 < mX := by omega
        have h1 : (1 : ℝ) < (2 : ℝ) ^ mX := one_lt_pow₀ (by norm_num) (by omega)
        rw [hmZ0, Nat.sub_zero]; linarith
      · have h1 : (2 : ℝ) ^ (m - mZ) < (2 : ℝ) ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
        have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ mX := one_le_pow₀ (by norm_num)
        linarith
    have h2m1_pos : (0 : ℝ) < (2 : ℝ) ^ m - 1 := by linarith
    rw [hq_eq, hp_eq, div_pow, div_lt_div_iff₀ (by nlinarith) (sq_pos_of_pos h2m1_pos)]
    have hid : MX ^ 2 * (((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 2)) - MX * (MX - 1) * ((2 : ℝ) ^ m - 1) ^ 2 =
        MX * ((2 : ℝ) ^ m - 1) * (((2 : ℝ) ^ m - 1) - MX) := by ring
    have hpos : 0 < MX * ((2 : ℝ) ^ m - 1) * (((2 : ℝ) ^ m - 1) - MX) :=
      mul_pos (mul_pos hMX_pos h2m1_pos) (by linarith)
    linarith
  exact ⟨hp_eq, hq_eq, hneg_corr, hstrict⟩

/-- Symmetry between `zHitSet` on `OuterCSS m mX mZ` and `xHitSet` on `OuterCSS m mZ mX`. -/
def outerCSSSwap {m mX mZ : ℕ} : OuterCSS m mX mZ ≃ OuterCSS m mZ mX where
  toFun P := ⟨⟨P.1.2, P.1.1⟩, P.2.2.1, P.2.1, by
    have h := (dotForm m).orthogonal_le P.2.2.2
    change bitDual (bitDual P.1.2) ≤ bitDual P.1.1 at h
    rwa [bitDual_bitDual] at h⟩
  invFun P := ⟨⟨P.1.2, P.1.1⟩, P.2.2.1, P.2.1, by
    have h := (dotForm m).orthogonal_le P.2.2.2
    change bitDual (bitDual P.1.2) ≤ bitDual P.1.1 at h
    rwa [bitDual_bitDual] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Lemma 2 (`lem:gl-neg-corr`), `Z`-logical counterpart:** identical formulas for `A_Z = T_X^⊥ \ T_Z`. -/
theorem gl_neg_corr_Z {m K mX mZ : ℕ} (hm2 : 2 ≤ m) (hK1 : 1 ≤ K) (hKm : K ≤ m)
    (hsplit : mX + mZ = m - K)
    {x y : BitVector m} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    let MZ : ℝ := (2 : ℝ) ^ (m - mX) - (2 : ℝ) ^ mZ
    cssZHitProb m mX mZ x = MZ / ((2 : ℝ) ^ m - 1) ∧
    cssZJointProb m mX mZ x y = MZ * (MZ - 1) / (((2 : ℝ) ^ m - 1) * ((2 : ℝ) ^ m - 2)) ∧
    cssZJointProb m mX mZ x y ≤ (cssZHitProb m mX mZ x) ^ 2 ∧
    (K < m → cssZJointProb m mX mZ x y < (cssZHitProb m mX mZ x) ^ 2) := by
  have hswap_card : Fintype.card (OuterCSS m mX mZ) = Fintype.card (OuterCSS m mZ mX) :=
    Fintype.card_congr outerCSSSwap
  have hp_eq : cssZHitProb m mX mZ x = cssXHitProb m mZ mX x := by
    unfold cssZHitProb cssXHitProb
    rw [hswap_card]
    have hcard : (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ zHitSet P).card =
        (Finset.univ.filter fun Q : OuterCSS m mZ mX => x ∈ xHitSet Q).card :=
      Finset.card_bij (fun P _ => (outerCSSSwap P : OuterCSS m mZ mX))
        (fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2⟩)
        (fun _ _ _ _ h => outerCSSSwap.injective h)
        (fun Q hQ => ⟨outerCSSSwap.symm Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2⟩, rfl⟩)
    rw [hcard]
  have hq_eq : cssZJointProb m mX mZ x y = cssXJointProb m mZ mX x y := by
    unfold cssZJointProb cssXJointProb
    rw [hswap_card]
    have hcard : (Finset.univ.filter fun P : OuterCSS m mX mZ => x ∈ zHitSet P ∧ y ∈ zHitSet P).card =
        (Finset.univ.filter fun Q : OuterCSS m mZ mX => x ∈ xHitSet Q ∧ y ∈ xHitSet Q).card :=
      Finset.card_bij (fun P _ => (outerCSSSwap P : OuterCSS m mZ mX))
        (fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2⟩)
        (fun _ _ _ _ h => outerCSSSwap.injective h)
        (fun Q hQ => ⟨outerCSSSwap.symm Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hQ).2⟩, rfl⟩)
    rw [hcard]
  rw [hp_eq, hq_eq]
  exact gl_neg_corr hm2 hK1 hKm (by omega) hx hy hxy

end InfoTheory.PaperProofs.CssStabilizerGvBarriers
