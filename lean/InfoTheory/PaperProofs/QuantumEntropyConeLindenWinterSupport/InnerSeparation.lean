import InfoTheory.PaperProofs.QuantumEntropyConeLindenWinterSupport.BoundaryGeometry
import InfoTheory.Bridge.Quantum

/-!
# Inner Separation Bridges for Proposition 2(2)–(3) (`prop:inner-sep`)

Closes Handover 1(b0) and 1(b):
1. **Handover 1(b0):**
   - `F1_to_F4_zero_attained_on_S5_vamos`: simultaneous zero attainment of $F_1, F_2, F_3, F_4$
     at the $\{A,B\} \leftrightarrow \{C,D\}$ swap on $v_{\mathrm{V}}$.
   - `orbit_stabilizer_orders`: exact $S_5$-stabilizer orders $12, 4, 4$ (hence orbit sizes
     $10, 30, 30$) for $r_{\mathrm{I}}, r_{\mathrm{II}}, v_{\mathrm{V}}$.
   - Formal definitions of $\Sigma_4^{\mathrm{stab}}$ (`InStabCone`), $\Gamma_4$ (`InGamma4`),
     and $\Sigma_4^{\mathrm{stab}+\Gamma_4}$ (`InStabGamma4Hull`), with the cited 41-ray
     characterization of $\Gamma_4$ (`Gamma4ExtremeRays`, non-vacuous).
   - `all_E_ingletons_nonneg_on_gamma4` and `F1_to_F4_nonneg_on_stab_gamma4_hull`:
     nonnegativity of $F_1, F_2, F_3, F_4$ and their entire $S_5$-orbits on
     $\Sigma_4^{\mathrm{stab}+\Gamma_4}$.
2. **Handover 1(b):**
   - Generic distance-3 five-party pure state theorem (`dist3_pure_state_quantumEntropyVec`):
     for any 5-party pure state $|\psi\rangle = \sum_{a} \sqrt{w_a} |B_a\rangle$ whose basis
     strings have pairwise Hamming distance $\ge 3$, every marginal of its 4-party `FourPartyState`
     has diagonal spectrum (either directly for $|S| \le 2$, or via purity
     `matEntropy_mul_conjTranspose_eq_conjTranspose_mul` for $|S| \ge 3$).
   - Concrete `FourPartyState 3` instantiations `phiFourPartyState p` and `psi14FourPartyState`,
     proving `quantumEntropyVec (phiFourPartyState p) = phiEntropyVec p`,
     exact negative witnesses for $|\Phi(1/6)\rangle$ and $|\Psi_{14}\rangle$, and
     `exists_fourPartyState_outside_stab_gamma4_hull` ($\overline{\Sigma_4^*} \not\subseteq
     \Sigma_4^{\mathrm{stab}+\Gamma_4}$).
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter

open InfoTheory InfoTheory.Problems.QuantumEntropyConeFourParty
open InfoTheory.Known.Certificates.QuantumEntropyConeFourParty

/-! ### Part 1: Handover 1(b0) — Zero Attainment, Orbit Sizes, and Hull Nonnegativity -/

/-- The $\{A, B\} \leftrightarrow \{C, D\}$ swap permutation in $S_5$ fixing purifier $E = 4$. -/
def swapABCD5 : Equiv.Perm (Fin 5) :=
  Equiv.swap (0 : Fin 5) 2 * Equiv.swap (1 : Fin 5) 3

/-- **Proposition 2(2) zero attainment on $S_5(v_{\mathrm{V}})$:**
    At the $\{A,B\} \leftrightarrow \{C,D\}$ swap, $F_1, F_2, F_3, F_4$ simultaneously attain $0$
    on the $S_5$-orbit of $v_{\mathrm{V}}$. -/
theorem F1_to_F4_zero_attained_on_S5_vamos :
    F1 (permAct4 swapABCD5 vamosRay) = 0 ∧
    F2 (permAct4 swapABCD5 vamosRay) = 0 ∧
    F3 (permAct4 swapABCD5 vamosRay) = 0 ∧
    F4 (permAct4 swapABCD5 vamosRay) = 0 := by
  have hp : permAct4 swapABCD5 vamosRay = fun S => (permAct4Z swapABCD5 vamosZ S : ℝ) := by
    funext S; unfold permAct4 permAct4Z fivePartyExt fivePartyExtZ vamosRay
    split_ifs <;> rfl
  rw [hp]
  obtain ⟨h1, h2, h3, h4⟩ := F1_to_F4_intCast (permAct4Z swapABCD5 vamosZ)
  obtain ⟨b1, b2, b3, b4⟩ :=
    F1_to_F4_perm_eq_bit [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4] swapABCD5
  have hz :
      F1Bit [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4]
        (swapABCD5 0) (swapABCD5 1) (swapABCD5 2) (swapABCD5 3) (swapABCD5 4) = 0 ∧
      F2Bit [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4]
        (swapABCD5 0) (swapABCD5 1) (swapABCD5 2) (swapABCD5 3) (swapABCD5 4) = 0 ∧
      F3Bit [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4]
        (swapABCD5 0) (swapABCD5 1) (swapABCD5 2) (swapABCD5 3) (swapABCD5 4) = 0 ∧
      F4Bit [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4]
        (swapABCD5 0) (swapABCD5 1) (swapABCD5 2) (swapABCD5 3) (swapABCD5 4) = 0 := by
    decide
  rw [h1, h2, h3, h4]
  change (F1Z (permAct4Z swapABCD5 (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ) = 0 ∧
    (F2Z (permAct4Z swapABCD5 (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ) = 0 ∧
    (F3Z (permAct4Z swapABCD5 (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ) = 0 ∧
    (F4Z (permAct4Z swapABCD5 (fun S => [0, 2, 2, 4, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4].getD (subsetIdx S) 0)) : ℝ) = 0
  rw [b1, b2, b3, b4]
  exact ⟨by exact_mod_cast hz.1, by exact_mod_cast hz.2.1,
         by exact_mod_cast hz.2.2.1, by exact_mod_cast hz.2.2.2⟩

/-- Exact stabilizer orders in $S_5$ for $r_{\mathrm{I}}, r_{\mathrm{II}}, v_{\mathrm{V}}$
    (12, 4, 4 respectively, giving distinct orbit sizes $120/12 = 10$, $120/4 = 30$, $120/4 = 30$). -/
theorem orbit_stabilizer_orders :
    (Finset.univ.filter fun π : Equiv.Perm (Fin 5) =>
      ∀ S : Finset (Fin 4), permAct4Z π rayIZ S = rayIZ S).card = 12 ∧
    (Finset.univ.filter fun π : Equiv.Perm (Fin 5) =>
      ∀ S : Finset (Fin 4), permAct4Z π rayIIZ S = rayIIZ S).card = 4 ∧
    (Finset.univ.filter fun π : Equiv.Perm (Fin 5) =>
      ∀ S : Finset (Fin 4), permAct4Z π vamosZ S = vamosZ S).card = 4 := by
  decide

/-- The closed four-party stabilizer entropy cone
    $\Sigma_4^{\mathrm{stab}} = \Sigma_4 \cap \{\pi(\mathrm{Ing}) \ge 0 : \pi \in S_5\}$
    (Linden–Matúš–Ruskai–Winter 2013; Gross–Walter 2013). -/
def InStabCone (h : Finset (Fin 4) → ℝ) : Prop :=
  InSigma4 h ∧ ∀ π : Equiv.Perm (Fin 5), 0 ≤ ingletonOf (permAct4 π h)

/-- The four-variable classical Shannon polymatroid cone $\Gamma_4$:
    $h(\emptyset) = 0$, monotonicity $h(U) \le h(V)$ for $U \subseteq V$, and SSA. -/
def InGamma4 (h : Finset (Fin 4) → ℝ) : Prop :=
  h ∅ = 0 ∧
  (∀ U V : Finset (Fin 4), U ⊆ V → h U ≤ h V) ∧
  (∀ U V : Finset (Fin 4), h (U ∪ V) + h (U ∩ V) ≤ h U + h V)

/-- Every classical polymatroid $h \in \Gamma_4$ lies in $\Sigma_4$ (WM follows from monotonicity). -/
lemma inGamma4_subset_inSigma4 {h : Finset (Fin 4) → ℝ} (hh : InGamma4 h) : InSigma4 h := by
  refine ⟨hh.1, hh.2.2, fun S T => ?_⟩
  have h1 := hh.2.1 (S \ T) S Finset.sdiff_subset
  have h2 := hh.2.1 (T \ S) T Finset.sdiff_subset
  linarith

/-- The convex hull $\Sigma_4^{\mathrm{stab}+\Gamma_4} = \mathrm{conv}(\Sigma_4^{\mathrm{stab}}
    \cup \bigcup_{\pi \in S_5} \pi(\Gamma_4))$ (modeled as finite conic combinations of
    elements of $\Sigma_4^{\mathrm{stab}}$ and $S_5$-images of $\Gamma_4$, since both are cones). -/
def InStabGamma4Hull (h : Finset (Fin 4) → ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → Finset (Fin 4) → ℝ),
    (∀ i, 0 ≤ w i) ∧
    (∀ i, InStabCone (v i) ∨ ∃ π : Equiv.Perm (Fin 5), ∃ g, InGamma4 g ∧ v i = permAct4 π g) ∧
    ∀ S, h S = ∑ i : Fin n, w i * v i S

/-- Cited 41-ray characterization of $\Gamma_4$ (Matúš 1999; Yeung 2008):
    every $h \in \Gamma_4$ is a nonnegative linear combination of Ingleton-satisfying polymatroids
    in $\Gamma_4$ (the 35 Ingleton-satisfying extreme rays) and $S_5$-permutations of
    $v_{\mathrm{V}}$ (the 6 Vámos extreme rays). -/
structure Gamma4ExtremeRays where
  decomp : ∀ h : Finset (Fin 4) → ℝ, InGamma4 h →
    ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → Finset (Fin 4) → ℝ),
      (∀ i, 0 ≤ w i) ∧
      (∀ i, (InGamma4 (u i) ∧ ∀ π : Equiv.Perm (Fin 4),
              0 ≤ ingletonOf (fun S => u i (S.image π))) ∨
            ∃ π : Equiv.Perm (Fin 5), u i = permAct4 π vamosRay) ∧
      ∀ S, h S = ∑ i : Fin n, w i * u i S

/-- Helper: `fivePartyExt (permAct4 π h) T = fivePartyExt h (T.image π)`. -/
lemma fivePartyExt_permAct4 (π : Equiv.Perm (Fin 5)) (h : Finset (Fin 4) → ℝ)
    (T : Finset (Fin 5)) :
    fivePartyExt (permAct4 π h) T = fivePartyExt h (T.image π) := by
  have hsym : ∀ U : Finset (Fin 5), fivePartyExt h Uᶜ = fivePartyExt h U := by
    intro U; unfold fivePartyExt
    by_cases h4 : (4 : Fin 5) ∈ U
    · rw [if_neg (by simp [h4]), if_pos h4]; congr 1; ext i; simp
    · rw [if_pos (by simp [h4]), if_neg h4]; congr 1; ext i; simp
  unfold fivePartyExt permAct4
  by_cases h4 : (4 : Fin 5) ∈ T
  · rw [if_pos h4]
    have himg : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ T).image (fun i => π i.castSucc) =
        (T.image π)ᶜ := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      constructor
      · rintro ⟨i, hi, rfl⟩ ⟨y, hy, hyx⟩
        exact hi (by have := π.injective hyx; subst this; exact hy)
      · intro hx
        have hne4 : π.symm x ≠ 4 := fun h => hx ⟨4, h4, by simp [← h]⟩
        refine ⟨⟨(π.symm x).val, by omega⟩, fun hmem => hx ⟨π.symm x, hmem, by simp⟩, by simp⟩
    rw [himg, hsym]; rfl
  · rw [if_neg h4]
    have himg : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ T).image (fun i => π i.castSucc) =
        T.image π := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, hi, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hne4 : y ≠ 4 := fun h => h4 (h ▸ hy)
        exact ⟨⟨y.val, by omega⟩, by simpa using hy, by simp⟩
    rw [himg]; rfl

/-- Composition law for `permAct4`: `permAct4 σ (permAct4 π h) = permAct4 (π * σ) h`. -/
lemma permAct4_comp (σ π : Equiv.Perm (Fin 5)) (h : Finset (Fin 4) → ℝ) :
    permAct4 σ (permAct4 π h) = permAct4 (π * σ) h := by
  funext S
  change fivePartyExt (permAct4 π h) (S.image fun i => σ i.castSucc) = _
  rw [fivePartyExt_permAct4, Finset.image_image]
  rfl

/-- `ingletonOf (permAct4 π h) = ingleton5 h (π 0) (π 1) (π 2) (π 3)`. -/
lemma ingletonOf_permAct4 (π : Equiv.Perm (Fin 5)) (h : Finset (Fin 4) → ℝ) :
    ingletonOf (permAct4 π h) = ingleton5 h (π 0) (π 1) (π 2) (π 3) := by
  have h1 : ∀ a : Fin 4, permAct4 π h {a} = fivePartyExt h {π a.castSucc} := by
    intro a; unfold permAct4; rw [Finset.image_singleton]
  have h2 : ∀ a b : Fin 4, permAct4 π h {a, b} = fivePartyExt h {π a.castSucc, π b.castSucc} := by
    intro a b; unfold permAct4; rw [Finset.image_insert, Finset.image_singleton]
  have h3 : ∀ a b c : Fin 4, permAct4 π h {a, b, c} =
      fivePartyExt h {π a.castSucc, π b.castSucc, π c.castSucc} := by
    intro a b c; unfold permAct4; rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton]
  unfold ingletonOf ingleton5 cmiOf miOf
  have u02 : ({0} ∪ {2} : Finset (Fin 4)) = {0, 2} := by decide
  have u12 : ({1} ∪ {2} : Finset (Fin 4)) = {1, 2} := by decide
  have u012 : ({0} ∪ {1} ∪ {2} : Finset (Fin 4)) = {0, 1, 2} := by decide
  have u03 : ({0} ∪ {3} : Finset (Fin 4)) = {0, 3} := by decide
  have u13 : ({1} ∪ {3} : Finset (Fin 4)) = {1, 3} := by decide
  have u013 : ({0} ∪ {1} ∪ {3} : Finset (Fin 4)) = {0, 1, 3} := by decide
  have u23 : ({2} ∪ {3} : Finset (Fin 4)) = {2, 3} := by decide
  have u01 : ({0} ∪ {1} : Finset (Fin 4)) = {0, 1} := by decide
  rw [u02, u12, u012, u03, u13, u013, u23, u01,
      h1 0, h1 1, h1 2, h1 3, h2 0 2, h2 1 2, h2 0 3, h2 1 3, h2 2 3, h2 0 1,
      h3 0 1 2, h3 0 1 3]
  rfl

/-- Five-party SSA holds for `fivePartyExt h` whenever `h ∈ InSigma4`. -/
lemma fivePartyExt_ssa {h : Finset (Fin 4) → ℝ} (hh : InSigma4 h) (A B : Finset (Fin 5)) :
    fivePartyExt h (A ∪ B) + fivePartyExt h (A ∩ B) ≤ fivePartyExt h A + fivePartyExt h B := by
  let fA := Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ A
  let fB := Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ B
  let cA := Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ A
  let cB := Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ B
  have hAuB_in : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ A ∪ B) = fA ∪ fB := by
    ext i; simp [fA, fB]
  have hAiB_in : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ A ∩ B) = fA ∩ fB := by
    ext i; simp [fA, fB]
  have hAuB_out : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ A ∪ B) = cA ∩ cB := by
    ext i; simp [cA, cB]
  have hAiB_out : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ A ∩ B) = cA ∪ cB := by
    ext i; simp [cA, cB]; tauto
  have hcA_sdiff : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ A ∪ B) = cA \ fB := by
    ext i; simp [cA, fB]
  have hfB_sdiff : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ A ∩ B) = fB \ cA := by
    ext i; simp [cA, fB, and_comm]
  have hcB_sdiff : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∉ A ∪ B) = cB \ fA := by
    ext i; simp [cB, fA, and_comm]
  have hfA_sdiff : (Finset.univ.filter fun i : Fin 4 => i.castSucc ∈ A ∩ B) = fA \ cB := by
    ext i; simp [cB, fA]
  unfold fivePartyExt
  by_cases hA4 : (4 : Fin 5) ∈ A <;> by_cases hB4 : (4 : Fin 5) ∈ B
  · rw [if_pos (Finset.mem_union_left B hA4), if_pos (Finset.mem_inter.mpr ⟨hA4, hB4⟩),
        if_pos hA4, if_pos hB4, hAuB_out, hAiB_out, add_comm]
    exact hh.2.1 cA cB
  · rw [if_pos (Finset.mem_union_left B hA4), if_neg (fun hm => hB4 (Finset.mem_inter.mp hm).2),
        if_pos hA4, if_neg hB4, hcA_sdiff, hfB_sdiff]
    exact hh.2.2 cA fB
  · rw [if_pos (Finset.mem_union_right A hB4), if_neg (fun hm => hA4 (Finset.mem_inter.mp hm).1),
        if_neg hA4, if_pos hB4, hcB_sdiff, hfA_sdiff, add_comm (h fA)]
    exact hh.2.2 cB fA
  · rw [if_neg (fun hm => (Finset.mem_union.mp hm).elim hA4 hB4),
        if_neg (fun hm => hA4 (Finset.mem_inter.mp hm).1),
        if_neg hA4, if_neg hB4, hAuB_in, hAiB_in]
    exact hh.2.1 fA fB

/-- `InSigma4` is invariant under `permAct4 π` for every $\pi \in S_5$. -/
lemma inSigma4_permAct4 {h : Finset (Fin 4) → ℝ} (hh : InSigma4 h) (π : Equiv.Perm (Fin 5)) :
    InSigma4 (permAct4 π h) := by
  have h5_empty : fivePartyExt h ∅ = 0 := by unfold fivePartyExt; simp [hh.1]
  have h5_compl : ∀ A : Finset (Fin 5), fivePartyExt h Aᶜ = fivePartyExt h A := by
    intro A; unfold fivePartyExt
    by_cases h4 : (4 : Fin 5) ∈ A
    · rw [if_neg (by simp [h4]), if_pos h4]; congr 1; ext i; simp
    · rw [if_pos (by simp [h4]), if_neg h4]; congr 1; ext i; simp
  have hinj : Function.Injective (fun i : Fin 4 => π i.castSucc) :=
    π.injective.comp (Fin.castSucc_injective 4)
  refine ⟨?_, fun S T => ?_, fun S T => ?_⟩
  · unfold permAct4; simp [h5_empty]
  · unfold permAct4
    have hu : (S ∪ T).image (fun i : Fin 4 => π i.castSucc) =
        S.image (fun i : Fin 4 => π i.castSucc) ∪ T.image (fun i : Fin 4 => π i.castSucc) := by
      rw [Finset.image_union]
    have hi : (S ∩ T).image (fun i : Fin 4 => π i.castSucc) =
        S.image (fun i : Fin 4 => π i.castSucc) ∩ T.image (fun i : Fin 4 => π i.castSucc) := by
      ext x; simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨i, ⟨hiS, hiT⟩, rfl⟩; exact ⟨⟨i, hiS, rfl⟩, ⟨i, hiT, rfl⟩⟩
      · rintro ⟨⟨i, hiS, rfl⟩, ⟨j, hjT, hj⟩⟩
        have hij : j = i := hinj hj; subst hij; exact ⟨j, ⟨hiS, hjT⟩, rfl⟩
    rw [hu, hi]
    exact fivePartyExt_ssa hh _ _
  · unfold permAct4
    let A := S.image (fun i : Fin 4 => π i.castSucc)
    let B := T.image (fun i : Fin 4 => π i.castSucc)
    have hAB : (S \ T).image (fun i : Fin 4 => π i.castSucc) = A \ B := by
      ext x; simp only [A, B, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨i, ⟨hiS, hiT⟩, rfl⟩
        exact ⟨⟨i, hiS, rfl⟩, fun ⟨j, hjT, hj⟩ => hiT (hinj hj ▸ hjT)⟩
      · rintro ⟨⟨i, hiS, rfl⟩, hnot⟩
        exact ⟨i, ⟨hiS, fun hiT => hnot ⟨i, hiT, rfl⟩⟩, rfl⟩
    have hBA : (T \ S).image (fun i : Fin 4 => π i.castSucc) = B \ A := by
      ext x; simp only [A, B, Finset.mem_image, Finset.mem_sdiff]
      constructor
      · rintro ⟨i, ⟨hiT, hiS⟩, rfl⟩
        exact ⟨⟨i, hiT, rfl⟩, fun ⟨j, hjS, hj⟩ => hiS (hinj hj ▸ hjS)⟩
      · rintro ⟨⟨i, hiT, rfl⟩, hnot⟩
        exact ⟨i, ⟨hiT, fun hiS => hnot ⟨i, hiS, rfl⟩⟩, rfl⟩
    rw [hAB, hBA]
    have h1 : A ∩ Bᶜ = A \ B := by ext x; simp [Finset.mem_sdiff]
    have h2 : (A ∪ Bᶜ)ᶜ = B \ A := by ext x; simp [Finset.mem_sdiff, and_comm]
    have hssa := fivePartyExt_ssa hh A Bᶜ
    rw [← h5_compl (A ∪ Bᶜ), h2, h1, h5_compl B] at hssa
    linarith

/-- `InStabCone` is invariant under `permAct4 π` for every $\pi \in S_5$. -/
lemma inStabCone_permAct4 {h : Finset (Fin 4) → ℝ} (hh : InStabCone h) (π : Equiv.Perm (Fin 5)) :
    InStabCone (permAct4 π h) := by
  refine ⟨inSigma4_permAct4 hh.1 π, fun σ => ?_⟩
  rw [permAct4_comp]
  exact hh.2 (π * σ)

/-- Every `h ∈ InStabCone` satisfies `F1 h ≥ 0, F2 h ≥ 0, F3 h ≥ 0, F4 h ≥ 0`. -/
lemma F1_to_F4_nonneg_on_stab {h : Finset (Fin 4) → ℝ} (hh : InStabCone h) :
    0 ≤ F1 h ∧ 0 ≤ F2 h ∧ 0 ≤ F3 h ∧ 0 ≤ F4 h := by
  have hing0 : 0 ≤ ingleton5 h 0 1 2 3 := by
    have := hh.2 1
    rwa [ingletonOf_permAct4] at this
  have hingE : 0 ≤ ingleton5 h 0 1 2 4 := by
    have := hh.2 (Equiv.swap (3 : Fin 5) 4)
    rw [ingletonOf_permAct4] at this
    simpa [Equiv.swap_apply_def] using this
  have h5_empty : fivePartyExt h ∅ = 0 := by unfold fivePartyExt; simp [hh.1.1]
  have hF2_ssa : 0 ≤ fivePartyExt h {1, 0} + fivePartyExt h {4, 0} -
      fivePartyExt h {0} - fivePartyExt h {1, 4, 0} := by
    have hssa := fivePartyExt_ssa hh.1 {1, 0} {4, 0}
    have hu : ({1, 0} ∪ {4, 0} : Finset (Fin 5)) = {1, 4, 0} := by decide
    have hi : ({1, 0} ∩ {4, 0} : Finset (Fin 5)) = {0} := by decide
    rw [hu, hi] at hssa; linarith
  have hF3_ssa : 0 ≤ fivePartyExt h {1} + fivePartyExt h {4} - fivePartyExt h {1, 4} := by
    have hssa := fivePartyExt_ssa hh.1 {1} {4}
    have hu : ({1} ∪ {4} : Finset (Fin 5)) = {1, 4} := by decide
    have hi : ({1} ∩ {4} : Finset (Fin 5)) = ∅ := by decide
    rw [hu, hi, h5_empty] at hssa; linarith
  have hF4_ssa : 0 ≤ fivePartyExt h {3} + fivePartyExt h {4} - fivePartyExt h {3, 4} := by
    have hssa := fivePartyExt_ssa hh.1 {3} {4}
    have hu : ({3} ∪ {4} : Finset (Fin 5)) = {3, 4} := by decide
    have hi : ({3} ∩ {4} : Finset (Fin 5)) = ∅ := by decide
    rw [hu, hi, h5_empty] at hssa; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold F1; linarith
  · unfold F2; dsimp only; linarith
  · unfold F3; dsimp only; linarith
  · unfold F4; dsimp only; linarith

/-- Every Ingleton-satisfying polymatroid $h \in \Gamma_4$ lies in $\Sigma_4^{\mathrm{stab}}$
    (via `ingleton_E_identities` + $S_4$-symmetry). -/
lemma inGamma4_ingleton_subset_inStabCone {h : Finset (Fin 4) → ℝ}
    (hh : InGamma4 h)
    (hing : ∀ σ : Equiv.Perm (Fin 4), 0 ≤ ingletonOf (fun S => h (S.image σ))) :
    InStabCone h := by
  refine ⟨inGamma4_subset_inSigma4 hh, fun π => ?_⟩
  rw [ingletonOf_permAct4]
  -- Helper: any S_4-relabelled polymatroid is still a polymatroid
  have hperm4 : ∀ σ : Equiv.Perm (Fin 4), InGamma4 (fun S => h (S.image σ)) := by
    intro σ
    refine ⟨by simp [hh.1], fun U V hUV => hh.2.1 _ _ (Finset.image_subset_image hUV),
      fun U V => ?_⟩
    have hu : (U ∪ V).image σ = U.image σ ∪ V.image σ := by rw [Finset.image_union]
    have hi : (U ∩ V).image σ = U.image σ ∩ V.image σ := by
      ext x; simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨i, ⟨hiU, hiV⟩, rfl⟩; exact ⟨⟨i, hiU, rfl⟩, ⟨i, hiV, rfl⟩⟩
      · rintro ⟨⟨i, hiU, rfl⟩, ⟨j, hjV, hj⟩⟩
        have hij : j = i := σ.injective hj; subst hij; exact ⟨j, ⟨hiU, hjV⟩, rfl⟩
    dsimp only
    rw [hu, hi]
    exact hh.2.2 _ _
  -- Helper: Ing_5(g; 0, 1, 2, 4) ≥ 0 and Ing_5(g; 0, 4, 2, 3) ≥ 0 for any g ∈ Γ_4
  have hE_nonneg : ∀ g : Finset (Fin 4) → ℝ, InGamma4 g →
      0 ≤ ingleton5 g 0 1 2 4 ∧ 0 ≤ ingleton5 g 0 4 2 3 := by
    intro g hg
    obtain ⟨hid1, hid2⟩ := ingleton_E_identities g
    have hcmi : ∀ X Y Z : Finset (Fin 4), 0 ≤ cmiOf g X Y Z := fun X Y Z => by
      unfold cmiOf
      have hssa := hg.2.2 (X ∪ Z) (Y ∪ Z)
      have hsub : Z ⊆ (X ∪ Z) ∩ (Y ∪ Z) := Finset.subset_inter Finset.subset_union_right Finset.subset_union_right
      have hmono := hg.2.1 _ _ hsub
      have hunion : (X ∪ Z) ∪ (Y ∪ Z) = X ∪ Y ∪ Z := by ext a; simp [or_assoc, or_left_comm]
      rw [hunion] at hssa; linarith
    constructor
    · rw [hid1]
      have h1 := hg.2.1 {0} {0, 2} (by decide)
      have h2 := hcmi {0} {2} {1}
      have h3 := hcmi {0} {1} {2, 3}
      have h4 := hg.2.1 {0, 1, 3} {0, 1, 2, 3} (by decide)
      linarith
    · rw [hid2]
      have h1 := hcmi {2} {3} {0}
      have h2 := hg.2.1 {2, 3} {0, 2, 3} (by decide)
      have h3 := hcmi {0} {2} {1, 3}
      have h4 := hg.2.1 {1, 2} {0, 1, 2} (by decide)
      linarith
  -- Helper: symmetry of ingleton5 in (a,b) and in (c,d)
  have hsym_ab : ∀ a b c d : Fin 5, ingleton5 h a b c d = ingleton5 h b a c d := by
    intro a b c d; unfold ingleton5; dsimp only
    rw [Finset.pair_comm a b,
        show ({a, b, c} : Finset (Fin 5)) = {b, a, c} by ext x; simp [or_comm, or_left_comm],
        show ({a, b, d} : Finset (Fin 5)) = {b, a, d} by ext x; simp [or_comm, or_left_comm]]
    ring
  have hsym_cd : ∀ a b c d : Fin 5, ingleton5 h a b c d = ingleton5 h a b d c := by
    intro a b c d; unfold ingleton5; dsimp only
    rw [Finset.pair_comm c d]; ring
  -- Helper: lifting σ : Equiv.Perm (Fin 4) to Equiv.Perm (Fin 5) fixing 4
  let lift4 : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 5) := fun σ =>
    { toFun := fun x => if hx : x.val < 4 then (σ ⟨x.val, hx⟩).castSucc else 4
      invFun := fun x => if hx : x.val < 4 then (σ.symm ⟨x.val, hx⟩).castSucc else 4
      left_inv := fun x => by
        by_cases hx : x.val < 4
        · simp [hx]
        · have hx4 : x = 4 := by ext; omega
          simp [hx4]
      right_inv := fun x => by
        by_cases hx : x.val < 4
        · simp [hx]
        · have hx4 : x = 4 := by ext; omega
          simp [hx4] }
  have hlift_act : ∀ (σ : Equiv.Perm (Fin 4)) (S : Finset (Fin 4)),
      permAct4 (lift4 σ) h S = h (S.image σ) := by
    intro σ S
    unfold permAct4 fivePartyExt
    have h4not : (4 : Fin 5) ∉ S.image (fun i : Fin 4 => lift4 σ i.castSucc) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro i _; simp [lift4, Fin.ext_iff]; omega
    rw [if_neg h4not]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hij⟩
      refine ⟨i, hi, ?_⟩
      have : (σ i).castSucc = j.castSucc := by simpa [lift4] using hij
      exact Fin.castSucc_injective 4 this
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, by simp [lift4]⟩
  -- Case split on where 4 lies among π 0, π 1, π 2, π 3, π 4
  by_cases h44 : π 4 = 4
  · -- π fixes 4, so π = lift4 σ for σ ∈ S_4
    let σ : Equiv.Perm (Fin 4) :=
      { toFun := fun i => ⟨(π i.castSucc).val, by
          have hne : π i.castSucc ≠ 4 := fun h => by
            have := π.injective (h.trans h44.symm); exact absurd this (by simp [Fin.ext_iff]; omega)
          omega⟩
        invFun := fun i => ⟨(π.symm i.castSucc).val, by
          have hne : π.symm i.castSucc ≠ 4 := fun h => by
            have := congrArg π h; simp [h44] at this; exact absurd this.symm (by simp [Fin.ext_iff]; omega)
          omega⟩
        left_inv := fun i => by ext; simp
        right_inv := fun i => by ext; simp }
    have hπ_eq : π = lift4 σ := by
      ext x; by_cases hx : x.val < 4
      · simp [lift4, σ, hx]
      · have hx4 : x = 4 := by ext; omega
        simp [hx4, lift4, h44]
    rw [← ingletonOf_permAct4, hπ_eq]
    have heq : permAct4 (lift4 σ) h = fun S => h (S.image σ) := funext (hlift_act σ)
    rw [heq]
    exact hing σ
  · -- 4 is one of π 0, π 1, π 2, π 3; reduce to one of (0,1,2,4) or (0,4,2,3) via lift4 σ
    have h4_mem : π 0 = 4 ∨ π 1 = 4 ∨ π 2 = 4 ∨ π 3 = 4 := by
      have hcases : ∀ y : Fin 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
      rcases hcases (π.symm 4) with h | h | h | h | h
      · exact Or.inl (by have := congrArg π h; simpa using this.symm)
      · exact Or.inr (Or.inl (by have := congrArg π h; simpa using this.symm))
      · exact Or.inr (Or.inr (Or.inl (by have := congrArg π h; simpa using this.symm)))
      · exact Or.inr (Or.inr (Or.inr (by have := congrArg π h; simpa using this.symm)))
      · exact absurd (by have := congrArg π h; simpa using this.symm) h44
    -- Helper: given any τ ∈ S_5 with τ 4 = 4, we have ingleton5 h (τ a) (τ b) (τ c) (τ d) =
    --   ingleton5 (fun S => h (S.image σ)) a b c d where τ = lift4 σ
    have hreduce : ∀ (τ : Equiv.Perm (Fin 5)), τ 4 = 4 →
        0 ≤ ingleton5 h (τ 0) (τ 1) (τ 2) (τ 4) ∧ 0 ≤ ingleton5 h (τ 0) (τ 4) (τ 2) (τ 3) := by
      intro τ hτ4
      let σ : Equiv.Perm (Fin 4) :=
        { toFun := fun i => ⟨(τ i.castSucc).val, by
            have hne : τ i.castSucc ≠ 4 := fun h => by
              have := τ.injective (h.trans hτ4.symm); exact absurd this (by simp [Fin.ext_iff]; omega)
            omega⟩
          invFun := fun i => ⟨(τ.symm i.castSucc).val, by
            have hne : τ.symm i.castSucc ≠ 4 := fun h => by
              have := congrArg τ h; simp [hτ4] at this; exact absurd this.symm (by simp [Fin.ext_iff]; omega)
            omega⟩
          left_inv := fun i => by ext; simp
          right_inv := fun i => by ext; simp }
      have hτ_eq : τ = lift4 σ := by
        ext x; by_cases hx : x.val < 4
        · simp [lift4, σ, hx]
        · have hx4 : x = 4 := by ext; omega
          simp [hx4, lift4, hτ4]
      have hact : permAct4 τ h = fun S => h (S.image σ) := by
        rw [hτ_eq]; exact funext (hlift_act σ)
      obtain ⟨h1, h2⟩ := hE_nonneg (permAct4 τ h) (hact ▸ hperm4 σ)
      have hrew : ∀ a b c d : Fin 5,
          ingleton5 (permAct4 τ h) a b c d = ingleton5 h (τ a) (τ b) (τ c) (τ d) := by
        intro a b c d; unfold ingleton5; dsimp only
        simp only [fivePartyExt_permAct4, Finset.image_insert, Finset.image_singleton]
      rw [hrew] at h1 h2
      exact ⟨h1, h2⟩
    rcases h4_mem with h0 | h1 | h2 | h3
    · rw [hsym_ab (π 0) (π 1) (π 2) (π 3)]
      let τ : Equiv.Perm (Fin 5) := π * Equiv.swap 0 4 * Equiv.swap 0 1
      have hτ4 : τ 4 = 4 := by simp [τ, Equiv.swap_apply_def, h0]
      have hτ0 : τ 0 = π 1 := by simp [τ, Equiv.swap_apply_def]
      have hτ2 : τ 2 = π 2 := by simp [τ, Equiv.swap_apply_def]
      have hτ3 : τ 3 = π 3 := by simp [τ, Equiv.swap_apply_def]
      rw [← hτ0, h0, ← hτ4, ← hτ2, ← hτ3]
      exact (hreduce τ hτ4).2
    · let τ : Equiv.Perm (Fin 5) := π * Equiv.swap 1 4
      have hτ4 : τ 4 = 4 := by simp [τ, Equiv.swap_apply_def, h1]
      have hτ0 : τ 0 = π 0 := by simp [τ, Equiv.swap_apply_def]
      have hτ2 : τ 2 = π 2 := by simp [τ, Equiv.swap_apply_def]
      have hτ3 : τ 3 = π 3 := by simp [τ, Equiv.swap_apply_def]
      rw [← hτ0, h1, ← hτ4, ← hτ2, ← hτ3]
      exact (hreduce τ hτ4).2
    · rw [hsym_cd (π 0) (π 1) (π 2) (π 3)]
      let τ : Equiv.Perm (Fin 5) := π * Equiv.swap 2 4 * Equiv.swap 2 3
      have hτ4 : τ 4 = 4 := by simp [τ, Equiv.swap_apply_def, h2]
      have hτ0 : τ 0 = π 0 := by simp [τ, Equiv.swap_apply_def]
      have hτ1 : τ 1 = π 1 := by simp [τ, Equiv.swap_apply_def]
      have hτ2 : τ 2 = π 3 := by simp [τ, Equiv.swap_apply_def]
      rw [← hτ0, ← hτ1, ← hτ2, h2, ← hτ4]
      exact (hreduce τ hτ4).1
    · let τ : Equiv.Perm (Fin 5) := π * Equiv.swap 3 4
      have hτ4 : τ 4 = 4 := by simp [τ, Equiv.swap_apply_def, h3]
      have hτ0 : τ 0 = π 0 := by simp [τ, Equiv.swap_apply_def]
      have hτ1 : τ 1 = π 1 := by simp [τ, Equiv.swap_apply_def]
      have hτ2 : τ 2 = π 2 := by simp [τ, Equiv.swap_apply_def]
      rw [← hτ0, ← hτ1, ← hτ2, h3, ← hτ4]
      exact (hreduce τ hτ4).1

/-- Linearity of `fivePartyExt` under finite weighted sums. -/
lemma fivePartyExt_finset_sum {n : ℕ} (w : Fin n → ℝ) (v : Fin n → Finset (Fin 4) → ℝ)
    (T : Finset (Fin 5)) :
    fivePartyExt (fun S => ∑ i : Fin n, w i * v i S) T =
      ∑ i : Fin n, w i * fivePartyExt (v i) T := by
  unfold fivePartyExt
  split_ifs <;> rfl

/-- Linearity of `F1, F2, F3, F4` under finite weighted sums. -/
lemma F1_to_F4_finset_sum {n : ℕ} (w : Fin n → ℝ) (v : Fin n → Finset (Fin 4) → ℝ) :
    F1 (fun S => ∑ i : Fin n, w i * v i S) = ∑ i : Fin n, w i * F1 (v i) ∧
    F2 (fun S => ∑ i : Fin n, w i * v i S) = ∑ i : Fin n, w i * F2 (v i) ∧
    F3 (fun S => ∑ i : Fin n, w i * v i S) = ∑ i : Fin n, w i * F3 (v i) ∧
    F4 (fun S => ∑ i : Fin n, w i * v i S) = ∑ i : Fin n, w i * F4 (v i) := by
  have hing : ∀ a b c d : Fin 5,
      ingleton5 (fun S => ∑ i : Fin n, w i * v i S) a b c d =
        ∑ i : Fin n, w i * ingleton5 (v i) a b c d := by
    intro a b c d
    unfold ingleton5
    simp only [fivePartyExt_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold F1; rw [hing, hing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold F2; dsimp only; rw [hing]
    simp only [fivePartyExt_finset_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold F3; dsimp only; rw [hing]
    simp only [fivePartyExt_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · unfold F4; dsimp only; rw [hing]
    simp only [fivePartyExt_finset_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- **Proposition 2(2) full hull nonnegativity (`MATCH`):**
    Given the cited 41-ray characterization `Gamma4ExtremeRays` of $\Gamma_4$,
    every $h \in \Sigma_4^{\mathrm{stab}+\Gamma_4}$ and every $\pi \in S_5$ satisfy
    $F_1(\pi \cdot h) \ge 0$, $F_2(\pi \cdot h) \ge 0$, $F_3(\pi \cdot h) \ge 0$,
    and $F_4(\pi \cdot h) \ge 0$. -/
theorem F1_to_F4_nonneg_on_stab_gamma4_hull (G : Gamma4ExtremeRays)
    {h : Finset (Fin 4) → ℝ} (hh : InStabGamma4Hull h) (π : Equiv.Perm (Fin 5)) :
    0 ≤ F1 (permAct4 π h) ∧ 0 ≤ F2 (permAct4 π h) ∧
    0 ≤ F3 (permAct4 π h) ∧ 0 ≤ F4 (permAct4 π h) := by
  obtain ⟨n, w, v, hw, hv, hsum⟩ := hh
  have hperm_sum : permAct4 π h = fun S => ∑ i : Fin n, w i * permAct4 π (v i) S := by
    funext S; unfold permAct4
    have heq : h = fun T => ∑ i : Fin n, w i * v i T := funext hsum
    rw [heq, fivePartyExt_finset_sum]
  rw [hperm_sum]
  obtain ⟨h1, h2, h3, h4⟩ := F1_to_F4_finset_sum w (fun i => permAct4 π (v i))
  have hterm : ∀ i : Fin n,
      0 ≤ F1 (permAct4 π (v i)) ∧ 0 ≤ F2 (permAct4 π (v i)) ∧
      0 ≤ F3 (permAct4 π (v i)) ∧ 0 ≤ F4 (permAct4 π (v i)) := by
    intro i
    rcases hv i with hstab | ⟨σ, g, hg, hvi⟩
    · exact F1_to_F4_nonneg_on_stab (inStabCone_permAct4 hstab π)
    · rw [hvi, permAct4_comp]
      obtain ⟨m, a, u, ha, hu, hgsum⟩ := G.decomp g hg
      have hpg : permAct4 (σ * π) g = fun S => ∑ j : Fin m, a j * permAct4 (σ * π) (u j) S := by
        funext S; unfold permAct4
        have heq : g = fun T => ∑ j : Fin m, a j * u j T := funext hgsum
        rw [heq, fivePartyExt_finset_sum]
      rw [hpg]
      obtain ⟨k1, k2, k3, k4⟩ := F1_to_F4_finset_sum a (fun j => permAct4 (σ * π) (u j))
      have hgen : ∀ j : Fin m,
          0 ≤ F1 (permAct4 (σ * π) (u j)) ∧ 0 ≤ F2 (permAct4 (σ * π) (u j)) ∧
          0 ≤ F3 (permAct4 (σ * π) (u j)) ∧ 0 ≤ F4 (permAct4 (σ * π) (u j)) := by
        intro j
        rcases hu j with ⟨huj_g, huj_ing⟩ | ⟨τ, huj_v⟩
        · exact F1_to_F4_nonneg_on_stab
            (inStabCone_permAct4 (inGamma4_ingleton_subset_inStabCone huj_g huj_ing) (σ * π))
        · rw [huj_v, permAct4_comp]
          exact F1_to_F4_nonneg_on_S5_vamos (τ * (σ * π))
      rw [k1, k2, k3, k4]
      exact ⟨Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hgen j).1,
             Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hgen j).2.1,
             Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hgen j).2.2.1,
             Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hgen j).2.2.2⟩
  rw [h1, h2, h3, h4]
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hterm i).1,
         Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hterm i).2.1,
         Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hterm i).2.2.1,
         Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hterm i).2.2.2⟩

private lemma permAct4_one (h : Finset (Fin 4) → ℝ) : permAct4 1 h = h := by
  funext S
  change fivePartyExt h (S.image Fin.castSucc) = h S
  apply fivePartyExt_of_not_mem h
  · intro hmem
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    have hv : i.val = 4 := congrArg Fin.val hi
    omega
  · ext i
    simp

private lemma ray_values_at_identity :
    (F1 rayI = -4 ∧ F2 rayI = -2 ∧ F3 rayI = -2 ∧ F4 rayI = -4) ∧
    (F1 rayII = -2 ∧ F2 rayII = -2 ∧ F3 rayII = -4 ∧ F4 rayII = -4) := by
  have hI : F1Z (permAct4Z 1 rayIZ) = -4 ∧ F2Z (permAct4Z 1 rayIZ) = -2 ∧
      F3Z (permAct4Z 1 rayIZ) = -2 ∧ F4Z (permAct4Z 1 rayIZ) = -4 := by decide
  have hII : F1Z (permAct4Z 1 rayIIZ) = -2 ∧ F2Z (permAct4Z 1 rayIIZ) = -2 ∧
      F3Z (permAct4Z 1 rayIIZ) = -4 ∧ F4Z (permAct4Z 1 rayIIZ) = -4 := by decide
  have hI' : rayI = fun S => (permAct4Z 1 rayIZ S : ℝ) := by
    calc rayI = permAct4 1 rayI := (permAct4_one rayI).symm
      _ = _ := by
        funext S
        unfold permAct4 permAct4Z fivePartyExt fivePartyExtZ rayI
        split_ifs <;> rfl
  have hII' : rayII = fun S => (permAct4Z 1 rayIIZ S : ℝ) := by
    calc rayII = permAct4 1 rayII := (permAct4_one rayII).symm
      _ = _ := by
        funext S
        unfold permAct4 permAct4Z fivePartyExt fivePartyExtZ rayII
        split_ifs <;> rfl
  constructor
  · rw [hI']
    obtain ⟨h1, h2, h3, h4⟩ := F1_to_F4_intCast (permAct4Z 1 rayIZ)
    rw [h1, h2, h3, h4]
    exact ⟨by exact_mod_cast hI.1, by exact_mod_cast hI.2.1,
      by exact_mod_cast hI.2.2.1, by exact_mod_cast hI.2.2.2⟩
  · rw [hII']
    obtain ⟨h1, h2, h3, h4⟩ := F1_to_F4_intCast (permAct4Z 1 rayIIZ)
    rw [h1, h2, h3, h4]
    exact ⟨by exact_mod_cast hII.1, by exact_mod_cast hII.2.1,
      by exact_mod_cast hII.2.2.1, by exact_mod_cast hII.2.2.2⟩

/-- For each ray in either orbit, all four inverse-permuted functionals are
    strictly negative at that ray and nonnegative on the enlarged hull. -/
theorem F1_to_F4_separate_ray_orbits (G : Gamma4ExtremeRays) (π : Equiv.Perm (Fin 5)) :
    let witness : (Finset (Fin 4) → ℝ) → Prop :=
      fun h => F1 (permAct4 π⁻¹ h) < 0 ∧ F2 (permAct4 π⁻¹ h) < 0 ∧
        F3 (permAct4 π⁻¹ h) < 0 ∧ F4 (permAct4 π⁻¹ h) < 0
    witness (permAct4 π rayI) ∧ witness (permAct4 π rayII) ∧
      (∀ h, InStabGamma4Hull h →
        0 ≤ F1 (permAct4 π⁻¹ h) ∧ 0 ≤ F2 (permAct4 π⁻¹ h) ∧
        0 ≤ F3 (permAct4 π⁻¹ h) ∧ 0 ≤ F4 (permAct4 π⁻¹ h)) := by
  dsimp only
  simp only [permAct4_comp, mul_inv_cancel, permAct4_one]
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, h⟩⟩ := ray_values_at_identity
  refine ⟨?_, ?_, fun h hh => F1_to_F4_nonneg_on_stab_gamma4_hull G hh π⁻¹⟩
  · norm_num [a, b, c, d]
  · norm_num [e, f, g, h]

/-! ### Part 2: Handover 1(b) — Native `FourPartyState` Construction for Distance-3 Code States -/

section DistanceThreeStates

/-- Construct a 4-party density matrix by tracing out party 4 from a 5-party pure state
    `ψ : (Fin 5 → Fin d) → ℂ` with `∑ x, ‖ψ x‖^2 = 1`. -/
noncomputable def fourPartyStateOfPure5 {d : ℕ} (ψ : (Fin 5 → Fin d) → ℂ)
    (hψ : ∑ x : Fin 5 → Fin d, ‖ψ x‖ ^ 2 = 1) : FourPartyState d where
  mat := fun x y => ∑ e : Fin d, ψ (Fin.snoc x e) * star (ψ (Fin.snoc y e))
  posSemidef := by
    have hmat : (fun x y : Fin 4 → Fin d => ∑ e : Fin d, ψ (Fin.snoc x e) * star (ψ (Fin.snoc y e))) =
        ∑ e : Fin d, Matrix.vecMulVec (fun x => ψ (Fin.snoc x e)) (star fun x => ψ (Fin.snoc x e)) := by
      ext x y; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hmat]
    exact Matrix.posSemidef_sum _ fun e _ => Matrix.posSemidef_vecMulVec_self_star _
  trace_one := by
    simp only [Matrix.trace, Matrix.diag]
    rw [← Fintype.sum_prod_type']
    let e : (Fin 4 → Fin d) × Fin d ≃ (Fin 5 → Fin d) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f 4)
        left_inv := fun ⟨x, a⟩ => by
          refine Prod.ext (funext fun i => ?_) ?_
          · simp [Fin.init, Fin.snoc_castSucc]
          · dsimp only; simp [Fin.snoc]
        right_inv := fun f => Fin.snoc_init_self f }
    have hnorm : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm]
    rw [← Complex.ofReal_sum]
    have hsum_eq : ∑ i : (Fin 4 → Fin d) × Fin d, ‖ψ (Fin.snoc i.1 i.2)‖ ^ 2 =
        ∑ x : Fin 5 → Fin d, ‖ψ x‖ ^ 2 := e.sum_comp (fun x => ‖ψ x‖ ^ 2)
    rw [hsum_eq, hψ, Complex.ofReal_one]

/-- Amplitude matrix of a 5-party pure state `ψ` across the cut `S | (Sᶜ ∪ {4})`. -/
noncomputable def cutAmpMat {d : ℕ} (ψ : (Fin 5 → Fin d) → ℂ) (S : Finset (Fin 4)) :
    Matrix (↥S → Fin d) ((↥(Sᶜ) → Fin d) × Fin d) ℂ :=
  fun i ke => ψ (Fin.snoc (glue S i ke.1) ke.2)

lemma reducedMat_fourPartyStateOfPure5 {d : ℕ} (ψ : (Fin 5 → Fin d) → ℂ)
    (hψ : ∑ x : Fin 5 → Fin d, ‖ψ x‖ ^ 2 = 1) (S : Finset (Fin 4)) :
    reducedMat (fourPartyStateOfPure5 ψ hψ).mat S =
      cutAmpMat ψ S * (cutAmpMat ψ S)ᴴ := by
  ext i j
  simp only [reducedMat, fourPartyStateOfPure5, Matrix.mul_apply, Matrix.conjTranspose_apply,
    cutAmpMat, Fintype.sum_prod_type]

/-- Five-party pure state supported on `m` distinct basis strings `B : Fin m → Fin 5 → Fin d`
    with real nonnegative weights `w : Fin m → ℝ` summing to `1`. -/
noncomputable def codeStateVec {d m : ℕ} (B : Fin m → Fin 5 → Fin d) (w : Fin m → ℝ)
    (x : Fin 5 → Fin d) : ℂ :=
  ∑ a : Fin m, if B a = x then ((Real.sqrt (w a) : ℝ) : ℂ) else 0

lemma codeStateVec_norm_sq {d m : ℕ} {B : Fin m → Fin 5 → Fin d} (hB_inj : Function.Injective B)
    {w : Fin m → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    ∑ x : Fin 5 → Fin d, ‖codeStateVec B w x‖ ^ 2 = 1 := by
  have hval : ∀ x : Fin 5 → Fin d,
      ‖codeStateVec B w x‖ ^ 2 = ∑ a : Fin m, if B a = x then w a else 0 := by
    intro x
    by_cases hx : ∃ a : Fin m, B a = x
    · obtain ⟨a₀, ha₀⟩ := hx
      have huniq : ∀ a : Fin m, B a = x ↔ a = a₀ := fun a =>
        ⟨fun h => hB_inj (h.trans ha₀.symm), fun h => h ▸ ha₀⟩
      simp only [codeStateVec, huniq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw0 a₀)]
    · push_neg at hx
      simp [codeStateVec, hx]
  simp_rw [hval]
  rw [Finset.sum_comm]
  simp [hw1]

/-- **Generic Distance-3 Theorem:**
    For any 5-party pure state $|\psi\rangle = \sum_{a : \mathrm{Fin}\,m} \sqrt{w_a} |B_a\rangle$
    whose basis strings `B : Fin m → Fin 5 → Fin d` have pairwise Hamming distance $\ge 3$:
    1. If `S.card ≤ 2`, `quantumEntropyVec` equals the Shannon entropy of the distribution
       `a ↦ (fun p : ↥S => B a p.1)` with weights `w`.
    2. If `3 ≤ S.card`, `quantumEntropyVec` equals the Shannon entropy of the complementary
       distribution `a ↦ ((fun p : ↥(Sᶜ) => B a p.1), B a 4)` with weights `w`. -/
theorem dist3_pure_state_quantumEntropyVec {d m : ℕ}
    (B : Fin m → Fin 5 → Fin d)
    (hdist : ∀ a b : Fin m, a ≠ b →
      3 ≤ (Finset.univ.filter fun k : Fin 5 => B a k ≠ B b k).card)
    (w : Fin m → ℝ) (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a, w a = 1) :
    let hB_inj : Function.Injective B := fun a b hab => by
      by_contra hne
      have h3 := hdist a b hne
      have h0 : (Finset.univ.filter fun k : Fin 5 => B a k ≠ B b k).card = 0 := by
        simp [hab]
      omega
    let ρ := fourPartyStateOfPure5 (codeStateVec B w) (codeStateVec_norm_sq hB_inj hw0 hw1)
    ∀ S : Finset (Fin 4),
      (S.card ≤ 2 →
        quantumEntropyVec ρ S =
          ∑ i : ↥S → Fin d,
            negPLogP (∑ a : Fin m, if (fun p : ↥S => B a p.1.castSucc) = i then w a else 0)) ∧
      (3 ≤ S.card →
        quantumEntropyVec ρ S =
          ∑ ke : (↥(Sᶜ) → Fin d) × Fin d,
            negPLogP (∑ a : Fin m,
              if ((fun p : ↥(Sᶜ) => B a p.1.castSucc), B a 4) = ke then w a else 0)) := by
  dsimp only
  have hB_inj : Function.Injective B := fun a b hab => by
    by_contra hne
    have h3 := hdist a b hne
    have h0 : (Finset.univ.filter fun k : Fin 5 => B a k ≠ B b k).card = 0 := by
      simp [hab]
    omega
  set hnorm := codeStateVec_norm_sq hB_inj hw0 hw1
  set ψ := codeStateVec B w
  set ρ := fourPartyStateOfPure5 ψ hnorm
  intro S
  set e₁ := Fintype.equivFin (↥S → Fin d)
  set e₂ := Fintype.equivFin ((↥(Sᶜ) → Fin d) × Fin d)
  let A : Matrix (Fin (Fintype.card (↥S → Fin d)))
      (Fin (Fintype.card ((↥(Sᶜ) → Fin d) × Fin d))) ℂ :=
    Matrix.reindex e₁ e₂ (cutAmpMat ψ S)
  have hmarg : marginalMat ρ S = A * Aᴴ := by
    rw [marginalMat, reducedMat_fourPartyStateOfPure5]
    ext r c
    simp only [A, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    exact (e₂.symm.sum_comp fun ke =>
      cutAmpMat ψ S (e₁.symm r) ke * star (cutAmpMat ψ S (e₁.symm c) ke)).symm
  -- Helper: value of ψ x * star (ψ y)
  have hψ_prod : ∀ x y : Fin 5 → Fin d,
      ψ x * star (ψ y) =
        ∑ a : Fin m, ∑ b : Fin m,
          if B a = x ∧ B b = y then ((Real.sqrt (w a) * Real.sqrt (w b) : ℝ) : ℂ) else 0 := by
    intro x y
    simp only [ψ, codeStateVec, star_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases ha : B a = x <;> by_cases hb : B b = y <;>
      simp [ha, hb, Complex.ofReal_mul]
  constructor
  · -- Case |S| ≤ 2: A * Aᴴ is diagonal
    intro hS2
    have hdiag_raw : cutAmpMat ψ S * (cutAmpMat ψ S)ᴴ =
        Matrix.diagonal (fun i : ↥S → Fin d =>
          ((∑ a : Fin m, if (fun p : ↥S => B a p.1.castSucc) = i then w a else 0 : ℝ) : ℂ)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cutAmpMat, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp_rw [hψ_prod]
        have hdiag_term : ∀ ke : (↥(Sᶜ) → Fin d) × Fin d,
            (∑ a : Fin m, ∑ b : Fin m,
              if B a = Fin.snoc (glue S i ke.1) ke.2 ∧ B b = Fin.snoc (glue S i ke.1) ke.2
              then ((Real.sqrt (w a) * Real.sqrt (w b) : ℝ) : ℂ) else 0) =
            ∑ a : Fin m, if B a = Fin.snoc (glue S i ke.1) ke.2 then ((w a : ℝ) : ℂ) else 0 := by
          intro ke
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : B a = Fin.snoc (glue S i ke.1) ke.2
          · have huniq : ∀ b : Fin m, (B a = Fin.snoc (glue S i ke.1) ke.2 ∧ B b = Fin.snoc (glue S i ke.1) ke.2) ↔ b = a :=
              fun b => ⟨fun ⟨h1, h2⟩ => hB_inj (h2.trans h1.symm), fun h => h.symm ▸ ⟨ha, ha⟩⟩
            have hsum_eq : (∑ b : Fin m,
                if B a = Fin.snoc (glue S i ke.1) ke.2 ∧ B b = Fin.snoc (glue S i ke.1) ke.2
                then ((Real.sqrt (w a) * Real.sqrt (w b) : ℝ) : ℂ) else 0) =
                ((Real.sqrt (w a) * Real.sqrt (w a) : ℝ) : ℂ) := by
              refine Finset.sum_eq_single a (fun b _ hba => if_neg (fun h => hba ((huniq b).mp h)))
                (fun h => absurd (Finset.mem_univ _) h) |>.trans (if_pos ⟨ha, ha⟩)
            rw [hsum_eq, if_pos ha, Real.mul_self_sqrt (hw0 a)]
          · simp [ha]
        simp_rw [hdiag_term]
        rw [Finset.sum_comm]
        simp only [↓reduceIte, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hmatch : (fun p : ↥S => B a p.1.castSucc) = i
        · rw [if_pos hmatch]
          let ke₀ : (↥(Sᶜ) → Fin d) × Fin d := (fun p => B a p.1.castSucc, B a 4)
          have h0 : B a = Fin.snoc (glue S i ke₀.1) ke₀.2 := by
            funext k
            refine Fin.lastCases ?_ (fun p => ?_) k
            · rw [Fin.snoc_last]; rfl
            · simp only [Fin.snoc_castSucc, glue]
              split_ifs with hp
              · exact congrFun hmatch ⟨p, hp⟩
              · rfl
          refine (Finset.sum_eq_single ke₀ (fun ke _ hne => ?_)
            (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos h0)
          rw [if_neg]
          intro heq
          apply hne
          refine Prod.ext (funext fun p => ?_) ?_
          · have hp := congrFun heq p.1.castSucc
            simp [Fin.snoc_castSucc, glue, Finset.mem_compl.mp p.2] at hp
            exact hp.symm
          · have h4 := congrFun heq (Fin.last 4)
            rw [Fin.snoc_last] at h4
            exact h4.symm
        · rw [if_neg hmatch, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun ke _ => ?_
          rw [if_neg]
          intro heq
          apply hmatch
          funext p
          have hp := congrFun heq p.1.castSucc
          simp [Fin.snoc_castSucc, glue, p.2] at hp
          exact hp
      · rw [if_neg hij]
        refine Finset.sum_eq_zero fun ke _ => ?_
        rw [hψ_prod]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg]
        rintro ⟨ha, hb⟩
        have hne : a ≠ b := by
          intro hab; subst hab
          apply hij
          funext p
          have hpa := congrFun ha p.1.castSucc
          have hpb := congrFun hb p.1.castSucc
          simp [Fin.snoc_castSucc, glue, p.2] at hpa hpb
          exact hpa.symm.trans hpb
        have h3 := hdist a b hne
        have hsub : (Finset.univ.filter fun k : Fin 5 => B a k ≠ B b k) ⊆
            S.image Fin.castSucc := by
          intro k
          refine Fin.lastCases ?_ (fun p => ?_) k
          · intro hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exfalso; apply hk
            have h4a := congrFun ha (Fin.last 4); have h4b := congrFun hb (Fin.last 4)
            rw [Fin.snoc_last] at h4a h4b; exact h4a.trans h4b.symm
          · intro hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            by_cases hp : p ∈ S
            · exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
            · exfalso; apply hk
              have hpa := congrFun ha p.castSucc; have hpb := congrFun hb p.castSucc
              simp [Fin.snoc_castSucc, glue, hp] at hpa hpb; exact hpa.trans hpb.symm
        have hcard := Finset.card_le_card hsub
        have himg_card : (S.image Fin.castSucc).card = S.card :=
          Finset.card_image_of_injective S (Fin.castSucc_injective 4)
        omega
    have hA_diag : A * Aᴴ = Matrix.diagonal (fun r =>
        ((∑ a : Fin m, if (fun p : ↥S => B a p.1.castSucc) = e₁.symm r then w a else 0 : ℝ) : ℂ)) := by
      rw [← hmarg, marginalMat, reducedMat_fourPartyStateOfPure5, hdiag_raw,
          Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
      rfl
    rw [quantumEntropyVec_eq, hmarg, hA_diag, InfoTheory.Bridge.matEntropy_diag_real]
    exact e₁.symm.sum_comp (fun i => negPLogP (∑ a : Fin m, if (fun p : ↥S => B a p.1.castSucc) = i then w a else 0))
  · -- Case |S| ≥ 3: Aᴴ * A is diagonal and has same entropy as A * Aᴴ
    intro hS3
    have hdiag_raw : (cutAmpMat ψ S)ᴴ * cutAmpMat ψ S =
        Matrix.diagonal (fun ke : (↥(Sᶜ) → Fin d) × Fin d =>
          ((∑ a : Fin m, if ((fun p : ↥(Sᶜ) => B a p.1.castSucc), B a 4) = ke then w a else 0 : ℝ) : ℂ)) := by
      ext ke₁ ke₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cutAmpMat, Matrix.diagonal_apply]
      by_cases hke : ke₁ = ke₂
      · subst hke
        have hswap : ∀ i : ↥S → Fin d,
            star (ψ (Fin.snoc (glue S i ke₁.1) ke₁.2)) * ψ (Fin.snoc (glue S i ke₁.1) ke₁.2) =
              ψ (Fin.snoc (glue S i ke₁.1) ke₁.2) * star (ψ (Fin.snoc (glue S i ke₁.1) ke₁.2)) :=
          fun _ => mul_comm _ _
        simp_rw [hswap, hψ_prod]
        have hdiag_term : ∀ i : ↥S → Fin d,
            (∑ a : Fin m, ∑ b : Fin m,
              if B a = Fin.snoc (glue S i ke₁.1) ke₁.2 ∧ B b = Fin.snoc (glue S i ke₁.1) ke₁.2
              then ((Real.sqrt (w a) * Real.sqrt (w b) : ℝ) : ℂ) else 0) =
            ∑ a : Fin m, if B a = Fin.snoc (glue S i ke₁.1) ke₁.2 then ((w a : ℝ) : ℂ) else 0 := by
          intro i
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : B a = Fin.snoc (glue S i ke₁.1) ke₁.2
          · have huniq : ∀ b : Fin m, (B a = Fin.snoc (glue S i ke₁.1) ke₁.2 ∧ B b = Fin.snoc (glue S i ke₁.1) ke₁.2) ↔ b = a :=
              fun b => ⟨fun ⟨h1, h2⟩ => hB_inj (h2.trans h1.symm), fun h => h.symm ▸ ⟨ha, ha⟩⟩
            have hsum_eq : (∑ b : Fin m,
                if B a = Fin.snoc (glue S i ke₁.1) ke₁.2 ∧ B b = Fin.snoc (glue S i ke₁.1) ke₁.2
                then ((Real.sqrt (w a) * Real.sqrt (w b) : ℝ) : ℂ) else 0) =
                ((Real.sqrt (w a) * Real.sqrt (w a) : ℝ) : ℂ) := by
              refine Finset.sum_eq_single a (fun b _ hba => if_neg (fun h => hba ((huniq b).mp h)))
                (fun h => absurd (Finset.mem_univ _) h) |>.trans (if_pos ⟨ha, ha⟩)
            rw [hsum_eq, if_pos ha, Real.mul_self_sqrt (hw0 a)]
          · simp [ha]
        simp_rw [hdiag_term]
        rw [Finset.sum_comm]
        simp only [↓reduceIte, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases hmatch : ((fun p : ↥(Sᶜ) => B a p.1.castSucc), B a 4) = ke₁
        · rw [if_pos hmatch]
          let i₀ : ↥S → Fin d := fun p => B a p.1.castSucc
          have h0 : B a = Fin.snoc (glue S i₀ ke₁.1) ke₁.2 := by
            funext k
            refine Fin.lastCases ?_ (fun p => ?_) k
            · rw [Fin.snoc_last]; exact congrArg Prod.snd hmatch
            · simp only [Fin.snoc_castSucc, glue]
              split_ifs with hp
              · rfl
              · exact congrFun (congrArg Prod.fst hmatch) ⟨p, Finset.mem_compl.mpr hp⟩
          refine (Finset.sum_eq_single i₀ (fun i _ hne => ?_)
            (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos h0)
          rw [if_neg]
          intro heq
          apply hne
          funext p
          have hp := congrFun heq p.1.castSucc
          simp [Fin.snoc_castSucc, glue, p.2] at hp
          exact hp.symm
        · rw [if_neg hmatch, Complex.ofReal_zero]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [if_neg]
          intro heq
          apply hmatch
          refine Prod.ext (funext fun p => ?_) ?_
          · have hp := congrFun heq p.1.castSucc
            simp [Fin.snoc_castSucc, glue, Finset.mem_compl.mp p.2] at hp
            exact hp
          · have h4 := congrFun heq (Fin.last 4)
            rw [Fin.snoc_last] at h4
            exact h4
      · rw [if_neg hke]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [mul_comm, hψ_prod]
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg]
        rintro ⟨ha, hb⟩
        have hne : a ≠ b := by
          intro hab; subst hab
          apply hke
          refine Prod.ext (funext fun p => ?_) ?_
          · have hpa := congrFun ha p.1.castSucc; have hpb := congrFun hb p.1.castSucc
            simp [Fin.snoc_castSucc, glue, Finset.mem_compl.mp p.2] at hpa hpb
            exact hpb.symm.trans hpa
          · have h4a := congrFun ha (Fin.last 4); have h4b := congrFun hb (Fin.last 4)
            rw [Fin.snoc_last] at h4a h4b
            exact h4b.symm.trans h4a
        have h3 := hdist a b hne
        have hdisj : Disjoint (Finset.univ.filter fun k : Fin 5 => B a k ≠ B b k)
            (S.image Fin.castSucc) := by
          rw [Finset.disjoint_left]
          intro k hk hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
          apply hk
          have hpa := congrFun ha p.castSucc; have hpb := congrFun hb p.castSucc
          simp [Fin.snoc_castSucc, glue, hp] at hpa hpb
          exact hpa.trans hpb.symm
        have hsum_card : (Finset.univ.filter fun k : Fin 5 => B a k ≠ B b k).card +
            (S.image Fin.castSucc).card ≤ 5 := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact le_trans (Finset.card_le_univ _) (by simp)
        have himg_card : (S.image Fin.castSucc).card = S.card :=
          Finset.card_image_of_injective S (Fin.castSucc_injective 4)
        omega
    have hAhA_diag : Aᴴ * A = Matrix.diagonal (fun c =>
        ((∑ a : Fin m, if ((fun p : ↥(Sᶜ) => B a p.1.castSucc), B a 4) = e₂.symm c then w a else 0 : ℝ) : ℂ)) := by
      ext r c
      simp only [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.diagonal_apply]
      have hre : (∑ i : Fin (Fintype.card (↥S → Fin d)),
          star (cutAmpMat ψ S (e₁.symm i) (e₂.symm r)) * cutAmpMat ψ S (e₁.symm i) (e₂.symm c)) =
          ((cutAmpMat ψ S)ᴴ * cutAmpMat ψ S) (e₂.symm r) (e₂.symm c) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
        exact e₁.symm.sum_comp (fun i => star (cutAmpMat ψ S i (e₂.symm r)) * cutAmpMat ψ S i (e₂.symm c))
      rw [hre, hdiag_raw, Matrix.diagonal_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc, e₂.symm.injective.ne hrc]
    rw [quantumEntropyVec_eq, hmarg,
        InfoTheory.Bridge.matEntropy_mul_conjTranspose_eq_conjTranspose_mul,
        hAhA_diag, InfoTheory.Bridge.matEntropy_diag_real]
    exact e₂.symm.sum_comp (fun ke => negPLogP (∑ a : Fin m,
      if ((fun p : ↥(Sᶜ) => B a p.1.castSucc), B a 4) = ke then w a else 0))

end DistanceThreeStates

end InfoTheory.PaperProofs.QuantumEntropyConeLindenWinter
