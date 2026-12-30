import InfoTheory.PaperProofs.BscReliabilityDelsarteLpSupport.Sandwich
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.LinearAlgebra.Pi
import Lean.Util.CollectAxioms

/-!
# Finite box-capped Delsarte spectra

We separate the image of a shell box from the cone of nonnegative Delsarte moments and
nonnegative excess mass. The separating functional yields a normalized dual polynomial.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Finset

/-- The zero-degree normalized Krawtchouk polynomial is constant one. -/
private lemma normKrawtchouk_degree_zero (n i : ℕ) : krawtchoukNorm n 0 i = 1 := by
  simp [krawtchoukNorm, krawtchouk, realChoose]

/-- A lower bound on every normalized dual objective gives a primal spectrum of exact mass.
The cap at index zero is immaterial since the primal fixes `A 0 = 1`. -/
theorem delsarte_box_primal_of_dual_lower {n : ℕ} {M : ℝ} (hM : 1 ≤ M)
    (cap : Fin (n + 1) → ℝ) (hcap : ∀ i, 0 ≤ cap i)
    (hdual : ∀ c : Fin (n + 1) → ℝ, c 0 = 1 → (∀ j, 0 ≤ c j) →
      let g : Fin (n + 1) → ℝ := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
      M ≤ g 0 + ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0,
        cap i * max (g i) 0) :
    ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n M A ∧ ∀ i, i ≠ 0 → A i ≤ cap i := by
  classical
  let X := Fin (n + 1) → ℝ
  let e : X := fun i => if i = 0 then 1 else 0
  let upper : X := fun i => if i = 0 then 1 else cap i
  let B : Set X := Set.pi Set.univ (fun i => Set.Icc (e i) (upper i))
  have he_feasible : DelsarteFeasible n 1 e := singleton_delsarteFeasible n
  have hB_compact : IsCompact B := isCompact_univ_pi fun _ => isCompact_Icc
  have hB_convex : Convex ℝ B := convex_pi fun _ _ => convex_Icc _ _
  have hB_intro (A : X) (h0 : A 0 = 1) (hpos : ∀ i, 0 ≤ A i)
      (hle : ∀ i, i ≠ 0 → A i ≤ cap i) : A ∈ B := by
    intro i _
    change e i ≤ A i ∧ A i ≤ upper i
    by_cases hi : i = 0
    · subst i
      simp [e, upper, h0]
    · simpa [e, upper, hi] using And.intro (hpos i) (hle i hi)
  have hB_zero (A : X) (hA : A ∈ B) : A 0 = 1 := by
    simpa [e, upper] using hA 0 (Set.mem_univ _)
  have hB_nonneg (A : X) (hA : A ∈ B) (i : Fin (n + 1)) : 0 ≤ A i :=
    (he_feasible.nonneg i).trans (hA i (Set.mem_univ _)).1
  have hB_cap (A : X) (hA : A ∈ B) (i : Fin (n + 1)) (hi : i ≠ 0) : A i ≤ cap i := by
    have h := (hA i (Set.mem_univ _)).2
    simpa [upper, hi] using h
  let Q : X →ₗ[ℝ] X :=
    { toFun := fun A j => ∑ i, A i * krawtchoukNorm n j.1 i.1
      map_add' := fun A A' => by
        ext j
        change ∑ i, (A i + A' i) * krawtchoukNorm n j.1 i.1 =
          (∑ i, A i * krawtchoukNorm n j.1 i.1) + ∑ i, A' i * krawtchoukNorm n j.1 i.1
        simp only [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a A => by
        ext j
        change ∑ i, (a * A i) * krawtchoukNorm n j.1 i.1 =
          a * ∑ i, A i * krawtchoukNorm n j.1 i.1
        simp only [Finset.mul_sum, mul_assoc] }
  have hQ_apply (A : X) (j : Fin (n + 1)) : Q A j =
      ∑ i, A i * krawtchoukNorm n j.1 i.1 := rfl
  have hQ_zero (A : X) : Q A 0 = ∑ i, A i := by
    simp [hQ_apply, normKrawtchouk_degree_zero]
  have hQ_cont : Continuous Q := by
    change Continuous (fun A : X => fun j : Fin (n + 1) =>
      ∑ i, A i * krawtchoukNorm n j.1 i.1)
    fun_prop
  let shift : X := Pi.single 0 (-M)
  let K : Set X := (fun x : X => shift + x) '' (Q '' B)
  let cone := ProperCone.positive ℝ X
  have hex : ∃ A ∈ B, 0 ≤ shift + Q A := by
    by_contra hnone
    have hdisjoint : Disjoint K (cone : Set X) := by
      rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ hy
      exact hnone ⟨A, hA, ProperCone.mem_positive.mp hy⟩
    have hK_convex : Convex ℝ K := (hB_convex.linear_image Q).translate shift
    have hK_compact : IsCompact K :=
      (hB_compact.image hQ_cont).image (continuous_const.add continuous_id)
    obtain ⟨f, hf_cone, hf_box⟩ := cone.hyperplane_separation hK_convex hK_compact hdisjoint
    let w : X := fun j => f (Pi.single j 1)
    have hw (j : Fin (n + 1)) : 0 ≤ w j := by
      apply hf_cone
      rw [ProperCone.mem_positive]
      intro k
      change (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : X) k
      by_cases hkj : k = j
      · subst k
        simp
      · simp [Pi.single_eq_of_ne hkj]
    have hf_eval (x : X) : f x = ∑ j, w j * x j := by
      calc
        f x = f (∑ j, Pi.single j (x j)) :=
          congrArg f (LinearMap.sum_single_apply (fun _ : Fin (n + 1) => ℝ) x).symm
        _ = ∑ j, w j * x j := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hs : Pi.single j (x j) = x j • Pi.single j (1 : ℝ) := by
            rw [← Pi.single_smul]
            simp
          rw [hs, map_smul]
          exact mul_comm _ _
    have hf_shift : f shift = -(w 0 * M) := by
      rw [hf_eval, Finset.sum_eq_single 0]
      · simp [shift]
      · intro j _ hj
        simp [shift, Pi.single_eq_of_ne hj]
      · simp
    have hw_zero_pos : 0 < w 0 := by
      by_contra! hw_zero_le
      have hw_zero : w 0 = 0 := le_antisymm hw_zero_le (hw 0)
      have he_cap : ∀ i, i ≠ 0 → e i ≤ cap i := by
        intro i hi
        simpa [e, hi] using hcap i
      have he_box : e ∈ B := hB_intro e he_feasible.A0_eq_one he_feasible.nonneg he_cap
      have he_pre : Q e ∈ cone := by
        rw [ProperCone.mem_positive]
        intro j
        exact he_feasible.krawtchouk_nonneg j
      have hneg := hf_box (shift + Q e) ⟨Q e, ⟨e, he_box, rfl⟩, rfl⟩
      rw [map_add, hf_shift, hw_zero, zero_mul, neg_zero, zero_add] at hneg
      exact (not_lt_of_ge (hf_cone (Q e) he_pre)) hneg
    let c : X := fun j => w j / w 0
    have hc_zero : c 0 = 1 := div_self hw_zero_pos.ne'
    have hc_nonneg (j : Fin (n + 1)) : 0 ≤ c j := div_nonneg (hw j) hw_zero_pos.le
    have hscale (j : Fin (n + 1)) : w 0 * c j = w j := by
      rw [mul_comm]
      exact div_mul_cancel₀ _ hw_zero_pos.ne'
    let g : X := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
    let Amax : X := fun i => if i = 0 then 1 else if 0 ≤ g i then cap i else 0
    have hAmax_box : Amax ∈ B := by
      refine hB_intro Amax (by simp [Amax]) ?_ ?_
      · intro i
        unfold Amax
        split_ifs <;> first | exact zero_le_one | exact hcap i | exact le_rfl
      · intro i hi
        simp only [Amax, hi, ↓reduceIte]
        split_ifs <;> first | exact le_rfl | exact hcap i
    have hweighted : ∑ j, c j * Q Amax j = ∑ i, Amax i * g i := by
      simp only [hQ_apply, g, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hf_Q : f (Q Amax) = w 0 * ∑ i, Amax i * g i := by
      rw [hf_eval, ← hweighted, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, hscale]
    have hvalue : ∑ i, Amax i * g i = g 0 +
        ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0, cap i * max (g i) 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))]
      congr 1
      · simp [Amax]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi0 := (Finset.mem_erase.mp hi).1
        by_cases hgi : 0 ≤ g i
        · simp [Amax, hi0, hgi]
        · simp [Amax, hi0, hgi, max_eq_right (le_of_not_ge hgi)]
    have hneg := hf_box (shift + Q Amax) ⟨Q Amax, ⟨Amax, hAmax_box, rfl⟩, rfl⟩
    rw [map_add, hf_shift, hf_Q, hvalue] at hneg
    have hbound : M ≤ g 0 + ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0,
        cap i * max (g i) 0 := hdual c hc_zero hc_nonneg
    linarith [mul_le_mul_of_nonneg_left hbound hw_zero_pos.le]
  obtain ⟨A, hAB, hA⟩ := hex
  have hmass : M ≤ ∑ i, A i := by
    have h := hA 0
    change 0 ≤ shift 0 + Q A 0 at h
    rw [show shift 0 = -M by simp [shift], hQ_zero] at h
    linarith
  have hmoment (j : Fin (n + 1)) : 0 ≤ ∑ i, A i * krawtchoukNorm n j.1 i.1 := by
    rw [← hQ_apply]
    by_cases hj : j = 0
    · subst j
      rw [hQ_zero]
      exact Finset.sum_nonneg fun i _ => hB_nonneg A hAB i
    · have h := hA j
      change 0 ≤ shift j + Q A j at h
      simpa [shift, Pi.single_eq_of_ne hj] using h
  have hA_feasible : DelsarteFeasible n (∑ i, A i) A :=
    ⟨hB_zero A hAB, hB_nonneg A hAB, rfl, hmoment⟩
  obtain ⟨A', hA', hle, _⟩ := delsarteFeasible_mix_singleton hA_feasible hM hmass
  exact ⟨A', hA', fun i hi =>
    (hle i (Nat.pos_of_ne_zero (fun h => hi (Fin.ext h)))).trans (hB_cap A hAB i hi)⟩

/-- At fixed `n`, the dual expression from the box-capped spectra theorem suffices for the
exact primal caps and minimum distance. -/
theorem box_capped_primal_of_dual_lower {n : ℕ} (hn : 0 < n) {M d : ℝ}
    (hM : 1 ≤ M) (hd : 0 < d)
    (hdual : ∀ c : Fin (n + 1) → ℝ, c 0 = 1 → (∀ j, 0 ≤ c j) →
      let g : Fin (n + 1) → ℝ := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
      M ≤ g 0 + 2 * M *
        ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)),
          binomWeight n i.1 * max (g i) 0) :
    ∃ A : Fin (n + 1) → ℝ, DelsarteFeasible n M A ∧
      (∀ i, 0 < i.1 → (i.1 : ℝ) < (n : ℝ) * d → A i = 0) ∧
      (∀ i, 0 < i.1 → A i ≤ 2 * M * binomWeight n i.1) := by
  classical
  let cap : Fin (n + 1) → ℝ := fun i =>
    if (n : ℝ) * d ≤ (i.1 : ℝ) then 2 * M * binomWeight n i.1 else 0
  have hnd : 0 < (n : ℝ) * d := mul_pos (Nat.cast_pos.mpr hn) hd
  have hcap0 : cap 0 = 0 := by simp [cap, not_le_of_gt hnd]
  have hbinom (i : Fin (n + 1)) : 0 ≤ 2 * M * binomWeight n i.1 := by
    have hM0 : 0 ≤ M := by linarith
    unfold binomWeight
    positivity
  have hcap (i : Fin (n + 1)) : 0 ≤ cap i := by
    unfold cap
    split_ifs
    · exact hbinom i
    · exact le_rfl
  have hdualc (c : Fin (n + 1) → ℝ) (hc0 : c 0 = 1) (hc : ∀ j, 0 ≤ c j) :
      let g : Fin (n + 1) → ℝ := fun i => ∑ j, c j * krawtchoukNorm n j.1 i.1
      M ≤ g 0 + ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0,
        cap i * max (g i) 0 := by
    intro g
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).erase 0, cap i * max (g i) 0 =
        2 * M * ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter
          (fun i => (n : ℝ) * d ≤ (i.1 : ℝ)), binomWeight n i.1 * max (g i) 0 := by
      calc
        _ = ∑ i, cap i * max (g i) 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1))), hcap0,
            zero_mul, zero_add]
        _ = _ := by
          rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : (n : ℝ) * d ≤ (i.1 : ℝ) <;> simp [cap, hi, mul_assoc]
    rw [hsum]
    exact hdual c hc0 hc
  obtain ⟨A, hA, hA_cap⟩ := delsarte_box_primal_of_dual_lower hM cap hcap hdualc
  refine ⟨A, hA, ?_, ?_⟩
  · intro i hi hid
    have hi0 : i ≠ 0 := by intro heq; simp [heq] at hi
    exact le_antisymm (by simpa [cap, not_le_of_gt hid] using hA_cap i hi0) (hA.nonneg i)
  · intro i hi
    have hi0 : i ≠ 0 := by intro heq; simp [heq] at hi
    refine (hA_cap i hi0).trans ?_
    unfold cap
    split_ifs
    · exact le_rfl
    · exact hbinom i

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``delsarte_box_primal_of_dual_lower, ``box_capped_primal_of_dual_lower] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
