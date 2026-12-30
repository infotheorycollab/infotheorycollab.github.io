import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Converse
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Layers

/-! Generic parity-check completion under a Hall-type condition. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

/-- A nonzero polynomial of total degree below the field size has a nonvanishing point. -/
theorem exists_eval_ne_zero {σ F : Type*} [Finite σ] [Field F] [Finite F] (P : MvPolynomial σ F)
    (hP : P ≠ 0) (hd : P.totalDegree < Nat.card F) : ∃ x : σ → F, MvPolynomial.eval x P ≠ 0 := by
  by_contra h
  push Not at h
  have : Fintype F := Fintype.ofFinite F
  refine hP (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P (fun _ => univ) (fun i => ?_)
    fun x _ => h x)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact (MvPolynomial.degreeOf_le_totalDegree P i).trans_lt hd

/-- Over every sufficiently large finite field, one matrix with a prescribed support pattern has
all its matchable square minors nonzero. -/
theorem generic_matrix {ρ R : Type*} [Fintype ρ] [Fintype R] (P : ρ → R → Prop) :
    ∃ Q : ℕ, ∀ (F : Type) [Field F] [Finite F], Q < Nat.card F →
      ∃ H : ρ → R → F, (∀ a v, H a v ≠ 0 ↔ P a v) ∧
        ∀ (p : ℕ) (f : Fin p → ρ) (g : Fin p → R), Function.Injective f → Function.Injective g →
          (∀ i, P (f i) (g i)) → (Matrix.of fun a b => H (f a) (g b)).det ≠ 0 := by
  let I := Σ p : Fin (Fintype.card ρ + 1), (Fin p → ρ) × (Fin p → R)
  let ok : I → Prop := fun x => Function.Injective x.2.1 ∧ Function.Injective x.2.2 ∧
    ∀ i, P (x.2.1 i) (x.2.2 i)
  refine ⟨Fintype.card (ρ × R) + Fintype.card I * Fintype.card ρ, fun F _ _ hF => ?_⟩
  let M : ρ → R → MvPolynomial (ρ × R) F := fun a v => if P a v then MvPolynomial.X (a, v) else 0
  let D : I → MvPolynomial (ρ × R) F := fun x =>
    (Matrix.of fun a b => M (x.2.1 a) (x.2.2 b)).det
  have hM : ∀ a v, (M a v).totalDegree ≤ 1 := fun a v => by
    simp only [M]; split_ifs
    · rw [MvPolynomial.totalDegree_X]
    · simp
  have hD : ∀ x, (D x).totalDegree ≤ Fintype.card ρ := fun x => by
    simp only [D, Matrix.det_apply]
    refine MvPolynomial.totalDegree_finsetSum_le fun s _ => ?_
    refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hM _ _).trans ?_
    have := x.1.2
    simp; omega
  have hD0 : ∀ x, ok x → D x ≠ 0 := fun x hx h0 => by
    obtain ⟨h1, h2, h3⟩ := hx
    let y : ρ × R → F := fun e => if ∃ i, x.2.1 i = e.1 ∧ x.2.2 i = e.2 then 1 else 0
    have h4 : MvPolynomial.eval y (D x) = 1 := by
      simp only [D]
      rw [RingHom.map_det]
      have : (MvPolynomial.eval y).mapMatrix (Matrix.of fun a b => M (x.2.1 a) (x.2.2 b)) = 1 := by
        ext a b
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab
          have : ∃ i, x.2.1 i = x.2.1 a ∧ x.2.2 i = x.2.2 a := ⟨a, rfl, rfl⟩
          simp [M, h3 a, y, this]
        · have : ¬ ∃ i, x.2.1 i = x.2.1 a ∧ x.2.2 i = x.2.2 b := by
            rintro ⟨i, e1, e2⟩
            exact hab ((h1 e1).symm.trans (h2 e2))
          simp only [M]
          split_ifs
          · simp [y, this]
          · simp
      rw [this, Matrix.det_one]
    rw [h0, map_zero] at h4
    exact zero_ne_one h4
  let Q : MvPolynomial (ρ × R) F := (∏ e ∈ univ.filter (fun e : ρ × R => P e.1 e.2),
    MvPolynomial.X e) * ∏ x ∈ univ.filter ok, D x
  have hQ0 : Q ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ => MvPolynomial.X_ne_zero e)
      (Finset.prod_ne_zero_iff.mpr fun x hx => hD0 x (by simpa using hx))
  have hQd : Q.totalDegree < Nat.card F := by
    refine lt_of_le_of_lt ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)) hF
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      simp only [MvPolynomial.totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
      exact Finset.card_le_univ _
    · refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun x _ => hD x).trans ?_
      rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
  obtain ⟨x, hx⟩ := exists_eval_ne_zero Q hQ0 hQd
  simp only [Q, map_mul, MvPolynomial.eval_prod] at hx
  have hx1 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hx)
  have hx2 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)
  refine ⟨fun a v => MvPolynomial.eval x (M a v), fun a v => ?_, fun p f g hf hg hp => ?_⟩
  · by_cases h : P a v
    · have := hx1 (a, v) (by simpa using h)
      simpa [M, h] using this
    · simp [M, h]
  · have hpc : p < Fintype.card ρ + 1 := by
      have := Fintype.card_le_of_injective f hf
      simp at this; omega
    have := hx2 ⟨⟨p, hpc⟩, f, g⟩ (by simpa [ok] using ⟨hf, hg, hp⟩)
    simp only [D] at this
    rw [RingHom.map_det] at this
    exact this

variable {L R : Type*} [Fintype L] [Fintype R]

/-- The code with parity-check rows `H`. -/
def kernelCode {F ρ : Type*} [Field F] [Fintype ρ] (H : ρ → R → F) : Submodule F (R → F) :=
  LinearMap.ker (Matrix.of H).mulVecLin

theorem mem_kernelCode {F ρ : Type*} [Field F] [Fintype ρ] {H : ρ → R → F} {x : R → F} :
    x ∈ kernelCode H ↔ ∀ a, ∑ v, H a v * x v = 0 := by
  rw [kernelCode, LinearMap.mem_ker]
  constructor
  · intro h a; exact congrFun h a
  · intro h; funext a; exact h a

theorem row_mem_dualCode {F ρ : Type*} [Field F] [Fintype ρ] (H : ρ → R → F) (a : ρ) :
    H a ∈ dualCode (kernelCode H) := fun _ hc => mem_kernelCode.mp hc a

/-- Lemma 1: a check system without 4-cycles that satisfies the Hall conditions `|N(U)| ≥ |U|`
for `|U| < j` and `|N(U)| ≥ |U| + k` for `|U| ≥ j` can be completed by dense rows, over every
sufficiently large finite field, to a parity-check matrix with `n - k` independent rows whose
first rows have exactly the given supports and whose kernel is an `(n, k, r, t)` code of
minimum distance `n - k + 2 - j`. -/
theorem hall_completion (A : L → Finset R) {n k r t : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hn : Fintype.card R = n) (hm : Fintype.card L + k ≤ n) (hA : ∀ c, (A c).card ≤ r + 1)
    (hdeg : ∀ v, t ≤ deg A v) (h4 : ∀ c c', c ≠ c' → (A c ∩ A c').card ≤ 1)
    (hs : ∀ U : Finset L, U.Nonempty → U.card < jPar k r → U.card ≤ (nbhd A U).card)
    (hl : ∀ U : Finset L, U.Nonempty → jPar k r ≤ U.card → U.card + k ≤ (nbhd A U).card) :
    ∃ Q : ℕ, ∀ (F : Type) [Field F] [Finite F], Q < Nat.card F →
      ∃ H : L ⊕ Fin (n - k - Fintype.card L) → R → F,
        (∀ c v, H (Sum.inl c) v ≠ 0 ↔ v ∈ A c) ∧ LinearIndependent F H ∧
        finrank F (kernelCode H) = k ∧ HasAvailability (kernelCode H) r t ∧
        minDist (kernelCode H) = n - k + 2 - jPar k r := by
  set w := n - k - Fintype.card L with hw
  let P : L ⊕ Fin w → R → Prop := fun a v => a.elim (fun c => v ∈ A c) (fun _ => True)
  obtain ⟨Q, hQ⟩ := generic_matrix P
  refine ⟨Q, fun F _ _ hF => ?_⟩
  obtain ⟨H, hsupp, hdet⟩ := hQ F hF
  have hrows : Fintype.card (L ⊕ Fin w) = n - k := by simp; omega
  have hall : ∀ U : Finset L, U.card ≤ (nbhd A U).card := fun U => by
    rcases U.eq_empty_or_nonempty with rfl | h
    · simp
    · by_cases h' : U.card < jPar k r
      · exact hs U h h'
      · have := hl U h (not_lt.mp h'); omega
  -- independent rows
  have hrow : LinearIndependent F H := by
    obtain ⟨e, he, heA⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective A).mp hall
    have hcard : w ≤ (univ \ univ.image e).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_image_of_injective _ he, Finset.card_univ]; omega
    obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
    let d : Fin w ≃ T := (T.equivFinOfCardEq hTc).symm
    let g : L ⊕ Fin w → R := Sum.elim e (fun i => (d i : R))
    have hg : Function.Injective g := by
      refine Function.Injective.sumElim he (Subtype.val_injective.comp d.injective) fun c i h => ?_
      have := hT (d i).2
      rw [Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, h⟩)
    let f : Fin (Fintype.card (L ⊕ Fin w)) ≃ L ⊕ Fin w := (Fintype.equivFin _).symm
    have hne := hdet _ f (g ∘ f) f.injective (hg.comp f.injective) (fun i => by
      rcases h : f i with c | j
      · simp only [P, h, Function.comp, Sum.elim_inl, g]; exact heA c
      · simp [P])
    rw [Fintype.linearIndependent_iff]
    intro a ha b
    have h1 := Matrix.eq_zero_of_vecMul_eq_zero hne (v := a ∘ f) (by
      funext j
      have h2 := congrFun ha (g (f j))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
      refine Eq.trans ?_ h2
      exact (Equiv.sum_comp f (fun x => a x * H x (g (f j)))))
    simpa using congrFun h1 (f.symm b)
  have hdim : finrank F (kernelCode H) = k := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.of H).mulVecLin
    have h2 : finrank F (LinearMap.range (Matrix.of H).mulVecLin) = Fintype.card (L ⊕ Fin w) :=
      LinearIndependent.rank_matrix (M := Matrix.of H) hrow
    rw [h2, hrows, Module.finrank_pi, hn] at h1
    unfold kernelCode; omega
  have hsuppA : ∀ c, supp (H (Sum.inl c)) = A c := fun c => by
    ext v; rw [mem_supp]; exact hsupp _ _
  have hav : HasAvailability (kernelCode H) r t := by
    intro v
    have hcard : Fintype.card (Fin t) ≤ Fintype.card (univ.filter (fun c => v ∈ A c)) := by
      rw [Fintype.card_fin, Fintype.card_coe]; exact hdeg v
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hmem : ∀ s, v ∈ A (e s) := fun s => (Finset.mem_filter.mp (e s).2).2
    refine ⟨fun s => (A (e s)).erase v, fun s => ⟨?_, ?_⟩, fun s s' hss => ?_⟩
    · rw [Finset.card_erase_of_mem (hmem s)]; have := hA (e s); omega
    · exact recoverable_of_dual (row_mem_dualCode H (Sum.inl (e s : L)))
        ((hsupp _ _).mpr (hmem s)) (by rw [hsuppA]) (Finset.notMem_erase _ _)
    · rw [Finset.disjoint_left]
      intro u hu hu'
      rw [Finset.mem_erase] at hu hu'
      have hne : (e s : L) ≠ e s' := fun h => hss (e.injective (Subtype.ext h))
      exact hu.1 (Finset.card_le_one.mp (h4 _ _ hne) u (Finset.mem_inter.mpr ⟨hu.2, hu'.2⟩) v
        (Finset.mem_inter.mpr ⟨hmem s, hmem s'⟩))
  refine ⟨H, fun c v => hsupp _ _, hrow, hdim, hav, ?_⟩
  have hconv := converse hr (hav.twoChecks ht) hdim hk
  rw [hn] at hconv
  refine le_antisymm (by omega) ?_
  refine le_minDist (by omega) fun c hc h0 => ?_
  by_contra hlt
  have hcpos : 0 < (supp c).card := Finset.card_pos.mpr (by
    rw [Finset.nonempty_iff_ne_empty]; exact fun e => h0 ((supp_eq_empty c).mp e))
  -- pad the support to exactly `n - k - j + 1` coordinates
  obtain ⟨S, hS1, hS2⟩ := Finset.exists_superset_card_eq (s := supp c)
    (n := n - k + 1 - jPar k r) (by omega) (by rw [hn]; omega)
  -- match the columns of `S` into rows
  let rowsOf : S → Finset (L ⊕ Fin w) := fun v => univ.filter (fun a => P a v)
  have hallS : ∀ T : Finset S, T.card ≤ (T.biUnion rowsOf).card := by
    intro T
    rcases T.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
    · simp
    let U : Finset L := univ.filter (fun c => ∀ v ∈ T, (v : R) ∉ A c)
    have h1 : univ \ (U.image Sum.inl) ⊆ T.biUnion rowsOf := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      rcases a with c | i
      · have : c ∉ U := fun h => ha.2 (Finset.mem_image.mpr ⟨c, h, rfl⟩)
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at this
        obtain ⟨v, hv, hvc⟩ := this
        exact Finset.mem_biUnion.mpr ⟨v, hv, by simpa [rowsOf, P] using hvc⟩
      · exact Finset.mem_biUnion.mpr ⟨v₀, hv₀, by simp [rowsOf, P]⟩
    refine le_trans ?_ (Finset.card_le_card h1)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hrows,
      Finset.card_image_of_injective _ Sum.inl_injective]
    have hTS : T.card ≤ n - k + 1 - jPar k r := by
      rw [← hS2, ← Fintype.card_coe S]; exact Finset.card_le_univ _
    by_cases hU : U.card < jPar k r
    · omega
    · have hUn : U.Nonempty := by
        rw [← Finset.card_pos]
        have : 1 ≤ jPar k r := by
          by_contra h
          have := (jPar_le (k := k) (m := 0) hr).mp (by omega); omega
        omega
      have h2 := hl U hUn (not_lt.mp hU)
      have h3 : Disjoint (nbhd A U) (T.map (Function.Embedding.subtype _)) := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨c, hc, hvc⟩ := (mem_nbhd A).mp hv
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv'
        simp only [U, Finset.mem_filter] at hc
        exact hc.2 u hu hvc
      have h5 := Finset.card_le_univ (nbhd A U ∪ T.map (Function.Embedding.subtype _))
      rw [Finset.card_union_of_disjoint h3, Finset.card_map, hn] at h5
      omega
  obtain ⟨φ, hφ, hφP⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective rowsOf).mp hallS
  let g : Fin (Fintype.card S) ≃ S := (Fintype.equivFin _).symm
  have hne := hdet _ (φ ∘ g) (fun i => (g i : R)) (hφ.comp g.injective)
    (Subtype.val_injective.comp g.injective) (fun i => by
      have := hφP (g i); simpa [rowsOf] using this)
  have h1 := Matrix.eq_zero_of_mulVec_eq_zero hne (v := fun i => c (g i)) (by
    funext a
    have h2 := mem_kernelCode.mp hc (φ (g a))
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by
      have : c v = 0 := by by_contra h; exact hv (hS1 ((mem_supp c v).mpr h))
      rw [this, mul_zero]), ← Finset.sum_coe_sort S] at h2
    rw [← Equiv.sum_comp g] at h2
    exact h2)
  apply h0
  funext v
  by_contra hv
  have hvS := hS1 ((mem_supp c v).mpr hv)
  have := congrFun h1 (g.symm ⟨v, hvS⟩)
  exact hv (by simpa using this)

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
