import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Converse

/-! The two distance bounds `D` and `d_TBF`, and the MDS regime `2 ≤ k ≤ r`. -/

open Finset Module Polynomial

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

/-- The Tamo–Barg–Frolov bound `n - k - ⌈(t(k-1)+1)/(t(r-1)+1)⌉ + 2`, as an integer. -/
def boundTBF (n k r t : ℕ) : ℤ :=
  (n : ℤ) - k - ((t * (k - 1) + 1) ⌈/⌉ (t * (r - 1) + 1) : ℕ) + 2

theorem one_le_jPar {k r : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) : 1 ≤ jPar k r := by
  by_contra h
  have := (jPar_le (k := k) (m := 0) hr).mp (by omega); omega

theorem tbf_le {k r t m : ℕ} : (t * (k - 1) + 1) ⌈/⌉ (t * (r - 1) + 1) ≤ m ↔
    t * (k - 1) + 1 ≤ (t * (r - 1) + 1) * m := ceilDiv_le_iff_le_mul (by omega)

theorem tbf_le_jPar {k r : ℕ} (t : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    (t * (k - 1) + 1) ⌈/⌉ (t * (r - 1) + 1) ≤ jPar k r := by
  rw [tbf_le]
  have h1 := Nat.mul_le_mul_left t ((jPar_le (k := k) hr).mp le_rfl)
  have h2 := one_le_jPar hr hk
  rw [Nat.add_mul, one_mul, mul_assoc]; omega

/-- `D ≤ d_TBF`. -/
theorem boundD_le_TBF (n : ℕ) {k r : ℕ} (t : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    boundD n k r ≤ boundTBF n k r t := by
  have := tbf_le_jPar t hr hk
  unfold boundD boundTBF; omega

/-- `D = d_TBF` exactly when `t(k-1)+1 > (j-1)(t(r-1)+1)`. -/
theorem boundD_eq_TBF_iff (n : ℕ) {k r : ℕ} (t : ℕ) (hr : 2 ≤ r) (hk : 2 ≤ k) :
    boundD n k r = boundTBF n k r t ↔
      (jPar k r - 1) * (t * (r - 1) + 1) < t * (k - 1) + 1 := by
  have h1 := tbf_le_jPar t hr hk
  have h2 := one_le_jPar hr hk
  have h3 := tbf_le (k := k) (r := r) (t := t) (m := jPar k r - 1)
  rw [mul_comm (jPar k r - 1)]
  unfold boundD boundTBF
  constructor
  · intro h
    by_contra h4
    have := h3.mpr (not_lt.mp h4); omega
  · intro h
    have : ¬ (t * (k - 1) + 1) ⌈/⌉ (t * (r - 1) + 1) ≤ jPar k r - 1 := fun h4 =>
      absurd (h3.mp h4) (not_le.mpr h)
    omega

/-- Every element of `distSet` is at most `D`. -/
theorem distSet_le {n k r t d : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hd : d ∈ distSet n k r t) : d + k + jPar k r ≤ n + 2 := by
  obtain ⟨F, _, _, C, h1, h2, rfl⟩ := hd
  simpa using converse hr (h2.twoChecks ht) h1 hk

/-- Attaining `D` determines `d_max`. -/
theorem dMax_eq {n k r t d : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t) (hk : 2 ≤ k)
    (hd : d ∈ distSet n k r t) (he : d + k + jPar k r = n + 2) :
    IsGreatest (distSet n k r t) (dMax n k r t) ∧ (dMax n k r t : ℤ) = boundD n k r := by
  have h : IsGreatest (distSet n k r t) d := ⟨hd, fun d' hd' => by
    have := distSet_le hr ht hk hd'; omega⟩
  have h2 : dMax n k r t = d := h.csSup_eq
  rw [h2]
  refine ⟨h, ?_⟩
  unfold boundD; omega

/-! ### MDS codes -/

/-- Disjoint blocks of size `k` inside a finite set. -/
theorem exists_blocks {α : Type*} (S : Finset α) (t k : ℕ) (h : t * k ≤ S.card) :
    ∃ R : Fin t → Finset α, (∀ s, R s ⊆ S ∧ (R s).card = k) ∧
      ∀ s s', s ≠ s' → Disjoint (R s) (R s') := by
  have hc : Fintype.card (Fin t × Fin k) ≤ Fintype.card S := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun s => univ.image (fun i => (e (s, i) : α)), fun s => ⟨?_, ?_⟩, fun s s' hs => ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (e (s, i)).2
  · rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      simpa using e.injective (Subtype.ext hij)
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
    have := e.injective (Subtype.ext hj)
    exact hs (by simpa using (congrArg Prod.fst this).symm)

/-- Reed–Solomon code: evaluations of polynomials of degree less than `k`. -/
noncomputable def rsCode {F ι : Type*} [Field F] (k : ℕ) (x : ι → F) : Submodule F (ι → F) :=
  (degreeLT F k).map (LinearMap.pi fun i => (Polynomial.aeval (x i)).toLinearMap)

theorem mem_rsCode {F ι : Type*} [Field F] {k : ℕ} {x : ι → F} {c : ι → F} :
    c ∈ rsCode k x ↔ ∃ p : F[X], p.degree < k ∧ ∀ i, c i = p.eval (x i) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, mem_degreeLT.mp hp, fun i => by simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨p, mem_degreeLT.mpr hp, ?_⟩
    funext i; simp [h i, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- A polynomial of degree below `k` with `k` zeros among distinct points vanishes. -/
theorem poly_zero {F ι : Type*} [Field F] {k : ℕ} {x : ι → F} (hx : Function.Injective x)
    {p : F[X]} (hp : p.degree < k) {U : Finset ι} (hU : k ≤ U.card)
    (hz : ∀ i ∈ U, p.eval (x i) = 0) : p = 0 := by
  refine Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (U.map ⟨x, hx⟩) ?_ ?_
  · rw [Finset.card_map]
    exact hp.trans_le (by exact_mod_cast hU)
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hy
    exact hz i hi

theorem rsCode_spec {F ι : Type*} [Field F] [Fintype ι] {k t : ℕ} (hk : 0 < k) {x : ι → F}
    (hx : Function.Injective x) (hn : t * k + 1 ≤ Fintype.card ι) (hkn : k ≤ Fintype.card ι) :
    finrank F (rsCode k x) = k ∧ HasAvailability (rsCode k x) k t ∧
      minDist (rsCode k x) = Fintype.card ι - k + 1 := by
  have h1 : finrank F (rsCode k x) = k := by
    have h2 : finrank F (degreeLT F k) = k := by
      rw [(degreeLTEquiv F k).finrank_eq, Module.finrank_pi, Fintype.card_fin]
    have hinj : Function.Injective (((LinearMap.pi fun i => (Polynomial.aeval (R := F) (x i)).toLinearMap) :
        F[X] →ₗ[F] (ι → F)).domRestrict (degreeLT F k)) := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨p, hp⟩ h
      refine Subtype.ext (poly_zero hx (mem_degreeLT.mp hp) (U := univ) (by simpa using hkn) ?_)
      intro i _
      have := congrFun h i
      simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    rw [rsCode, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, h2]
  refine ⟨h1, ?_, le_antisymm ?_ (le_minDist (by omega) ?_)⟩
  · intro i
    obtain ⟨R, hR, hd⟩ := exists_blocks (univ.erase i) t k (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega)
    refine ⟨R, fun s => ⟨(hR s).2.le, recoverable_of_determined
      (fun h => Finset.notMem_erase i _ ((hR s).1 h)) fun c hc hz => ?_⟩, hd⟩
    obtain ⟨p, hp, hpc⟩ := mem_rsCode.mp hc
    rw [hpc i, poly_zero hx hp (hR s).2.ge fun j hj => by rw [← hpc j]; exact hz j hj]
    simp
  · obtain ⟨c, hc, h0, hw⟩ := exists_low_weight (rsCode k x) univ (fun _ _ => Finset.subset_univ _)
      (by omega)
    have := minDist_le hc h0
    rw [Finset.card_univ] at hw; omega
  · intro c hc h0
    obtain ⟨p, hp, hpc⟩ := mem_rsCode.mp hc
    by_contra hlt
    have h3 := Finset.card_sdiff_of_subset (Finset.subset_univ (supp c))
    rw [Finset.card_univ] at h3
    have := poly_zero hx hp (U := univ \ supp c) (by omega) fun i hi => by
      rw [← hpc i]; simpa using hi
    exact h0 (funext fun i => by rw [hpc i, this]; simp)

/-- Proposition 2: for `2 ≤ k ≤ r`, `t ≥ 1` and `n ≥ tk + 1`,
`d_max(n,k,r,t) = n - k + 1 = D = d_TBF`. -/
theorem mds_regime {n k r t : ℕ} (hr : 2 ≤ r) (hk : 2 ≤ k) (hkr : k ≤ r) (ht : 1 ≤ t)
    (hn : t * k + 1 ≤ n) :
    IsGreatest (distSet n k r t) (dMax n k r t) ∧ dMax n k r t = n - k + 1 ∧
      (dMax n k r t : ℤ) = boundD n k r ∧ boundD n k r = boundTBF n k r t := by
  have hkn : k ≤ n := by nlinarith
  have hj : jPar k r = 1 := le_antisymm ((jPar_le hr).mpr (by omega)) (one_le_jPar hr hk)
  obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes n
  have := Fact.mk hp
  have hx : Function.Injective (fun i : Fin n => ((i : ℕ) : ZMod p)) := by
    intro i j hij
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hij
    rw [Nat.mod_eq_of_lt (i.2.trans_le hpn), Nat.mod_eq_of_lt (j.2.trans_le hpn)] at this
    exact Fin.ext this
  obtain ⟨h1, h2, h3⟩ := rsCode_spec (t := t) (by omega : 0 < k) hx (by simpa using hn) (by simpa using hkn)
  have hg : IsGreatest (distSet n k r t) (n - k + 1) := by
    refine ⟨⟨ZMod p, inferInstance, inferInstance, _, h1, fun i => ?_, by simpa using h3⟩, ?_⟩
    · obtain ⟨R, hR, hd⟩ := h2 i
      exact ⟨R, fun s => ⟨(hR s).1.trans hkr, (hR s).2⟩, hd⟩
    · rintro d ⟨F, _, _, C, g1, -, rfl⟩
      obtain ⟨c, hc, h0, hw⟩ := exists_low_weight C univ (fun _ _ => Finset.subset_univ _)
        (by omega)
      have := minDist_le hc h0
      rw [Finset.card_univ, Fintype.card_fin] at hw; omega
  have he : dMax n k r t = n - k + 1 := hg.csSup_eq
  refine ⟨he ▸ hg, he, ?_, ?_⟩
  · rw [he]; unfold boundD; omega
  · rw [boundD_eq_TBF_iff n t hr hk, hj]; simp

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
