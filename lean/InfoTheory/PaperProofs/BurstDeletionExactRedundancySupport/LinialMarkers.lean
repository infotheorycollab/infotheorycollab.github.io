import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.Defs

/-!
# Linial Polynomial Color Reduction and Local Markers

Formalizes:
- Lemma 4 (`lem:linial`): `linial_color_reduction` (proper coloring with `≤ P^2` colors,
  computable solely from a vertex's binary label and the set of its neighbors' binary labels).
- Lemma 5 (`lem:markers`): `marker_spacing`, `marker_deletion_invariance_left`,
  `marker_deletion_invariance_right`, `marker_coverage`, and `marker_mismatch_proximity`.
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

open scoped BigOperators Classical

section PrimeHelper

/-- Deterministic prime in `[k, 2k]` for any `k ≥ 2`, via Bertrand's postulate. -/
lemma exists_prime_in_interval {k : ℕ} (hk : 2 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ k ≤ p ∧ p ≤ 2 * k := by
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k - 1) (by omega)
  exact ⟨p, hp, by omega, by omega⟩

noncomputable def primeInInterval (k : ℕ) (hk : 2 ≤ k) : ℕ :=
  Nat.find (exists_prime_in_interval hk)

lemma primeInInterval_spec {k : ℕ} (hk : 2 ≤ k) :
    (primeInInterval k hk).Prime ∧ k ≤ primeInInterval k hk ∧ primeInInterval k hk ≤ 2 * k :=
  Nat.find_spec (exists_prime_in_interval hk)

end PrimeHelper

section Lemma4

/-- Evaluate a binary label `ℓ : Fin m0 → Bool` as a polynomial over `ZMod P` at `t`. -/
def evalBinaryPoly (P : ℕ) {m0 : ℕ} (ℓ : Fin m0 → Bool) (t : ZMod P) : ZMod P :=
  ∑ i : Fin m0, (if ℓ i then (1 : ZMod P) else 0) * t ^ i.val

/-- Convert a binary label `ℓ : Fin m0 → Bool` into a `Polynomial (ZMod P)`. -/
noncomputable def binaryPoly (P : ℕ) {m0 : ℕ} (ℓ : Fin m0 → Bool) : Polynomial (ZMod P) :=
  ∑ i : Fin m0, Polynomial.monomial i.val (if ℓ i then (1 : ZMod P) else 0)

lemma eval_binaryPoly (P : ℕ) {m0 : ℕ} (ℓ : Fin m0 → Bool) (t : ZMod P) :
    (binaryPoly P ℓ).eval t = evalBinaryPoly P ℓ t := by
  unfold binaryPoly evalBinaryPoly
  change (Polynomial.evalRingHom t) (∑ i : Fin m0, Polynomial.monomial i.val (if ℓ i then (1 : ZMod P) else 0)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Polynomial.eval_monomial

lemma coeff_binaryPoly (P : ℕ) {m0 : ℕ} (ℓ : Fin m0 → Bool) (k : ℕ) :
    (binaryPoly P ℓ).coeff k = if h : k < m0 then (if ℓ ⟨k, h⟩ then 1 else 0) else 0 := by
  unfold binaryPoly
  change (Polynomial.lcoeff (ZMod P) k) (∑ i : Fin m0, Polynomial.monomial i.val (if ℓ i then (1 : ZMod P) else 0)) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply]
  by_cases h : k < m0
  · rw [dif_pos h, Finset.sum_eq_single ⟨k, h⟩]
    · rw [Polynomial.coeff_monomial_same]
    · intro i _ hne
      rw [Polynomial.coeff_monomial_of_ne]
      intro heq; exact hne (Fin.ext heq.symm)
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [dif_neg h, Finset.sum_eq_zero]
    intro i _
    rw [Polynomial.coeff_monomial_of_ne]
    omega

lemma natDegree_binaryPoly_le (P : ℕ) {m0 : ℕ} (ℓ : Fin m0 → Bool) :
    (binaryPoly P ℓ).natDegree ≤ m0 - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_binaryPoly, dif_neg (by omega)]

/-- Number of points `t : Fin P` where two distinct binary polynomials agree is `≤ m0 - 1`. -/
lemma card_evalBinaryPoly_eq_le {P m0 : ℕ} (hP : P.Prime)
    {ℓ1 ℓ2 : Fin m0 → Bool} (hne : ℓ1 ≠ ℓ2) :
    (Finset.univ.filter (fun t : Fin P =>
      evalBinaryPoly P ℓ1 (t.val : ZMod P) = evalBinaryPoly P ℓ2 (t.val : ZMod P))).card ≤
      m0 - 1 := by
  haveI : Fact P.Prime := ⟨hP⟩
  let diff : Polynomial (ZMod P) := binaryPoly P ℓ1 - binaryPoly P ℓ2
  have hdiff_ne : diff ≠ 0 := by
    have hex : ∃ i : Fin m0, ℓ1 i ≠ ℓ2 i := by
      by_contra h; push_neg at h; exact hne (funext h)
    rcases hex with ⟨i, hi⟩
    intro h0
    have hc := congr_arg (fun p : Polynomial (ZMod P) => p.coeff i.val) h0
    simp only [diff, Polynomial.coeff_sub, Polynomial.coeff_zero, coeff_binaryPoly, i.isLt,
      ↓reduceDIte] at hc
    cases h1 : ℓ1 i <;> cases h2 : ℓ2 i
    · exact hi (h1.trans h2.symm)
    · simp [h1, h2] at hc
    · simp [h1, h2] at hc
    · exact hi (h1.trans h2.symm)
  have hdeg : diff.natDegree ≤ m0 - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    exact max_le (natDegree_binaryPoly_le P ℓ1) (natDegree_binaryPoly_le P ℓ2)
  let S := Finset.univ.filter (fun t : Fin P =>
    evalBinaryPoly P ℓ1 (t.val : ZMod P) = evalBinaryPoly P ℓ2 (t.val : ZMod P))
  -- Map `S` injectively into `diff.roots.toFinset`
  have hmap : S.image (fun t : Fin P => (t.val : ZMod P)) ⊆ diff.roots.toFinset := by
    intro x hx
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨t, heq, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def]
    simp only [diff, Polynomial.eval_sub, eval_binaryPoly]
    exact sub_eq_zero.mpr heq
  have hinj : Function.Injective (fun t : Fin P => (t.val : ZMod P)) := by
    intro t1 t2 heq
    have hPpos : 0 < P := hP.pos
    have hval := congr_arg ZMod.val heq
    haveI : NeZero P := ⟨hPpos.ne'⟩
    rw [ZMod.val_natCast_of_lt t1.isLt, ZMod.val_natCast_of_lt t2.isLt] at hval
    exact Fin.ext hval
  calc S.card = (S.image (fun t : Fin P => (t.val : ZMod P))).card :=
        (Finset.card_image_of_injective S hinj).symm
    _ ≤ diff.roots.toFinset.card := Finset.card_le_card hmap
    _ ≤ diff.roots.card := Multiset.toFinset_card_le _
    _ ≤ diff.natDegree := Polynomial.card_roots' diff
    _ ≤ m0 - 1 := hdeg

/-- Local Linial color function: depends ONLY on `ℓ_v` and the finite set `N_labels` of
    neighbor labels (each distinct from `ℓ_v`, at most `D` of them). -/
noncomputable def linialColorFromLabels (P : ℕ) {m0 : ℕ}
    (ℓv : Fin m0 → Bool) (N_labels : Finset (Fin m0 → Bool)) : ℕ × ℕ :=
  let good : Finset (Fin P) := Finset.univ.filter (fun t : Fin P =>
    ∀ ℓu ∈ N_labels, evalBinaryPoly P ℓv (t.val : ZMod P) ≠ evalBinaryPoly P ℓu (t.val : ZMod P))
  if h : good.Nonempty then
    let tv := good.min' h
    (tv.val, (evalBinaryPoly P ℓv (tv.val : ZMod P)).val)
  else (0, 0)

/-- **Lemma 4 (Linial Polynomial Color Reduction).**
    If `P` is prime with `D * (m0 - 1) < P`, `N_labels` has card `≤ D`, and `ℓv ∉ N_labels`,
    then `linialColorFromLabels P ℓv N_labels` lies in `[0, P) × [0, P)` and differs from
    `linialColorFromLabels P ℓu N_labels_u` whenever `ℓu ∈ N_labels` and `ℓv ∈ N_labels_u`. -/
theorem linial_color_reduction {P D m0 : ℕ} (hP : P.Prime) (hbound : D * (m0 - 1) < P)
    {ℓv : Fin m0 → Bool} {Nv : Finset (Fin m0 → Bool)}
    (hcard_v : Nv.card ≤ D) (hnot_v : ℓv ∉ Nv) :
    let cv := linialColorFromLabels P ℓv Nv
    cv.1 < P ∧ cv.2 < P ∧
    (∀ ℓu ∈ Nv, ∀ Nu : Finset (Fin m0 → Bool),
      Nu.card ≤ D → ℓu ∉ Nu → ℓv ∈ Nu →
      cv ≠ linialColorFromLabels P ℓu Nu) := by
  haveI : NeZero P := ⟨hP.pos.ne'⟩
  have hgood_ne : ∀ (ℓ : Fin m0 → Bool) (N : Finset (Fin m0 → Bool)),
      N.card ≤ D → ℓ ∉ N →
      (Finset.univ.filter (fun t : Fin P =>
        ∀ ℓ' ∈ N, evalBinaryPoly P ℓ (t.val : ZMod P) ≠ evalBinaryPoly P ℓ' (t.val : ZMod P))).Nonempty := by
    intro ℓ N hcard hnot
    let bad : Finset (Fin P) := N.biUnion (fun ℓ' =>
      Finset.univ.filter (fun t : Fin P =>
        evalBinaryPoly P ℓ (t.val : ZMod P) = evalBinaryPoly P ℓ' (t.val : ZMod P)))
    have hbad_card : bad.card < P := by
      calc bad.card ≤ ∑ ℓ' ∈ N, (Finset.univ.filter (fun t : Fin P =>
            evalBinaryPoly P ℓ (t.val : ZMod P) = evalBinaryPoly P ℓ' (t.val : ZMod P))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ℓ' ∈ N, (m0 - 1) := by
            refine Finset.sum_le_sum fun ℓ' hℓ' => ?_
            exact card_evalBinaryPoly_eq_le hP (fun heq => hnot (heq ▸ hℓ'))
        _ = N.card * (m0 - 1) := by simp
        _ ≤ D * (m0 - 1) := Nat.mul_le_mul_right _ hcard
        _ < P := hbound
    have hlt_univ : bad.card < (Finset.univ : Finset (Fin P)).card := by
      simpa using hbad_card
    obtain ⟨t, _, ht_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro ℓ' hℓ' heq
    exact ht_not (Finset.mem_biUnion.mpr ⟨ℓ', hℓ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩)
  have hgv := hgood_ne ℓv Nv hcard_v hnot_v
  intro cv
  have hcv_def : cv = ((Finset.univ.filter (fun t : Fin P =>
      ∀ ℓu ∈ Nv, evalBinaryPoly P ℓv (t.val : ZMod P) ≠ evalBinaryPoly P ℓu (t.val : ZMod P))).min' hgv |>.val,
      (evalBinaryPoly P ℓv (((Finset.univ.filter (fun t : Fin P =>
      ∀ ℓu ∈ Nv, evalBinaryPoly P ℓv (t.val : ZMod P) ≠ evalBinaryPoly P ℓu (t.val : ZMod P))).min' hgv).val : ZMod P)).val) := by
    simp [cv, linialColorFromLabels, dif_pos hgv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcv_def]; exact (Finset.min' _ hgv).isLt
  · rw [hcv_def]; exact ZMod.val_lt _
  · intro ℓu hℓu Nu hcard_u hnot_u hℓv_in heq
    have hgu := hgood_ne ℓu Nu hcard_u hnot_u
    have hcu_def : linialColorFromLabels P ℓu Nu =
        ((Finset.univ.filter (fun t : Fin P =>
          ∀ ℓ' ∈ Nu, evalBinaryPoly P ℓu (t.val : ZMod P) ≠ evalBinaryPoly P ℓ' (t.val : ZMod P))).min' hgu |>.val,
         (evalBinaryPoly P ℓu (((Finset.univ.filter (fun t : Fin P =>
          ∀ ℓ' ∈ Nu, evalBinaryPoly P ℓu (t.val : ZMod P) ≠ evalBinaryPoly P ℓ' (t.val : ZMod P))).min' hgu).val : ZMod P)).val) := by
      simp [linialColorFromLabels, dif_pos hgu]
    rw [hcv_def, hcu_def] at heq
    have hfst := congr_arg Prod.fst heq
    have hsnd := congr_arg Prod.snd heq
    dsimp only at hfst hsnd
    have hspec := (Finset.mem_filter.mp (Finset.min'_mem _ hgv)).2 ℓu hℓu
    rw [hfst] at hspec hsnd
    exact hspec (ZMod.val_injective P hsnd)

end Lemma4

section Lemma5

/-- Bit-width `d = ⌈log₂ q⌉`. For `q ≥ 2`, `1 ≤ d` and `q ≤ 2^d`. -/
def bitWidth (q : ℕ) : ℕ := Nat.clog 2 q

lemma bitWidth_pos {q : ℕ} (hq : 2 ≤ q) : 1 ≤ bitWidth q := by
  unfold bitWidth
  by_contra h
  have h0 : Nat.clog 2 q = 0 := by omega
  have hle := Nat.le_pow_clog (by omega : 1 < 2) q
  rw [h0, pow_zero] at hle
  omega

/-- Prime `P` in `[4b(4b+1)d, 8b(4b+1)d]` for the marker graph. -/
noncomputable def markerPrime (q b : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) : ℕ :=
  primeInInterval (4 * b * (4 * b + 1) * bitWidth q) (by
    have hd := bitWidth_pos hq
    have : 20 ≤ 4 * b * (4 * b + 1) := by nlinarith
    nlinarith)

lemma markerPrime_spec {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) :
    let P := markerPrime q b hq hb
    P.Prime ∧
    4 * b * ((4 * b + 1) * bitWidth q - 1) < P ∧
    P ≤ 40 * b ^ 2 * bitWidth q := by
  have hd := bitWidth_pos hq
  have h20 : 20 ≤ 4 * b * (4 * b + 1) := by nlinarith
  have hk2 : 2 ≤ 4 * b * (4 * b + 1) * bitWidth q := by nlinarith
  have hsp := primeInInterval_spec (k := 4 * b * (4 * b + 1) * bitWidth q) hk2
  refine ⟨hsp.1, ?_, ?_⟩
  · have hpos : 1 ≤ (4 * b + 1) * bitWidth q := by nlinarith
    have hlt : (4 * b + 1) * bitWidth q - 1 < (4 * b + 1) * bitWidth q := by omega
    have h1 : 4 * b * ((4 * b + 1) * bitWidth q - 1) < 4 * b * ((4 * b + 1) * bitWidth q) :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have h2 : 4 * b * ((4 * b + 1) * bitWidth q) = 4 * b * (4 * b + 1) * bitWidth q := by ring
    dsimp only [markerPrime]
    omega
  · have : 2 * (4 * b * (4 * b + 1) * bitWidth q) ≤ 40 * b ^ 2 * bitWidth q := by nlinarith
    dsimp only [markerPrime]
    omega

/-- Coverage radius `H = 2b(P^2 - 1) < 3200 b^5 d^2`. -/
noncomputable def markerH (q b : ℕ) (hq : 2 ≤ q) (hb : 1 ≤ b) : ℕ :=
  2 * b * ((markerPrime q b hq hb) ^ 2 - 1)

lemma markerH_lt {q b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) :
    markerH q b hq hb < 3200 * b ^ 5 * (bitWidth q) ^ 2 := by
  have hP := markerPrime_spec hq hb
  have hP2 : (markerPrime q b hq hb) ^ 2 ≤ (40 * b ^ 2 * bitWidth q) ^ 2 :=
    Nat.pow_le_pow_left hP.2.2 2
  have hP_pos : 1 ≤ (markerPrime q b hq hb) ^ 2 := by
    have := hP.1.two_le; nlinarith
  have hlt1 : (markerPrime q b hq hb) ^ 2 - 1 < (40 * b ^ 2 * bitWidth q) ^ 2 := by omega
  unfold markerH
  calc 2 * b * ((markerPrime q b hq hb) ^ 2 - 1)
      < 2 * b * (40 * b ^ 2 * bitWidth q) ^ 2 := Nat.mul_lt_mul_of_pos_left hlt1 (by omega)
    _ = 3200 * b ^ 5 * (bitWidth q) ^ 2 := by ring

/-- Window of length `4b + 1` starting at `i` is active if `i + 4b + 1 ≤ n` and it has no
    period `a ∈ [1, 2b]`. -/
def isActiveStart {q n : ℕ} (b : ℕ) (x : Word q n) (i : ℕ) : Prop :=
  ∃ (_ : i + 4 * b + 1 ≤ n),
    ∀ (a : ℕ) (_ : 1 ≤ a) (_ : a ≤ 2 * b),
      ∃ (r : ℕ) (_ : i ≤ r) (_ : r + a ≤ i + 4 * b), x ⟨r, by omega⟩ ≠ x ⟨r + a, by omega⟩

/-- Binary label of length `(4b + 1) * d` for the window starting at `i` in `x`. -/
def windowLabel {q n : ℕ} (b : ℕ) (x : Word q n) (i : ℕ) :
    Fin ((4 * b + 1) * bitWidth q) → Bool :=
  fun idx =>
    let d := bitWidth q
    let off := idx.val / d
    let bit := idx.val % d
    if h : i + off < n then Nat.testBit (x ⟨i + off, h⟩).val bit else false

/-- Two active starts at distance `≤ 2b` have distinct binary window labels. -/
lemma windowLabel_ne_of_active_close {q n b : ℕ} (hq : 2 ≤ q) (x : Word q n)
    {i j : ℕ} (hi : isActiveStart b x i) (hj : isActiveStart b x j)
    (hne : i ≠ j) (hclose : Int.natAbs ((i : ℤ) - j) ≤ 2 * b) :
    windowLabel b x i ≠ windowLabel b x j := by
  -- WLOG `i < j`
  suffices hWLOG : ∀ {i1 j1 : ℕ}, isActiveStart b x i1 → isActiveStart b x j1 →
      i1 < j1 → j1 - i1 ≤ 2 * b → windowLabel b x i1 ≠ windowLabel b x j1 by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hWLOG hi hj hlt (by omega)
    · exact (hWLOG hj hi hgt (by omega)).symm
  intro i1 j1 hi1 hj1 hlt hle heq
  let a := j1 - i1
  have ha1 : 1 ≤ a := by omega
  have ha2 : a ≤ 2 * b := by omega
  have hi1_le : i1 + 4 * b + 1 ≤ n := hi1.1
  have hj1_le : j1 + 4 * b + 1 ≤ n := hj1.1
  rcases hi1.2 a ha1 ha2 with ⟨r, hr1, hr2, hne_x⟩
  -- Compare `x ⟨r, _⟩` and `x ⟨r + a, _⟩` via `windowLabel` at `off = r - i1 < 4b + 1`!
  let off := r - i1
  have hoff : off < 4 * b + 1 := by omega
  have hd : 1 ≤ bitWidth q := bitWidth_pos hq
  apply hne_x
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro bit
  by_cases hbit : bit < bitWidth q
  · let idx : Fin ((4 * b + 1) * bitWidth q) := ⟨off * bitWidth q + bit, by nlinarith⟩
    have hval := congr_fun heq idx
    have hdiv : (off * bitWidth q + bit) / bitWidth q = off := by
      rw [mul_comm off (bitWidth q), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hbit, Nat.add_zero]
    have hmod : (off * bitWidth q + bit) % bitWidth q = bit := by
      rw [mul_comm off (bitWidth q), Nat.mul_add_mod, Nat.mod_eq_of_lt hbit]
    simp only [windowLabel, idx, hdiv, hmod, show i1 + off < n by omega,
      show j1 + off < n by omega, ↓reduceDIte] at hval
    have h1 : (⟨i1 + off, by omega⟩ : Fin n) = ⟨r, by omega⟩ := by ext; dsimp [off]; omega
    have h2 : (⟨j1 + off, by omega⟩ : Fin n) = ⟨r + a, by omega⟩ := by ext; dsimp [off, a]; omega
    rw [h1, h2] at hval
    exact hval
  · have hlt1 : (x ⟨r, by omega⟩).val < 2 ^ bit := by
      calc (x ⟨r, by omega⟩).val < q := (x _).isLt
        _ ≤ 2 ^ bitWidth q := Nat.le_pow_clog (by omega) q
        _ ≤ 2 ^ bit := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt2 : (x ⟨r + a, by omega⟩).val < 2 ^ bit := by
      calc (x ⟨r + a, by omega⟩).val < q := (x _).isLt
        _ ≤ 2 ^ bitWidth q := Nat.le_pow_clog (by omega) q
        _ ≤ 2 ^ bit := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

/-- Active neighbors of `i` in `G(x)`: active starts `j ≠ i` with `|i - j| ≤ 2b`. -/
noncomputable def activeNeighbors {q n : ℕ} (b : ℕ) (x : Word q n) (i : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun j => isActiveStart b x j ∧ j ≠ i ∧ Int.natAbs ((i : ℤ) - j) ≤ 2 * b)

lemma card_activeNeighbors_le {q n : ℕ} (b : ℕ) (x : Word q n) (i : ℕ) :
    (activeNeighbors b x i).card ≤ 4 * b := by
  let S : Finset ℕ := (Finset.Icc (i - 2 * b) (i + 2 * b)).erase i
  have hsub : activeNeighbors b x i ⊆ S := by
    intro j hj
    simp only [activeNeighbors, Finset.mem_filter, Finset.mem_range] at hj
    simp only [S, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨hj.2.2.1, by omega, by omega⟩
  have hS_card : S.card ≤ 4 * b := by
    have hi_mem : i ∈ Finset.Icc (i - 2 * b) (i + 2 * b) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.card_erase_of_mem hi_mem, Nat.card_Icc]
    omega
  exact le_trans (Finset.card_le_card hsub) hS_card

/-- Linial color of an active start `i` in `G(x)`, encoded as an integer in `[0, P^2)`. -/
noncomputable def markerColor {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) (i : ℕ) : ℕ :=
  let P := markerPrime q b hq hb
  let c := linialColorFromLabels P (windowLabel b x i)
    ((activeNeighbors b x i).image (windowLabel b x))
  c.1 * P + c.2

lemma markerColor_lt {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n)
    {i : ℕ} (hi : isActiveStart b x i) :
    markerColor hq hb x i < (markerPrime q b hq hb) ^ 2 := by
  let P := markerPrime q b hq hb
  have hP := markerPrime_spec hq hb
  have hcard : ((activeNeighbors b x i).image (windowLabel b x)).card ≤ 4 * b :=
    le_trans Finset.card_image_le (card_activeNeighbors_le b x i)
  have hnot : windowLabel b x i ∉ (activeNeighbors b x i).image (windowLabel b x) := by
    simp only [Finset.mem_image, activeNeighbors, Finset.mem_filter, Finset.mem_range]
    rintro ⟨j, ⟨_, hj_act, hji, hclose⟩, heq⟩
    exact windowLabel_ne_of_active_close hq x hj_act hi hji (by omega) heq
  have hlin := linial_color_reduction hP.1 hP.2.1 hcard hnot
  dsimp only [markerColor]
  have h1 : (linialColorFromLabels P (windowLabel b x i)
      ((activeNeighbors b x i).image (windowLabel b x))).1 < P := hlin.1
  have h2 : (linialColorFromLabels P (windowLabel b x i)
      ((activeNeighbors b x i).image (windowLabel b x))).2 < P := hlin.2.1
  nlinarith

lemma markerColor_ne_of_adj {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n)
    {i j : ℕ} (hi : isActiveStart b x i) (hj : isActiveStart b x j)
    (hne : i ≠ j) (hclose : Int.natAbs ((i : ℤ) - j) ≤ 2 * b) :
    markerColor hq hb x i ≠ markerColor hq hb x j := by
  let P := markerPrime q b hq hb
  have hP := markerPrime_spec hq hb
  have hcard_i : ((activeNeighbors b x i).image (windowLabel b x)).card ≤ 4 * b :=
    le_trans Finset.card_image_le (card_activeNeighbors_le b x i)
  have hcard_j : ((activeNeighbors b x j).image (windowLabel b x)).card ≤ 4 * b :=
    le_trans Finset.card_image_le (card_activeNeighbors_le b x j)
  have hnot_i : windowLabel b x i ∉ (activeNeighbors b x i).image (windowLabel b x) := by
    simp only [Finset.mem_image, activeNeighbors, Finset.mem_filter, Finset.mem_range]
    rintro ⟨k, ⟨_, hk_act, hki, hkc⟩, heq⟩
    exact windowLabel_ne_of_active_close hq x hk_act hi hki (by omega) heq
  have hnot_j : windowLabel b x j ∉ (activeNeighbors b x j).image (windowLabel b x) := by
    simp only [Finset.mem_image, activeNeighbors, Finset.mem_filter, Finset.mem_range]
    rintro ⟨k, ⟨_, hk_act, hkj, hkc⟩, heq⟩
    exact windowLabel_ne_of_active_close hq x hk_act hj hkj (by omega) heq
  have hj_in_i : windowLabel b x j ∈ (activeNeighbors b x i).image (windowLabel b x) := by
    refine Finset.mem_image.mpr ⟨j, ?_, rfl⟩
    simp only [activeNeighbors, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hj.1; omega, hj, hne.symm, hclose⟩
  have hi_in_j : windowLabel b x i ∈ (activeNeighbors b x j).image (windowLabel b x) := by
    refine Finset.mem_image.mpr ⟨i, ?_, rfl⟩
    simp only [activeNeighbors, Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hi.1; omega, hi, hne, by omega⟩
  have hlin_i := linial_color_reduction hP.1 hP.2.1 hcard_i hnot_i
  have hlin_j := linial_color_reduction hP.1 hP.2.1 hcard_j hnot_j
  have hpair_ne := hlin_i.2.2 (windowLabel b x j) hj_in_i
    ((activeNeighbors b x j).image (windowLabel b x)) hcard_j hnot_j hi_in_j
  intro heq
  apply hpair_ne
  dsimp only [markerColor] at heq
  have h1a := hlin_i.1; have h2a := hlin_i.2.1
  have h1b := hlin_j.1; have h2b := hlin_j.2.1
  ext
  · by_contra hne1
    rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
  · have hfst : (linialColorFromLabels P (windowLabel b x i)
        ((activeNeighbors b x i).image (windowLabel b x))).1 =
      (linialColorFromLabels P (windowLabel b x j)
        ((activeNeighbors b x j).image (windowLabel b x))).1 := by
      by_contra hne1
      rcases lt_or_gt_of_ne hne1 with hlt | hgt <;> nlinarith
    rw [hfst] at heq
    exact Nat.add_left_cancel heq

/-- The marker set `M(x) ⊆ [0, n)`: active starts whose Linial color is strictly smaller
    than every active neighbor's color. -/
noncomputable def markerSet {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n) : Finset ℕ :=
  (Finset.range n).filter (fun i =>
    isActiveStart b x i ∧
    ∀ j ∈ activeNeighbors b x i, markerColor hq hb x i < markerColor hq hb x j)

/-- **Lemma 5(1) (Spacing):** Distinct elements of `M(x)` are at distance at least `2b + 1`. -/
theorem marker_spacing {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n)
    {i j : ℕ} (hi : i ∈ markerSet hq hb x) (hj : j ∈ markerSet hq hb x) (hne : i ≠ j) :
    2 * b + 1 ≤ Int.natAbs ((i : ℤ) - j) := by
  by_contra hlt
  push_neg at hlt
  have hi_s := (Finset.mem_filter.mp hi).2
  have hj_s := (Finset.mem_filter.mp hj).2
  have hj_nb : j ∈ activeNeighbors b x i := by
    simp only [activeNeighbors, Finset.mem_filter, Finset.mem_range]
    exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hj).1), hj_s.1, hne.symm, by omega⟩
  have hi_nb : i ∈ activeNeighbors b x j := by
    simp only [activeNeighbors, Finset.mem_filter, Finset.mem_range]
    exact ⟨(Finset.mem_range.mp (Finset.mem_filter.mp hi).1), hi_s.1, hne, by omega⟩
  have h1 := hi_s.2 j hj_nb
  have h2 := hj_s.2 i hi_nb
  omega

/-- **Lemma 5(2) (Locality — left of deletion):**
    If `y = burstDelete s x p hp` (`1 ≤ s ≤ b`), then for all `i + 8b < p`,
    `i ∈ M(x) ↔ i ∈ M(y)`. -/
theorem marker_deletion_invariance_left {q n b s : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hs1 : 1 ≤ s) (hsb : s ≤ b) (x : Word q n) (p : ℕ) (hp : p + s ≤ n)
    {i : ℕ} (hi : i + 8 * b < p) :
    i ∈ markerSet hq hb x ↔ i ∈ markerSet hq hb (burstDelete s x p hp) := by
  let y := burstDelete s x p hp
  have hxy : ∀ (r : ℕ) (_ : r < p), y ⟨r, by omega⟩ = x ⟨r, by omega⟩ := by
    intro r hr; simp [y, burstDelete, hr]
  have hact_eq : ∀ k, k + 4 * b < p → (isActiveStart b x k ↔ isActiveStart b y k) := by
    intro k hk
    unfold isActiveStart
    constructor
    · rintro ⟨_, hper⟩
      refine ⟨by omega, fun a ha1 ha2 => ?_⟩
      rcases hper a ha1 ha2 with ⟨r, hr1, hr2, hne⟩
      refine ⟨r, hr1, hr2, ?_⟩
      rw [hxy r (by omega), hxy (r + a) (by omega)]
      exact hne
    · rintro ⟨_, hper⟩
      refine ⟨by omega, fun a ha1 ha2 => ?_⟩
      rcases hper a ha1 ha2 with ⟨r, hr1, hr2, hne⟩
      refine ⟨r, hr1, hr2, ?_⟩
      rw [hxy r (by omega), hxy (r + a) (by omega)] at hne
      exact hne
  have hlbl_eq : ∀ k, k + 4 * b < p → windowLabel b x k = windowLabel b y k := by
    intro k hk
    funext idx
    have hoff : idx.val / bitWidth q < 4 * b + 1 := by
      have hd := bitWidth_pos hq
      exact Nat.div_lt_of_lt_mul (by linarith [idx.isLt])
    simp only [windowLabel, show k + idx.val / bitWidth q < n by omega,
      show k + idx.val / bitWidth q < n - s by omega, ↓reduceDIte]
    rw [hxy (k + idx.val / bitWidth q) (by omega)]
  have hnb_eq : ∀ k, k + 6 * b < p → activeNeighbors b x k = activeNeighbors b y k := by
    intro k hk
    ext j
    simp only [activeNeighbors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hact, hne, hcl⟩
      have hj : j + 4 * b < p := by omega
      exact ⟨by omega, (hact_eq j hj).mp hact, hne, hcl⟩
    · rintro ⟨_, hact, hne, hcl⟩
      have hj : j + 4 * b < p := by omega
      exact ⟨by omega, (hact_eq j hj).mpr hact, hne, hcl⟩
  have hcol_eq : ∀ k, k + 6 * b < p → markerColor hq hb x k = markerColor hq hb y k := by
    intro k hk
    unfold markerColor
    rw [hlbl_eq k (by omega), hnb_eq k hk]
    have himg : (activeNeighbors b y k).image (windowLabel b x) =
        (activeNeighbors b y k).image (windowLabel b y) := by
      refine Finset.image_congr fun j hj => ?_
      have hcl := (Finset.mem_filter.mp hj).2.2.2
      exact hlbl_eq j (by omega)
    rw [himg]
  simp only [markerSet, Finset.mem_filter, Finset.mem_range]
  have hi_lt_n : i < n := by omega
  have hi_lt_ns : i < n - s := by omega
  have hact_i := hact_eq i (by omega)
  have hnb_i := hnb_eq i (by omega)
  have hcol_i := hcol_eq i (by omega)
  constructor
  · rintro ⟨_, hact, hmin⟩
    refine ⟨hi_lt_ns, hact_i.mp hact, fun j hj => ?_⟩
    rw [← hnb_i] at hj
    have hcl := (Finset.mem_filter.mp hj).2.2.2
    rw [← hcol_i, ← hcol_eq j (by omega)]
    exact hmin j hj
  · rintro ⟨_, hact, hmin⟩
    refine ⟨hi_lt_n, hact_i.mpr hact, fun j hj => ?_⟩
    rw [hnb_i] at hj
    have hcl := (Finset.mem_filter.mp hj).2.2.2
    rw [hcol_i, hcol_eq j (by omega)]
    exact hmin j hj

/-- **Lemma 5(2) (Locality — right of deletion):**
    If `y = burstDelete s x p hp` (`1 ≤ s ≤ b`), then for all `i ≥ p + s + 8b`,
    `i ∈ M(x) ↔ i - s ∈ M(y)`. -/
theorem marker_deletion_invariance_right {q n b s : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    (hs1 : 1 ≤ s) (hsb : s ≤ b) (x : Word q n) (p : ℕ) (hp : p + s ≤ n)
    {i : ℕ} (hi : p + s + 8 * b ≤ i) :
    i ∈ markerSet hq hb x ↔ i - s ∈ markerSet hq hb (burstDelete s x p hp) := by
  let y := burstDelete s x p hp
  have hxy : ∀ (r : ℕ) (hr : r < n) (_ : p + s ≤ r), y ⟨r - s, by omega⟩ = x ⟨r, hr⟩ := by
    intro r hr hge
    simp only [y, burstDelete, show ¬ (r - s < p) by omega, ↓reduceDIte]
    congr 1; ext; dsimp; omega
  have hact_eq : ∀ k, p + s ≤ k → (isActiveStart b x k ↔ isActiveStart b y (k - s)) := by
    intro k hk
    unfold isActiveStart
    constructor
    · rintro ⟨hkn, hper⟩
      refine ⟨by omega, fun a ha1 ha2 => ?_⟩
      rcases hper a ha1 ha2 with ⟨r, hr1, hr2, hne⟩
      refine ⟨r - s, by omega, by omega, ?_⟩
      have h1 := hxy r (by omega) (by omega)
      have h2 := hxy (r + a) (by omega) (by omega)
      have hidx : (⟨r - s + a, by omega⟩ : Fin (n - s)) = ⟨r + a - s, by omega⟩ := by
        ext; dsimp; omega
      rw [h1, hidx, h2]; exact hne
    · rintro ⟨hkn, hper⟩
      refine ⟨by omega, fun a ha1 ha2 => ?_⟩
      rcases hper a ha1 ha2 with ⟨r, hr1, hr2, hne⟩
      refine ⟨r + s, by omega, by omega, ?_⟩
      have h1 := hxy (r + s) (by omega) (by omega)
      have h2 := hxy (r + s + a) (by omega) (by omega)
      have hidx1 : (⟨r + s - s, by omega⟩ : Fin (n - s)) = ⟨r, by omega⟩ := by ext; dsimp; omega
      have hidx2 : (⟨r + s + a - s, by omega⟩ : Fin (n - s)) = ⟨r + a, by omega⟩ := by
        ext; dsimp; omega
      rw [hidx1] at h1; rw [hidx2] at h2
      rw [← h1, ← h2]; exact hne
  have hlbl_eq : ∀ k, p + s ≤ k → windowLabel b x k = windowLabel b y (k - s) := by
    intro k hk
    funext idx
    simp only [windowLabel]
    let d := idx.val / bitWidth q
    by_cases hkn : k + d < n
    · have hkn' : k - s + d < n - s := by omega
      rw [dif_pos hkn, dif_pos hkn']
      have h1 := hxy (k + d) hkn (Nat.le_add_right_of_le hk)
      have hsub : k + d - s = k - s + d := Nat.sub_add_comm (by omega)
      have hidx : (⟨k + d - s, by rw [hsub]; exact hkn'⟩ : Fin (n - s)) =
          ⟨k - s + d, hkn'⟩ := by ext; dsimp; exact hsub
      rw [hidx] at h1
      rw [h1]
    · have hkn' : ¬ (k - s + d < n - s) := by omega
      rw [dif_neg hkn, dif_neg hkn']
  have hnb_eq : ∀ k, p + s + 2 * b ≤ k →
      activeNeighbors b y (k - s) = (activeNeighbors b x k).image (· - s) := by
    intro k hk
    ext j
    simp only [activeNeighbors, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hjn, hact, hne, hcl⟩
      have hj_ge : p ≤ j := by omega
      refine ⟨j + s, ⟨by omega, ?_, by omega, by omega⟩, by omega⟩
      have hiff := (hact_eq (j + s) (by omega)).mpr
      rw [Nat.add_sub_cancel] at hiff
      exact hiff hact
    · rintro ⟨j0, ⟨hj0n, hact, hne, hcl⟩, rfl⟩
      have hj0_ge : p + s ≤ j0 := by omega
      exact ⟨by omega, (hact_eq j0 hj0_ge).mp hact, by omega, by omega⟩
  have hcol_eq : ∀ k, p + s + 2 * b ≤ k → markerColor hq hb x k = markerColor hq hb y (k - s) := by
    intro k hk
    unfold markerColor
    rw [hlbl_eq k (by omega), hnb_eq k hk, Finset.image_image]
    have himg : (activeNeighbors b x k).image (windowLabel b x) =
        (activeNeighbors b x k).image (windowLabel b y ∘ (· - s)) := by
      refine Finset.image_congr fun j hj => ?_
      have hcl := (Finset.mem_filter.mp hj).2.2.2
      exact hlbl_eq j (by omega)
    rw [himg]
  simp only [markerSet, Finset.mem_filter, Finset.mem_range]
  have hact_i := hact_eq i (by omega)
  have hnb_i := hnb_eq i (by omega)
  have hcol_i := hcol_eq i (by omega)
  constructor
  · rintro ⟨hin, hact, hmin⟩
    refine ⟨by omega, hact_i.mp hact, fun j hj => ?_⟩
    rw [hnb_i, Finset.mem_image] at hj
    rcases hj with ⟨j0, hj0, rfl⟩
    have hcl := (Finset.mem_filter.mp hj0).2.2.2
    rw [← hcol_i, ← hcol_eq j0 (by omega)]
    exact hmin j0 hj0
  · rintro ⟨hin, hact, hmin⟩
    refine ⟨by omega, hact_i.mpr hact, fun j hj => ?_⟩
    have hcl := (Finset.mem_filter.mp hj).2.2.2
    have hj_in : j - s ∈ activeNeighbors b y (i - s) := by
      rw [hnb_i]; exact Finset.mem_image.mpr ⟨j, hj, rfl⟩
    rw [hcol_i, hcol_eq j (by omega)]
    exact hmin (j - s) hj_in

/-- **Lemma 5(3) (Coverage):** Every active start `i` of `x` lies within distance `H`
    of some mark `m ∈ M(x)`. -/
theorem marker_coverage {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (x : Word q n)
    {i : ℕ} (hi : isActiveStart b x i) :
    ∃ m ∈ markerSet hq hb x, Int.natAbs ((i : ℤ) - m) ≤ markerH q b hq hb := by
  -- Strong induction on `c = markerColor hq hb x i`, proving distance `≤ 2 * b * c`!
  suffices hstrong : ∀ c, ∀ i, isActiveStart b x i → markerColor hq hb x i = c →
      ∃ m ∈ markerSet hq hb x, Int.natAbs ((i : ℤ) - m) ≤ 2 * b * c by
    obtain ⟨m, hm, hdist⟩ := hstrong (markerColor hq hb x i) i hi rfl
    have hlt := markerColor_lt hq hb x hi
    refine ⟨m, hm, le_trans hdist ?_⟩
    unfold markerH
    exact Nat.mul_le_mul_left (2 * b) (by omega)
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro i hi hci
    by_cases hmin : ∀ j ∈ activeNeighbors b x i, markerColor hq hb x i < markerColor hq hb x j
    · refine ⟨i, ?_, by simp⟩
      simp only [markerSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨by have := hi.1; omega, hi, hmin⟩
    · push_neg at hmin
      rcases hmin with ⟨j, hj_nb, hle⟩
      have hj_f := (Finset.mem_filter.mp hj_nb).2
      have hne_col := markerColor_ne_of_adj hq hb x hi hj_f.1 hj_f.2.1.symm hj_f.2.2
      have hlt : markerColor hq hb x j < c := by omega
      obtain ⟨m, hm, hdist⟩ := ih (markerColor hq hb x j) hlt j hj_f.1 rfl
      refine ⟨m, hm, ?_⟩
      have htri : Int.natAbs ((i : ℤ) - m) ≤
          Int.natAbs ((i : ℤ) - j) + Int.natAbs ((j : ℤ) - m) := by omega
      have hstep : 2 * b + 2 * b * markerColor hq hb x j ≤ 2 * b * c := by
        have : markerColor hq hb x j + 1 ≤ c := by omega
        nlinarith
      omega

/-- **Lemma 5(4) (Mismatch Proximity):**
    If `M(x) = M(z)` and `x ≠ z` with first mismatch `ℓ` and last mismatch `u`,
    then each of `ℓ` and `u` lies within distance `H + 4b` of some element of `M(x) ∪ {0, n}`. -/
theorem marker_mismatch_proximity {q n b : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b)
    {x z : Word q n} (hM : markerSet hq hb x = markerSet hq hb z)
    {ℓ u : ℕ} (hℓ_lt : ℓ < n) (hu_lt : u < n)
    (hℓ_ne : x ⟨ℓ, hℓ_lt⟩ ≠ z ⟨ℓ, hℓ_lt⟩)
    (hℓ_first : ∀ r (hr : r < ℓ), x ⟨r, by omega⟩ = z ⟨r, by omega⟩)
    (hu_ne : x ⟨u, hu_lt⟩ ≠ z ⟨u, hu_lt⟩)
    (hu_last : ∀ r (hr : u < r) (hrn : r < n), x ⟨r, hrn⟩ = z ⟨r, hrn⟩) :
    (∃ m ∈ insert 0 (insert n (markerSet hq hb x)),
      Int.natAbs ((ℓ : ℤ) - m) ≤ markerH q b hq hb + 4 * b) ∧
    (∃ m ∈ insert 0 (insert n (markerSet hq hb x)),
      Int.natAbs ((u : ℤ) - m) ≤ markerH q b hq hb + 4 * b) := by
  constructor
  · -- First mismatch `ℓ`
    by_cases hℓ4 : ℓ < 4 * b
    · exact ⟨0, Finset.mem_insert_self _ _, by omega⟩
    · -- `ℓ - 4b` is active in either `x` or `z`!
      have hact : isActiveStart b x (ℓ - 4 * b) ∨ isActiveStart b z (ℓ - 4 * b) := by
        by_contra hboth
        push_neg at hboth
        rcases hboth with ⟨hax, haz⟩
        unfold isActiveStart at hax haz
        have hlen : ℓ - 4 * b + 4 * b + 1 ≤ n := by omega
        push_neg at hax haz
        rcases hax hlen with ⟨a, ha1, ha2, hper_x⟩
        rcases haz hlen with ⟨c, hc1, hc2, hper_z⟩
        have h1 : x ⟨ℓ - a, by omega⟩ = x ⟨ℓ, hℓ_lt⟩ := by
          have := hper_x (ℓ - a) (by omega) (by omega)
          have hidx : (⟨ℓ - a + a, by omega⟩ : Fin n) = ⟨ℓ, hℓ_lt⟩ := by ext; dsimp; omega
          rwa [hidx] at this
        have h2 : x ⟨ℓ - a, by omega⟩ = z ⟨ℓ - a, by omega⟩ := hℓ_first (ℓ - a) (by omega)
        have h3 : z ⟨ℓ - a - c, by omega⟩ = z ⟨ℓ - a, by omega⟩ := by
          have := hper_z (ℓ - a - c) (by omega) (by omega)
          have hidx : (⟨ℓ - a - c + c, by omega⟩ : Fin n) = ⟨ℓ - a, by omega⟩ := by
            ext; dsimp; omega
          rwa [hidx] at this
        have h4 : x ⟨ℓ - a - c, by omega⟩ = z ⟨ℓ - a - c, by omega⟩ :=
          hℓ_first (ℓ - a - c) (by omega)
        have h5 : x ⟨ℓ - a - c, by omega⟩ = x ⟨ℓ - c, by omega⟩ := by
          have := hper_x (ℓ - a - c) (by omega) (by omega)
          have hidx : (⟨ℓ - a - c + a, by omega⟩ : Fin n) = ⟨ℓ - c, by omega⟩ := by
            ext; dsimp; omega
          rwa [hidx] at this
        have h6 : x ⟨ℓ - c, by omega⟩ = z ⟨ℓ - c, by omega⟩ := hℓ_first (ℓ - c) (by omega)
        have h7 : z ⟨ℓ - c, by omega⟩ = z ⟨ℓ, hℓ_lt⟩ := by
          have := hper_z (ℓ - c) (by omega) (by omega)
          have hidx : (⟨ℓ - c + c, by omega⟩ : Fin n) = ⟨ℓ, hℓ_lt⟩ := by ext; dsimp; omega
          rwa [hidx] at this
        exact hℓ_ne (h1.symm.trans (h2.trans (h3.symm.trans (h4.symm.trans (h5.trans (h6.trans h7))))))
      rcases hact with hax | haz
      · obtain ⟨m, hm, hdist⟩ := marker_coverage hq hb x hax
        exact ⟨m, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), by omega⟩
      · obtain ⟨m, hm, hdist⟩ := marker_coverage hq hb z haz
        rw [← hM] at hm
        exact ⟨m, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), by omega⟩
  · -- Last mismatch `u`
    by_cases hu4 : n < u + 4 * b + 1
    · exact ⟨n, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), by omega⟩
    · have hact : isActiveStart b x u ∨ isActiveStart b z u := by
        by_contra hboth
        push_neg at hboth
        rcases hboth with ⟨hax, haz⟩
        unfold isActiveStart at hax haz
        have hlen : u + 4 * b + 1 ≤ n := by omega
        push_neg at hax haz
        rcases hax hlen with ⟨a, ha1, ha2, hper_x⟩
        rcases haz hlen with ⟨c, hc1, hc2, hper_z⟩
        have h1 : x ⟨u, hu_lt⟩ = x ⟨u + a, by omega⟩ := hper_x u le_rfl (by omega)
        have h2 : x ⟨u + a, by omega⟩ = z ⟨u + a, by omega⟩ := hu_last (u + a) (by omega) (by omega)
        have h3 : z ⟨u + a, by omega⟩ = z ⟨u + a + c, by omega⟩ := hper_z (u + a) (by omega) (by omega)
        have h4 : x ⟨u + a + c, by omega⟩ = z ⟨u + a + c, by omega⟩ :=
          hu_last (u + a + c) (by omega) (by omega)
        have h5 : x ⟨u + c, by omega⟩ = x ⟨u + a + c, by omega⟩ := by
          have := hper_x (u + c) (by omega) (by omega)
          have hidx : (⟨u + c + a, by omega⟩ : Fin n) = ⟨u + a + c, by omega⟩ := by
            ext; dsimp; omega
          rwa [hidx] at this
        have h6 : x ⟨u + c, by omega⟩ = z ⟨u + c, by omega⟩ := hu_last (u + c) (by omega) (by omega)
        have h7 : z ⟨u, hu_lt⟩ = z ⟨u + c, by omega⟩ := hper_z u le_rfl (by omega)
        exact hu_ne (h1.trans (h2.trans (h3.trans (h4.symm.trans (h5.symm.trans (h6.trans h7.symm))))))
      rcases hact with hax | haz
      · obtain ⟨m, hm, hdist⟩ := marker_coverage hq hb x hax
        exact ⟨m, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), by omega⟩
      · obtain ⟨m, hm, hdist⟩ := marker_coverage hq hb z haz
        rw [← hM] at hm
        exact ⟨m, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), by omega⟩

end Lemma5

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
