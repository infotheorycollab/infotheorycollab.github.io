import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Arith

/-!
# Local trace codes and the shortened-Plotkin factor

For a single block `ℤ/b` (`b` odd), a frequency `a`, and a subfield degree `h ∣ u = ord_{b̃}(2)`
(`q = 2^h`, `r = u/h`), the words
`wd μ (y) = ∑_{k<r} (μ ω_b^{a y})^{q^k}` (`μ ∈ 𝔽_{2^u}`) form an `𝔽_q`-linear minimal cyclic code with
frequencies in the `q`-orbit of `a`.  Shortening and Plotkin averaging produce a nonzero word of
relative weight at most the local shortened-Plotkin factor
`β = (1/b̃) min_{ℓ<r} ⌊(b̃-ℓ)(1-q^{-1})/(1-q^{-(r-ℓ)})⌋`.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical

attribute [local instance] charTwo_of_algebra

/-! ## Plotkin values and the local factor `β` -/

/-- `⌊(p-ℓ)(1-1/q)/(1-q^{-(r-ℓ)})⌋`. -/
def plotkinVal (p r q ℓ : ℕ) : ℕ :=
  ⌊((p - ℓ : ℕ) : ℝ) * (1 - 1 / (q : ℝ)) / (1 - 1 / (q : ℝ) ^ (r - ℓ))⌋₊

/-- `min_{0 ≤ ℓ ≤ r-1} plotkinVal`. -/
def minFloor (p r q : ℕ) : ℕ := sInf ((fun ℓ => plotkinVal p r q ℓ) '' Set.Iio r)

lemma minFloor_le {p r q ℓ : ℕ} (hℓ : ℓ < r) : minFloor p r q ≤ plotkinVal p r q ℓ :=
  Nat.sInf_le ⟨ℓ, hℓ, rfl⟩

lemma exists_minFloor {p r q : ℕ} (hr : 0 < r) :
    ∃ ℓ < r, plotkinVal p r q ℓ = minFloor p r q := by
  have hne : ((fun ℓ => plotkinVal p r q ℓ) '' Set.Iio r).Nonempty := ⟨_, 0, hr, rfl⟩
  obtain ⟨ℓ, hℓ, he⟩ := Nat.sInf_mem hne
  exact ⟨ℓ, hℓ, he⟩

/-- Local subfield degree `h_i(a_i) = gcd(g_i, ord_{b̃}(2))`. -/
def hLoc (b g : ℕ) (a : ZMod b) : ℕ := Nat.gcd g (ordTwo (tildeB b a))

/-- `r_i(a_i) = u_i / h_i`. -/
def rLoc (b g : ℕ) (a : ZMod b) : ℕ := ordTwo (tildeB b a) / hLoc b g a

/-- The local shortened-Plotkin factor `β_i(a_i)`. -/
def betaLoc (b g : ℕ) (a : ZMod b) : ℝ :=
  (minFloor (tildeB b a) (rLoc b g a) (2 ^ hLoc b g a) : ℝ) / tildeB b a

/-! ## Frobenius in characteristic two -/

section Frob

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

lemma frob_add (x y : F) (n : ℕ) : (x + y) ^ (2 ^ n) = x ^ (2 ^ n) + y ^ (2 ^ n) :=
  add_pow_char_pow x y 2 n

lemma frob_sub (x y : F) (n : ℕ) : (x - y) ^ (2 ^ n) = x ^ (2 ^ n) - y ^ (2 ^ n) :=
  sub_pow_char_pow x y n

lemma frob_sum {ι : Type*} (s : Finset ι) (f : ι → F) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ n) = ∑ i ∈ s, f i ^ (2 ^ n) := sum_pow_char_pow 2 n s f

lemma frob_iter {x : F} {h : ℕ} (hx : x ^ (2 ^ h) = x) (k : ℕ) : x ^ (2 ^ (h * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

lemma frob_of_dvd {x : F} {h G : ℕ} (hx : x ^ (2 ^ h) = x) (hd : h ∣ G) : x ^ (2 ^ G) = x := by
  obtain ⟨k, rfl⟩ := hd; exact frob_iter hx k

end Frob

/-! ## Subfield counting -/

section Count

variable (F : Type*) [Field F] [Fintype F]

/-- The fixed points of `x ↦ x^{2^d}`. -/
def fixF (d : ℕ) : Finset F := univ.filter fun x => x ^ (2 ^ d) = x

lemma card_fixF_le {d : ℕ} (hd : 1 ≤ d) : (fixF F d).card ≤ 2 ^ d := by
  set P : Polynomial F := Polynomial.X ^ (2 ^ d) - Polynomial.X with hP
  have hlt : (Polynomial.X : Polynomial F).natDegree < (Polynomial.X ^ (2 ^ d) : Polynomial F).natDegree := by
    rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
    exact Nat.one_lt_two_pow (by omega)
  have hdeg : P.natDegree = 2 ^ d := by
    rw [hP, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg; exact (pow_ne_zero d two_ne_zero) hdeg.symm
  have hsub : fixF F d ⊆ P.roots.toFinset := by
    intro x hx
    simp only [fixF, mem_filter, mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    simp [hP, hx]
  calc (fixF F d).card ≤ P.roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ = 2 ^ d := hdeg

lemma two_pow_sub_one_dvd {d M : ℕ} (hdM : d ∣ M) : 2 ^ d - 1 ∣ 2 ^ M - 1 := by
  obtain ⟨k, rfl⟩ := hdM
  rw [pow_mul]
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hm : 2 ^ d ≡ 1 [MOD 2 ^ d - 1] := Nat.modEq_sub h1
  have hk := hm.pow k
  rw [one_pow] at hk
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hk.symm

lemma card_fixF {M d : ℕ} (hcard : Fintype.card F = 2 ^ M) (hd : 1 ≤ d) (hdM : d ∣ M) :
    (fixF F d).card = 2 ^ d := by
  apply le_antisymm (card_fixF_le F hd)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 2 ^ M - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  set k := 2 ^ d - 1 with hk
  set n := 2 ^ M - 1 with hn
  have hkn : k ∣ n := two_pow_sub_one_dvd hdM
  have hkpos : 0 < k := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  set f : ℕ → F := fun i => ((g ^ ((n / k) * i) : Fˣ) : F) with hf
  have hlt : ∀ i ∈ range k, (n / k) * i < orderOf g := by
    intro i hi
    rw [mem_range] at hi
    rw [hord]
    calc n / k * i < n / k * k := by
          apply Nat.mul_lt_mul_of_pos_left hi
          have hnpos : 0 < n := by rw [← hord]; exact orderOf_pos g
          exact Nat.div_pos (Nat.le_of_dvd hnpos hkn) hkpos
      _ = n := Nat.div_mul_cancel hkn
  have hinj : Set.InjOn f (range k) := by
    intro i hi j hj hij
    have h1 : g ^ ((n / k) * i) = g ^ ((n / k) * j) := Units.ext hij
    have := pow_injOn_Iio_orderOf (x := g) (hlt i hi) (hlt j hj) h1
    have hdpos : 0 < n / k := by
      rcases Nat.eq_zero_or_pos (n / k) with h0 | h0
      · exfalso
        have := hlt 0 (by simp [hkpos])
        have hpos : 0 < orderOf g := orderOf_pos g
        have h2 := Nat.div_mul_cancel hkn
        rw [h0, zero_mul] at h2
        rw [hord] at hpos
        omega
      · exact h0
    exact Nat.eq_of_mul_eq_mul_left hdpos this
  have hmaps : ∀ i ∈ range k, f i ∈ fixF F d := by
    intro i _
    simp only [fixF, mem_filter, mem_univ, true_and, hf]
    have hgn : g ^ n = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
    have hpow : (g ^ ((n / k) * i)) ^ k = 1 := by
      rw [← pow_mul, show n / k * i * k = n * i by rw [mul_right_comm, Nat.div_mul_cancel hkn],
        pow_mul, hgn, one_pow]
    have h2d : 2 ^ d = k + 1 := by omega
    rw [h2d, pow_succ, ← Units.val_pow_eq_pow_val, hpow, Units.val_one, one_mul]
  have h0 : (0 : F) ∈ fixF F d := by
    simp only [fixF, mem_filter, mem_univ, true_and]
    exact zero_pow (pow_ne_zero d two_ne_zero)
  have h0' : (0 : F) ∉ (range k).image f := by
    simp only [mem_image, not_exists, not_and]
    intro i _ h; exact Units.ne_zero _ h
  calc 2 ^ d = k + 1 := by omega
    _ = (insert (0 : F) ((range k).image f)).card := by
        rw [card_insert_of_notMem h0', card_image_of_injOn hinj, card_range]
    _ ≤ (fixF F d).card := card_le_card (insert_subset h0 (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact hmaps i hi))

end Count

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
