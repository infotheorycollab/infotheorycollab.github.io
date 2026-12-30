import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Crt

/-!
# Theorem 2(a): the pointwise trace-enhanced shortened-Plotkin product bound

For a pairwise coprime factorization `B = ∏ b_i` (odd) and a nonzero binary cyclic code `D` of length
`B` with spectrum `S` (with respect to a primitive `B`-th root `ω`), every `a ∈ S` gives
`δ(D) ≤ 2^{G(a)-1}/(2^{G(a)}-1) · ∏ β_i(a_i)`.
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical
open scoped Function

attribute [local instance] charTwo_of_algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `g_i = gcd(ord_{b_i}(2), ord_{B/b_i}(2))`. -/
def gFac (b : ι → ℕ) (i : ι) : ℕ := Nat.gcd (ordTwo (b i)) (ordTwo ((∏ j, b j) / b i))

/-- `G(a) = lcm_i h_i(a_i)`. -/
def GFac (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (a : ZMod (∏ i, b i)) : ℕ :=
  univ.lcm fun i => hLoc (b i) (gFac b i) (crt b hcop a i)

/-! ## Arithmetic of orders -/

lemma ordTwo_dvd_of_dvd {d n : ℕ} (hd : d ∣ n) : ordTwo d ∣ ordTwo n := by
  unfold ordTwo
  have := orderOf_map_dvd (ZMod.castHom hd (ZMod d)).toMonoidHom (2 : ZMod n)
  have h2 : (ZMod.castHom hd (ZMod d)).toMonoidHom (2 : ZMod n) = 2 :=
    map_ofNat (ZMod.castHom hd (ZMod d)) 2
  rwa [h2] at this

lemma ordTwo_dvd_iff {n k : ℕ} : ordTwo n ∣ k ↔ (2 : ZMod n) ^ k = 1 := orderOf_dvd_iff_pow_eq_one

lemma two_pow_mul_mod {b : ℕ} [NeZero b] (a : ZMod b) (n : ℕ) :
    (2 : ZMod b) ^ n * a = 2 ^ (n % ordTwo (tildeB b a)) * a := by
  set u := ordTwo (tildeB b a)
  have hu : (2 : ZMod b) ^ u * a = a := (two_pow_mul_eq_self_iff a u).mpr dvd_rfl
  have hq : ∀ q, (2 : ZMod b) ^ (u * q) * a = a := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, mul_comm ((2 : ZMod b) ^ (u * q)), mul_assoc, ih, hu]
  conv_lhs => rw [← Nat.div_add_mod n u, pow_add, mul_comm ((2 : ZMod b) ^ (u * (n / u))),
    mul_assoc, hq]

lemma exists_mul_mod_gcd (L u : ℕ) : ∃ t : ℕ, (t * L) % u = Nat.gcd L u % u := by
  rcases Nat.eq_zero_or_pos u with h0 | hu
  · subst h0; exact ⟨1, by simp⟩
  haveI : NeZero u := ⟨hu.ne'⟩
  have hz := Nat.gcd_eq_gcd_ab L u
  refine ⟨((Nat.gcdA L u : ℤ) : ZMod u).val, ?_⟩
  have key : ((((Nat.gcdA L u : ℤ) : ZMod u).val * L : ℕ) : ZMod u) = ((Nat.gcd L u : ℕ) : ZMod u) := by
    have h2 := congrArg (fun z : ℤ => (z : ZMod u)) hz
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero] at h2
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, h2, mul_comm]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp key

lemma two_pow_mul_eq_of_mod {b : ℕ} [NeZero b] (a : ZMod b) {m n : ℕ}
    (h : m % ordTwo (tildeB b a) = n % ordTwo (tildeB b a)) :
    (2 : ZMod b) ^ m * a = 2 ^ n * a := by
  rw [two_pow_mul_mod a m, two_pow_mul_mod a n, h]

lemma two_pow_iter {b : ℕ} {a : ZMod b} {E h : ℕ} (hE : (2 : ZMod b) ^ E * a = 2 ^ h * a) (p : ℕ) :
    (2 : ZMod b) ^ (E * p) * a = 2 ^ (h * p) * a := by
  induction p with
  | zero => simp
  | succ p ih =>
    calc (2 : ZMod b) ^ (E * (p + 1)) * a = 2 ^ E * (2 ^ (E * p) * a) := by ring
      _ = 2 ^ E * (2 ^ (h * p) * a) := by rw [ih]
      _ = 2 ^ (h * p) * (2 ^ E * a) := by ring
      _ = 2 ^ (h * p) * (2 ^ h * a) := by rw [hE]
      _ = 2 ^ (h * (p + 1)) * a := by ring

lemma prod_div_eq_prod_erase (b : ι → ℕ) (i : ι) (hb : 0 < b i) :
    (∏ j, b j) / b i = ∏ j ∈ univ.erase i, b j := by
  rw [← Finset.mul_prod_erase univ b (mem_univ i), Nat.mul_div_cancel_left _ hb]

lemma dvd_prod_div (b : ι → ℕ) {i j : ι} (hb : 0 < b i) (hij : j ≠ i) :
    b j ∣ (∏ k, b k) / b i := by
  rw [prod_div_eq_prod_erase b i hb]
  exact Finset.dvd_prod_of_mem b (mem_erase.mpr ⟨hij, mem_univ j⟩)

/-! ## The box lies in the doubling orbit -/

section Box

variable (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [hB : NeZero (∏ i, b i)]

lemma ne_zero_of_prod (i : ι) : NeZero (b i) :=
  ⟨fun h => NeZero.ne (∏ i, b i) (Finset.prod_eq_zero (mem_univ i) h)⟩

lemma odd_of_prod (hodd : Odd (∏ i, b i)) (i : ι) : Odd (b i) :=
  Odd.of_dvd_nat hodd (Finset.dvd_prod_of_mem b (mem_univ i))

/-- One coordinate step: `2^{E_i}` acts as `2^{h_i}` on the `i`-th coordinate of `a` and trivially on
all other coordinates. -/
lemma exists_step (a : ZMod (∏ i, b i)) (i : ι) :
    ∃ E : ℕ, (2 : ZMod (b i)) ^ E * crt b hcop a i =
        2 ^ hLoc (b i) (gFac b i) (crt b hcop a i) * crt b hcop a i ∧
      ∀ j, j ≠ i → (2 : ZMod (b j)) ^ E = 1 := by
  haveI := ne_zero_of_prod b i
  have hbi : 0 < b i := Nat.pos_of_ne_zero (NeZero.ne _)
  set ai := crt b hcop a i
  set L := ordTwo ((∏ j, b j) / b i)
  set u := ordTwo (tildeB (b i) ai)
  obtain ⟨t, ht⟩ := exists_mul_mod_gcd L u
  refine ⟨t * L, ?_, ?_⟩
  · apply two_pow_mul_eq_of_mod
    rw [ht]
    congr 1
    -- `gcd(L, u) = gcd(gcd(e, L), u)` since `u ∣ e`
    have hue : u ∣ ordTwo (b i) := ordTwo_dvd_of_dvd (tildeB_dvd (b i) ai)
    unfold hLoc gFac
    rw [Nat.gcd_comm (ordTwo (b i)) L, Nat.gcd_assoc, Nat.gcd_eq_right hue]
  · intro j hji
    have hdvd : ordTwo (b j) ∣ L := ordTwo_dvd_of_dvd (dvd_prod_div b hbi hji)
    obtain ⟨c, hc⟩ := hdvd
    rw [show t * L = ordTwo (b j) * (c * t) by rw [hc]; ring, pow_mul]
    have : (2 : ZMod (b j)) ^ ordTwo (b j) = 1 := pow_orderOf_eq_one _
    rw [this, one_pow]

/-- The box element with exponents `p`. -/
def boxPt (a : ZMod (∏ i, b i)) (p : ι → ℕ) : ZMod (∏ i, b i) :=
  (crt b hcop).symm fun i => (2 : ZMod (b i)) ^ (hLoc (b i) (gFac b i) (crt b hcop a i) * p i) *
    crt b hcop a i

lemma crt_two_pow_mul (x : ZMod (∏ i, b i)) (n : ℕ) (i : ι) :
    crt b hcop ((2 : ZMod (∏ i, b i)) ^ n * x) i = (2 : ZMod (b i)) ^ n * crt b hcop x i := by
  rw [map_mul, map_pow, map_ofNat]
  rfl

lemma boxPt_mem_orb (a : ZMod (∏ i, b i)) (p : ι → ℕ) : boxPt b hcop a p ∈ orb a := by
  choose E hE1 hE2 using exists_step b hcop a
  refine ⟨∑ i, E i * p i, ?_⟩
  apply (crt b hcop).injective
  unfold boxPt
  rw [RingEquiv.apply_symm_apply]
  funext k
  rw [crt_two_pow_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.mul_prod_erase univ (fun i => (2 : ZMod (b k)) ^ (E i * p i)) (mem_univ k)]
  have hrest : ∏ x ∈ univ.erase k, (2 : ZMod (b k)) ^ (E x * p x) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    rw [pow_mul, hE2 x k (ne_of_mem_erase hx).symm, one_pow]
  rw [hrest, mul_one]
  exact (two_pow_iter (hE1 k) (p k)).symm

end Box

/-! ## Frobenius trace sums -/

section Trace

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- `trs h r z = ∑_{k<r} z^{2^{hk}}`. -/
def trs (h r : ℕ) (z : F) : F := ∑ k ∈ range r, z ^ (2 ^ (h * k))

lemma trs_frob {h r : ℕ} {z : F} (hz : z ^ (2 ^ (h * r)) = z) : trs h r z ^ (2 ^ h) = trs h r z := by
  unfold trs
  rw [frob_sum]
  have : ∀ k, (z ^ (2 ^ (h * k))) ^ (2 ^ h) = z ^ (2 ^ (h * (k + 1))) := by
    intro k; rw [← pow_mul, ← pow_add, mul_add, mul_one]
  simp_rw [this]
  rcases Nat.eq_zero_or_pos r with hr0 | _
  · subst hr0; simp
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun k => z ^ (2 ^ (h * k)))]
    rw [hz]; simp [add_comm]

lemma trs_sub (h r : ℕ) (x y : F) : trs h r (x - y) = trs h r x - trs h r y := by
  unfold trs
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => frob_sub x y _

lemma trs_zero (h r : ℕ) : trs h r (0 : F) = 0 := by
  unfold trs
  exact Finset.sum_eq_zero fun k _ => zero_pow (pow_ne_zero _ two_ne_zero)

end Trace

/-! ## Transform of a finite character combination -/

section Comb

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {m : ℕ} [NeZero m] {ω : F}

lemma ch_sum (hω1 : ω ^ m = 1) {α : Type*} (s : Finset α) (x : α → ZMod m) :
    ch ω (∑ k ∈ s, x k) = ∏ k ∈ s, ch ω (x k) := by
  induction s using Finset.induction_on with
  | empty => simp [ch_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, ch_add hω1, ih]

lemma dft_comb (hω : IsPrimitiveRoot ω m) (hm : Odd m) {α : Type*} (Q : Finset α) (γ : α → F)
    (Z : α → ZMod m) (x : ZMod m) :
    dft ω (fun j => ∑ q ∈ Q, γ q * ch ω (Z q * j)) x = ∑ q ∈ Q.filter (fun q => Z q = x), γ q := by
  have : (fun j => ∑ q ∈ Q, γ q * ch ω (Z q * j)) = ∑ q ∈ Q, (fun j => γ q * ch ω (Z q * j)) := by
    funext j; simp [Finset.sum_apply]
  rw [this, dft_sum, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 := dft_charComb hω hm {Z q} (fun _ => γ q) x
  simp only [Finset.sum_singleton, Finset.mem_singleton] at h1
  rw [h1]
  by_cases h : Z q = x
  · simp [h]
  · simp [h, Ne.symm h]

end Comb

/-! ## The pointwise bound -/

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

lemma lift1_natCast_mul' (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (i : ι) (n : ℕ)
    (z : ZMod (b i)) :
    lift1 b hcop i ((n : ZMod (b i)) * z) = (n : ZMod (∏ i, b i)) * lift1 b hcop i z := by
  apply (crt b hcop).injective
  rw [map_mul, crt_lift1, crt_lift1, map_natCast]
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [Pi.single_apply, hk]

/-- **Theorem 2(a).** -/
theorem pointwise_bound (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)]
    (hodd : Odd (∏ i, b i)) {ω : F} (hω : IsPrimitiveRoot ω (∏ i, b i))
    (D : CyclicCode (∏ i, b i)) {a : ZMod (∏ i, b i)} (ha : a ∈ spec ω D) :
    D.relDist ≤ (2 : ℝ) ^ (GFac b hcop a - 1) / (2 ^ GFac b hcop a - 1) *
      ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) := by
  classical
  haveI hbne : ∀ i, NeZero (b i) := ne_zero_of_prod b
  have hbodd : ∀ i, Odd (b i) := odd_of_prod b hodd
  have hω1 : ω ^ (∏ i, b i) = 1 := hω.pow_eq_one
  have hBpos : 0 < (∏ i, b i) := Nat.pos_of_ne_zero (NeZero.ne (∏ i, b i))
  -- the field size
  obtain ⟨Mp, -, hcard⟩ := FiniteField.card F 2
  set M : ℕ := (Mp : ℕ) with hM
  have hω0 : ω ≠ 0 := hω.ne_zero hBpos.ne'
  have h2M : (2 : ZMod (∏ i, b i)) ^ M = 1 := by
    have h1 := FiniteField.pow_card_sub_one_eq_one ω hω0
    rw [hcard] at h1
    have hd := hω.dvd_of_pow_eq_one _ h1
    have h3 : (((2 ^ M - 1 : ℕ)) : ZMod (∏ i, b i)) = 0 := (CharP.cast_eq_zero_iff (ZMod (∏ i, b i)) (∏ i, b i) _).mpr hd
    rw [Nat.cast_sub Nat.one_le_two_pow] at h3
    push_cast at h3
    exact sub_eq_zero.mp h3
  have hordM : ∀ d, d ∣ (∏ i, b i) → ordTwo d ∣ M := by
    intro d hd
    rw [ordTwo_dvd_iff]
    have := congrArg (ZMod.castHom hd (ZMod d)) h2M
    rwa [map_pow, map_ofNat, map_one] at this
  -- local data
  set ai : (i : ι) → ZMod (b i) := fun i => crt b hcop a i with hai
  set hh : ι → ℕ := fun i => hLoc (b i) (gFac b i) (ai i) with hhh
  set uu : ι → ℕ := fun i => ordTwo (tildeB (b i) (ai i)) with huu
  set rr : ι → ℕ := fun i => uu i / hh i with hrr
  have hupos : ∀ i, 0 < uu i := fun i =>
    haveI : NeZero (tildeB (b i) (ai i)) := ⟨(tildeB_pos (ai i)).ne'⟩
    ordTwo_pos (Odd.of_dvd_nat (hbodd i) (tildeB_dvd _ _))
  have hhpos : ∀ i, 0 < hh i := fun i => Nat.gcd_pos_of_pos_right _ (hupos i)
  have hhu : ∀ i, hh i ∣ uu i := fun i => Nat.gcd_dvd_right _ _
  have hhr : ∀ i, hh i * rr i = uu i := fun i => Nat.mul_div_cancel' (hhu i)
  have huM : ∀ i, uu i ∣ M := fun i => hordM _ ((tildeB_dvd _ _).trans
    (Finset.dvd_prod_of_mem b (mem_univ i)))
  set G := GFac b hcop a with hGdef
  have hhG : ∀ i, hh i ∣ G := fun i => Finset.dvd_lcm (mem_univ i)
  have hGpos : 0 < G := by
    rcases Nat.eq_zero_or_pos G with h0 | h0
    · exfalso
      have : G ∣ ∏ i, hh i := Finset.lcm_dvd_iff.mpr fun i _ => Finset.dvd_prod_of_mem hh (mem_univ i)
      rw [h0, zero_dvd_iff, Finset.prod_eq_zero_iff] at this
      obtain ⟨i, -, hi⟩ := this
      exact (hhpos i).ne' hi
    · exact h0
  have hGM : G ∣ M := Finset.lcm_dvd_iff.mpr fun i _ => (hhu i).trans (huM i)
  -- local roots and local words
  set ωl : ι → F := fun i => locRoot b hcop ω i with hωl
  have hωl : ∀ i, IsPrimitiveRoot (ωl i) (b i) := fun i => locRoot_isPrimitive b hcop hω i
  have hloc := fun i => local_plotkin (hωl i) (hbodd i) hcard (ai i) (hhpos i) (hhu i) (huM i)
  choose μ hμ0 hμfix hμwt using hloc
  set wl : (i : ι) → ZMod (b i) → F := fun i => wd (ωl i) (ai i) (hh i) (rr i) (μ i) with hwl
  set W : ZMod (∏ i, b i) → F := fun j => ∏ i, wl i (crt b hcop j i) with hW
  -- expansion of `W`
  set P := Fintype.piFinset fun i => range (rr i) with hP
  set β : (ι → ℕ) → F := fun p => ∏ i, μ i ^ (2 ^ (hh i * p i)) with hβ
  set Y : (ι → ℕ) → ZMod (∏ i, b i) := fun p => boxPt b hcop a p with hY
  have hlocal : ∀ i (j : ZMod (∏ i, b i)) (k : ℕ),
      (μ i * ch (ωl i) (ai i * crt b hcop j i)) ^ (2 ^ (hh i * k)) =
        μ i ^ (2 ^ (hh i * k)) *
          ch ω (lift1 b hcop i ((2 : ZMod (b i)) ^ (hh i * k) * ai i) * j) := by
    intro i j k
    rw [mul_pow]
    congr 1
    have e1 : ch (ωl i) (ai i * crt b hcop j i) = ch ω (lift1 b hcop i (ai i) * j) := by
      rw [lift1_mul, ch_lift1 b hcop hω1]
      rfl
    rw [e1, ch_pow hω1]
    congr 1
    rw [show ((2 : ZMod (b i)) ^ (hh i * k)) = (((2 ^ (hh i * k) : ℕ)) : ZMod (b i)) by push_cast; rfl,
      lift1_natCast_mul', mul_assoc]
  have hWexp : W = fun j => ∑ p ∈ P, β p * ch ω (Y p * j) := by
    funext j
    simp only [hW, hwl, wd]
    simp_rw [hlocal]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← ch_sum hω1, ← Finset.sum_mul]
    congr 2
    simp only [hY, boxPt]
    rw [crt_symm_eq_sum]
  -- the trace words
  set K := fixF F G with hK
  have hKcard : K.card = 2 ^ G := card_fixF F hcard hGpos hGM
  have hKsub : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ K := by
    intro x hx y hy
    simp only [hK, fixF, mem_filter, mem_univ, true_and] at hx hy ⊢
    rw [frob_sub, hx, hy]
  set v : F → ZMod (∏ i, b i) → F := fun l j => trs 1 G (l * W j) with hv
  have hWfix : ∀ j, W j ^ (2 ^ G) = W j := by
    intro j
    simp only [hW]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine frob_of_dvd ?_ (hhG i)
    exact wd_frob (hωl i).pow_eq_one (ai i) (hhr i) (hμfix i) _
  have hvexp : ∀ l, v l = fun j => ∑ q ∈ range G ×ˢ P,
      (l * β q.2) ^ (2 ^ q.1) * ch ω ((2 : ZMod (∏ i, b i)) ^ q.1 * Y q.2 * j) := by
    intro l
    funext j
    simp only [hv, trs, hWexp, Finset.sum_product]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, one_mul, frob_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← mul_assoc, mul_pow, ch_pow hω1]
    congr 2
    push_cast; ring
  -- tie lemma: only `(0, 0)` hits `a`
  have htie : ∀ q ∈ range G ×ˢ P, (2 : ZMod (∏ i, b i)) ^ q.1 * Y q.2 = a ↔ q = (0, 0) := by
    rintro ⟨t, p⟩ hq
    rw [mem_product, mem_range, Fintype.mem_piFinset] at hq
    constructor
    · intro he
      have hcomp : ∀ i, (2 : ZMod (b i)) ^ (t + hh i * p i) * ai i = ai i := by
        intro i
        have := congrFun (congrArg (crt b hcop) he) i
        rw [crt_two_pow_mul] at this
        simp only [hY, boxPt, RingEquiv.apply_symm_apply] at this
        rw [pow_add, mul_assoc]
        exact this
      have hdiv : ∀ i, hh i ∣ t := by
        intro i
        have h1 := (two_pow_mul_eq_self_iff (ai i) _).mp (hcomp i)
        have h2 : hh i ∣ t + hh i * p i := (hhu i).trans h1
        exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp (by rwa [add_comm] at h2)
      have hGt : G ∣ t := Finset.lcm_dvd_iff.mpr fun i _ => hdiv i
      have ht0 : t = 0 := Nat.eq_zero_of_dvd_of_lt hGt hq.1
      subst ht0
      have hp0 : ∀ i, p i = 0 := by
        intro i
        have h1 := (two_pow_mul_eq_self_iff (ai i) _).mp (by simpa using hcomp i)
        have h2 : hh i * rr i ∣ hh i * p i := by rw [hhr i]; exact h1
        have h3 := (Nat.mul_dvd_mul_iff_left (hhpos i)).mp h2
        have h4 := mem_range.mp (hq.2 i)
        exact Nat.eq_zero_of_dvd_of_lt h3 h4
      simp only [Prod.mk.injEq, true_and]
      funext i; exact hp0 i
    · intro he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      simp only [pow_zero, one_mul, hY, boxPt, Pi.zero_apply, mul_zero]
      exact (crt b hcop).symm_apply_apply a
  have hP0 : (0 : ι → ℕ) ∈ P := by
    rw [hP, Fintype.mem_piFinset]; intro i
    exact mem_range.mpr (Nat.div_pos (Nat.le_of_dvd (hupos i) (hhu i)) (hhpos i))
  have hdfta : ∀ l, dft ω (v l) a = l * β 0 := by
    intro l
    rw [hvexp, dft_comb hω hodd]
    have : (range G ×ˢ P).filter (fun q => (2 : ZMod (∏ i, b i)) ^ q.1 * Y q.2 = a) = {(0, 0)} := by
      ext q
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hq, he⟩; exact (htie q hq).mp he
      · intro he
        have hq : q ∈ range G ×ˢ P := by rw [he, mem_product]; exact ⟨mem_range.mpr hGpos, hP0⟩
        exact ⟨hq, (htie q hq).mpr he⟩
    rw [this, Finset.sum_singleton]
    simp
  have hβ0 : β 0 ≠ 0 := by
    simp only [hβ, Pi.zero_apply, mul_zero, pow_zero, pow_one]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hμ0 i
  have hvfreq : ∀ l, FreqIn ω (v l) (orb a) := by
    intro l x hx
    rw [hvexp, dft_comb hω hodd]
    refine Finset.sum_eq_zero fun q hq => ?_
    exfalso
    rw [mem_filter] at hq
    apply hx
    rw [← hq.2]
    exact orb_pow_double (boxPt_mem_orb b hcop a q.2) q.1
  have hvsq : ∀ l ∈ K, ∀ j, v l j ^ 2 = v l j := by
    intro l hl j
    simp only [hK, fixF, mem_filter, mem_univ, true_and] at hl
    have := trs_frob (h := 1) (r := G) (z := l * W j) (by rw [one_mul, mul_pow, hl, hWfix])
    simpa using this
  -- weights
  have hwtW : wt W = ∏ i, wt (wl i) := by
    unfold wt
    have e1 : (univ.filter fun j => W j ≠ 0) =
        (univ.filter fun j : ZMod (∏ i, b i) => ∀ i, wl i (crt b hcop j i) ≠ 0) := by
      ext j; simp [hW, Finset.prod_ne_zero_iff]
    rw [e1]
    have e2 : (univ.filter fun j : ZMod (∏ i, b i) => ∀ i, wl i (crt b hcop j i) ≠ 0).card =
        (Fintype.piFinset fun i => univ.filter fun y => wl i y ≠ 0).card := by
      refine Finset.card_bij (fun j _ => crt b hcop j) ?_ ?_ ?_
      · intro j hj
        rw [Fintype.mem_piFinset]
        intro i
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact hj i
      · intro j₁ _ j₂ _ h; exact (crt b hcop).injective h
      · intro y hy
        refine ⟨(crt b hcop).symm y, ?_, by simp⟩
        rw [Fintype.mem_piFinset] at hy
        simp only [mem_filter, mem_univ, true_and, RingEquiv.apply_symm_apply]
        intro i
        have := hy i
        simp only [mem_filter, mem_univ, true_and] at this
        exact this
    rw [e2, Fintype.card_piFinset]
  -- counting the trace words
  have hcount : ∀ j, ((K.erase 0).filter fun l => v l j ≠ 0).card ≤
      if W j = 0 then 0 else 2 ^ (G - 1) := by
    intro j
    by_cases hWj : W j = 0
    · rw [if_pos hWj]
      simp [hv, hWj, trs_zero]
    · rw [if_neg hWj]
      have h1 : ((K.erase 0).filter fun l => v l j ≠ 0).card ≤ (K.filter fun l => v l j ≠ 0).card :=
        card_le_card (filter_subset_filter _ (erase_subset _ _))
      have h2 := card_ne_zero_mul_le K hKsub (fun l => v l j)
        (fun x y => by simp only [hv]; rw [sub_mul, trs_sub]) (fixF F 1)
        (by
          intro l hl
          simp only [fixF, mem_filter, mem_univ, true_and]
          have := hvsq l hl j
          simpa using this) 2 (by simpa using card_fixF_le F (d := 1) le_rfl)
      rw [hKcard] at h2
      have h3 : 2 ^ G = 2 * 2 ^ (G - 1) := by
        rw [← pow_succ']; congr 1; omega
      omega
  have hsum : ∑ l ∈ K.erase 0, wt (v l) ≤ 2 ^ (G - 1) * wt W := by
    have e1 : ∑ l ∈ K.erase 0, wt (v l) = ∑ j, ((K.erase 0).filter fun l => v l j ≠ 0).card := by
      calc ∑ l ∈ K.erase 0, wt (v l)
          = ∑ l ∈ K.erase 0, ∑ j, (if v l j ≠ 0 then 1 else 0) :=
            Finset.sum_congr rfl fun l _ => Finset.card_filter _ _
        _ = ∑ j, ∑ l ∈ K.erase 0, (if v l j ≠ 0 then 1 else 0) := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
    rw [e1]
    calc ∑ j, ((K.erase 0).filter fun l => v l j ≠ 0).card
        ≤ ∑ j, (if W j = 0 then 0 else 2 ^ (G - 1)) := Finset.sum_le_sum fun j _ => hcount j
      _ = 2 ^ (G - 1) * wt W := by
          unfold wt
          rw [Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : W j = 0 <;> simp [h]
  have h0K : (0 : F) ∈ K := by
    simp only [hK, fixF, mem_filter, mem_univ, true_and]
    exact zero_pow (pow_ne_zero _ two_ne_zero)
  have hKe : (K.erase 0).card = 2 ^ G - 1 := by rw [card_erase_of_mem h0K, hKcard]
  have hne : (K.erase 0).Nonempty := by
    rw [← card_pos, hKe]
    have : 2 ≤ 2 ^ G := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ G := Nat.pow_le_pow_right (by norm_num) hGpos
    omega
  obtain ⟨l, hlmem, hlavg⟩ := exists_le_average (K.erase 0) hne fun l => wt (v l)
  have hl0 : l ≠ 0 := ne_of_mem_erase hlmem
  have hlK : l ∈ K := mem_of_mem_erase hlmem
  -- the binary codeword
  obtain ⟨c, hc⟩ := exists_binary_of_sq_eq_self (v l) (hvsq l hlK)
  simp only [spec, mem_filter, mem_univ, true_and] at ha
  obtain ⟨c0, hc0, hc0a⟩ := ha
  have hcD : c ∈ D.code := by
    refine mem_of_freqIn_orb hω hodd D hc0 hc0a ?_
    rw [hc]; exact hvfreq l
  have hcne : c ≠ 0 := by
    intro h0
    have : dft ω (v l) a = 0 := by
      rw [← hc, h0]
      simp [dft, emb]
    rw [hdfta] at this
    exact mul_ne_zero hl0 hβ0 this
  have hwtc : wt c = wt (v l) := by
    unfold wt
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]
    rw [← hc]
    simp only [emb]
    constructor
    · intro h h'
      exact h ((map_eq_zero_iff _ (algebraMap (ZMod 2) F).injective).mp h')
    · intro h h'
      exact h (by rw [h', map_zero])
  have hmin : D.minDist ≤ wt (v l) := hwtc ▸ D.minDist_le hcD hcne
  -- real arithmetic
  have hBR : (0 : ℝ) < (∏ i, b i) := by exact_mod_cast hBpos
  have hG1 : (1 : ℝ) ≤ 2 ^ G - 1 := by
    have : (2 : ℝ) ≤ 2 ^ G := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ G := pow_le_pow_right₀ (by norm_num) hGpos
    linarith
  have hkey : (wt (v l) : ℝ) * (2 ^ G - 1) ≤ 2 ^ (G - 1) * wt W := by
    have h1 : wt (v l) * (2 ^ G - 1) ≤ 2 ^ (G - 1) * wt W := by
      rw [← hKe]; exact hlavg.trans hsum
    have h2 : ((2 ^ G - 1 : ℕ) : ℝ) = (2 : ℝ) ^ G - 1 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
    have h1R := (Nat.cast_le (α := ℝ)).mpr h1
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub Nat.one_le_two_pow] at h1R
    push_cast at h1R
    linarith
  have hratio : (wt W : ℝ) / (∏ i, b i) = ∏ i, (wt (wl i) : ℝ) / b i := by
    rw [hwtW]; push_cast
    rw [Finset.prod_div_distrib]
  have hloc' : ∀ i, (wt (wl i) : ℝ) / b i ≤ betaLoc (b i) (gFac b i) (ai i) := fun i => hμwt i
  have hprod : (wt W : ℝ) / (∏ i, b i) ≤ ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) := by
    rw [hratio]
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hloc' i
  have hfac : (0 : ℝ) ≤ (2 : ℝ) ^ (G - 1) / (2 ^ G - 1) := by positivity
  unfold CyclicCode.relDist
  calc (D.minDist : ℝ) / (∏ i, b i) ≤ (wt (v l) : ℝ) / (∏ i, b i) := by
        apply div_le_div_of_nonneg_right _ hBR.le; exact_mod_cast hmin
    _ ≤ (2 : ℝ) ^ (G - 1) / (2 ^ G - 1) * ((wt W : ℝ) / (∏ i, b i)) := by
        have hGp : (0 : ℝ) < 2 ^ G - 1 := by linarith
        rw [div_le_iff₀ hBR]
        have heq : (2 : ℝ) ^ (G - 1) / (2 ^ G - 1) * ((wt W : ℝ) / (∏ i, b i)) * (∏ i, b i) =
            (2 : ℝ) ^ (G - 1) * wt W / (2 ^ G - 1) := by
          field_simp [hBR.ne', hGp.ne']
        rw [heq, le_div_iff₀ hGp]
        exact hkey
    _ ≤ (2 : ℝ) ^ (G - 1) / (2 ^ G - 1) * ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) :=
        mul_le_mul_of_nonneg_left hprod hfac

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
