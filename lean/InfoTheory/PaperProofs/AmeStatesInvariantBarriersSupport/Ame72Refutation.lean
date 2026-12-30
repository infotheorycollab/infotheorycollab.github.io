import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.ThreeCopyContraction

/-!
# Theorem 4: Four-Term Central-Projector Refutation of `AME(7, 2)`

Formalizes Theorem 4 (`thm:ame72`) of `paper/ame-states-invariant-barriers/main.tex`:
- Central orthogonal Hermitian idempotents `P_{(3)}, P_{(1,1,1)}, P_{(2,1)} ∈ ℂ[S_3]` (Eq. (18)).
- Explicit 4-term party-symmetrized positive semidefinite operator `O_7` (Eq. (19)) with weights
  `(9, 80, 210, 312)` on `k_1 = 2, 3, 4, 5`.
- Exact integer polynomial expansion over all `C(12, 5) = 792` compositions of `7` into `6` parts:
  1. Every one of the `6` unconstrained `n = 7` `G_72`-orbits has coefficient `0`.
  2. For every `d ≥ 2` and every `AME(7, d)` state `ψ`,
     `Tr(O_7 ρ^{⊗ 3}) = (d - 1)^2 (19 d^4 - 152 d^3 + 474 d^2 - 680 d + 375) / (108 d^6)`.
  3. At `d = 2`, `Tr(O_7 ρ^{⊗ 3}) = -1 / 6912 < 0`, contradicting `O_7 ⪰ 0`; hence no `AME(7, 2)`
     state exists (`¬ ∃ ψ, IsAME 7 2 ψ`).
  4. Uniqueness of `O_7` as the unique negative extreme ray (up to positive scaling) in the
     `k_0 = 0` central-projector slice eliminating all `6` unconstrained orbits at `d = 2`.
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

open scoped BigOperators

/-! ### Central Orthogonal Hermitian Idempotents in `ℚ[S_3]` -/

def sixP3 (_ : S3) : ℤ := 1

def sixP111 (p : S3) : ℤ :=
  if p ∈ A3Finset then 1 else -1

def sixP21 (p : S3) : ℤ :=
  if p = s3_e then 4 else if p ∈ A3Finset then -2 else 0

/-- Group-algebra convolution `(f * g)(p) = ∑_q f(q) g(q⁻¹ p)` on `S_3 → ℚ`. -/
def s3Conv (f g : S3 → ℚ) (p : S3) : ℚ :=
  ∑ q : S3, f q * g (q⁻¹ * p)

/-- Explicit 6-element list of `S_3`. -/
def s3List : List S3 := [s3_e, s3_c, s3_c2, s3_t01, s3_t02, s3_t12]

/-- Integer group-algebra convolution on `S_3 → ℤ` for fast kernel `decide`. -/
def s3ConvZ (f g : S3 → ℤ) (p : S3) : ℤ :=
  (s3List.map fun q => f q * g (q⁻¹ * p)).sum

def P3Q (p : S3) : ℚ := (sixP3 p : ℚ) / 6
def P111Q (p : S3) : ℚ := (sixP111 p : ℚ) / 6
def P21Q (p : S3) : ℚ := (sixP21 p : ℚ) / 6

lemma s3Conv_div6 (f g : S3 → ℤ) (p : S3) :
    s3Conv (fun q => (f q : ℚ) / 6) (fun q => (g q : ℚ) / 6) p = (s3ConvZ f g p : ℚ) / 36 := by
  unfold s3Conv s3ConvZ s3List
  have huniv : (Finset.univ : Finset S3) = {s3_e, s3_c, s3_c2, s3_t01, s3_t02, s3_t12} := by decide
  have hd : s3_e ∉ ({s3_c, s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
      s3_c ∉ ({s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
      s3_c2 ∉ ({s3_t01, s3_t02, s3_t12} : Finset S3) ∧
      s3_t01 ∉ ({s3_t02, s3_t12} : Finset S3) ∧
      s3_t02 ∉ ({s3_t12} : Finset S3) := by decide
  rw [huniv]
  simp only [Finset.sum_insert hd.1, Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2.1,
    Finset.sum_insert hd.2.2.2.1, Finset.sum_insert hd.2.2.2.2, Finset.sum_singleton,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  push_cast
  ring

/-- Eq. (18): `P_{(3)}, P_{(1,1,1)}, P_{(2,1)}` are central orthogonal Hermitian idempotents
summing to the identity `e` in `ℚ[S_3]`. -/
theorem s3_central_projectors_spec :
    (∀ p, s3Conv P3Q P3Q p = P3Q p) ∧
    (∀ p, s3Conv P111Q P111Q p = P111Q p) ∧
    (∀ p, s3Conv P21Q P21Q p = P21Q p) ∧
    (∀ p, s3Conv P3Q P111Q p = 0) ∧
    (∀ p, s3Conv P3Q P21Q p = 0) ∧
    (∀ p, s3Conv P111Q P21Q p = 0) ∧
    (∀ p, P3Q p + P111Q p + P21Q p = if p = s3_e then 1 else 0) ∧
    (∀ p, P3Q p⁻¹ = P3Q p ∧ P111Q p⁻¹ = P111Q p ∧ P21Q p⁻¹ = P21Q p) ∧
    (∀ g p, P3Q (g * p * g⁻¹) = P3Q p ∧ P111Q (g * p * g⁻¹) = P111Q p ∧ P21Q (g * p * g⁻¹) = P21Q p) := by
  have hz :
      (∀ p, s3ConvZ sixP3 sixP3 p = 6 * sixP3 p) ∧
      (∀ p, s3ConvZ sixP111 sixP111 p = 6 * sixP111 p) ∧
      (∀ p, s3ConvZ sixP21 sixP21 p = 6 * sixP21 p) ∧
      (∀ p, s3ConvZ sixP3 sixP111 p = 0) ∧
      (∀ p, s3ConvZ sixP3 sixP21 p = 0) ∧
      (∀ p, s3ConvZ sixP111 sixP21 p = 0) ∧
      (∀ p, sixP3 p + sixP111 p + sixP21 p = if p = s3_e then 6 else 0) ∧
      (∀ p, sixP3 p⁻¹ = sixP3 p ∧ sixP111 p⁻¹ = sixP111 p ∧ sixP21 p⁻¹ = sixP21 p) ∧
      (∀ g p, sixP3 (g * p * g⁻¹) = sixP3 p ∧ sixP111 (g * p * g⁻¹) = sixP111 p ∧ sixP21 (g * p * g⁻¹) = sixP21 p) := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; unfold P3Q; rw [s3Conv_div6, hz.1 p]; push_cast; ring
  · intro p; unfold P111Q; rw [s3Conv_div6, hz.2.1 p]; push_cast; ring
  · intro p; unfold P21Q; rw [s3Conv_div6, hz.2.2.1 p]; push_cast; ring
  · intro p; unfold P3Q P111Q; rw [s3Conv_div6, hz.2.2.2.1 p]; simp
  · intro p; unfold P3Q P21Q; rw [s3Conv_div6, hz.2.2.2.2.1 p]; simp
  · intro p; unfold P111Q P21Q; rw [s3Conv_div6, hz.2.2.2.2.2.1 p]; simp
  · intro p; unfold P3Q P111Q P21Q
    have h : (sixP3 p : ℚ) + (sixP111 p : ℚ) + (sixP21 p : ℚ) = if p = s3_e then 6 else 0 := by
      have hp := hz.2.2.2.2.2.2.1 p
      split_ifs at hp ⊢ <;> exact_mod_cast hp
    split_ifs at h ⊢ <;> linarith
  · intro p; unfold P3Q P111Q P21Q
    have hp := hz.2.2.2.2.2.2.2.1 p
    rw [hp.1, hp.2.1, hp.2.2]; exact ⟨rfl, rfl, rfl⟩
  · intro g p; unfold P3Q P111Q P21Q
    have hp := hz.2.2.2.2.2.2.2.2 g p
    rw [hp.1, hp.2.1, hp.2.2]; exact ⟨rfl, rfl, rfl⟩

/-! ### Positivity of Tensor Products of Hermitian Idempotents on `|ψ⟩^{⊗ 3}` -/

/-- Expectation of a tensor product `⊗_{j=1}^n (∑_p w_j(p) P_p)` on a pure 3-copy state `|ψ⟩^{⊗ 3}`. -/
def tensorExpectation {n d : ℕ} (w : Fin n → S3 → ℂ) (ψ : (Fin n → Fin d) → ℂ) : ℂ :=
  ∑ π : Fin n → S3, (∏ j : Fin n, w j (π j)) * threeCopyTrace ψ π

/-- Key positivity lemma: if each `w j : S_3 → ℂ` is a Hermitian idempotent in `ℂ[S_3]`, then
`tensorExpectation w ψ = ∑ i, ‖φ(i)‖^2`, so its real part is non-negative and imaginary part is `0`. -/
lemma tensorExpectation_nonneg {n d : ℕ} (w : Fin n → S3 → ℂ)
    (hidem : ∀ j p, ∑ q : S3, w j q * w j (q⁻¹ * p) = w j p)
    (hherm : ∀ j p, w j p⁻¹ = star (w j p))
    (ψ : (Fin n → Fin d) → ℂ) :
    (tensorExpectation w ψ).im = 0 ∧ 0 ≤ (tensorExpectation w ψ).re := by
  let φ : (Fin 3 → Fin n → Fin d) → ℂ := fun i =>
    ∑ π : Fin n → S3, (∏ j : Fin n, w j (π j)) * ∏ c : Fin 3, ψ (fun j => i (π j c) j)
  have hnorm : tensorExpectation w ψ = ∑ i : Fin 3 → Fin n → Fin d, φ i * star (φ i) := by
    have hexp : ∑ i : Fin 3 → Fin n → Fin d, φ i * star (φ i) =
        ∑ π₁ : Fin n → S3, ∑ π₂ : Fin n → S3,
          (∏ j, w j (π₁ j) * star (w j (π₂ j))) *
          ∑ i : Fin 3 → Fin n → Fin d,
            (∏ c : Fin 3, ψ (fun j => i (π₁ j c) j)) *
            (∏ c : Fin 3, star (ψ (fun j => i (π₂ j c) j))) := by
      simp_rw [φ, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', star_prod]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro π₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro π₂ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.prod_mul_distrib]
      ring
    have hreidx : ∀ π₁ π₂ : Fin n → S3,
        ∑ i : Fin 3 → Fin n → Fin d,
          (∏ c : Fin 3, ψ (fun j => i (π₁ j c) j)) *
          (∏ c : Fin 3, star (ψ (fun j => i (π₂ j c) j))) =
        threeCopyTrace ψ (fun j => (π₂ j)⁻¹ * π₁ j) := by
      intro π₁ π₂
      let eI : (Fin 3 → Fin n → Fin d) ≃ (Fin 3 → Fin n → Fin d) :=
        { toFun := fun i c j => i (π₂ j c) j
          invFun := fun i c j => i ((π₂ j)⁻¹ c) j
          left_inv := fun i => by ext c j; simp
          right_inv := fun i => by ext c j; simp }
      rw [← Equiv.sum_comp eI.symm]
      unfold threeCopyTrace
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl; intro c _; apply congrArg star; apply congrArg ψ; funext j; simp [eI]
    rw [hexp]
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    have hchg : ∑ π₂ : Fin n → S3, ∑ π₁ : Fin n → S3,
        (∏ j, w j (π₁ j) * star (w j (π₂ j))) * threeCopyTrace ψ (fun j => (π₂ j)⁻¹ * π₁ j) =
        ∑ π : Fin n → S3,
          (∑ π₂ : Fin n → S3, ∏ j, w j (π₂ j)⁻¹ * w j (π₂ j * π j)) * threeCopyTrace ψ π := by
      have hinner : ∀ π₂ : Fin n → S3,
          ∑ π₁ : Fin n → S3,
            (∏ j, w j (π₁ j) * star (w j (π₂ j))) * threeCopyTrace ψ (fun j => (π₂ j)⁻¹ * π₁ j) =
          ∑ π : Fin n → S3,
            (∏ j, w j (π₂ j)⁻¹ * w j (π₂ j * π j)) * threeCopyTrace ψ π := by
        intro π₂
        let eP : (Fin n → S3) ≃ (Fin n → S3) :=
          { toFun := fun π j => π₂ j * π j
            invFun := fun π₁ j => (π₂ j)⁻¹ * π₁ j
            left_inv := fun π => by ext j; simp
            right_inv := fun π₁ => by ext j; simp }
        rw [← Equiv.sum_comp eP]
        apply Finset.sum_congr rfl; intro π _
        have hinv : (fun j => (π₂ j)⁻¹ * eP π j) = π := by ext j; simp [eP]
        rw [hinv]
        congr 1
        apply Finset.prod_congr rfl; intro j _
        rw [← hherm j (π₂ j)]
        simp [eP, mul_comm]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro π _
      rw [Finset.sum_mul]
    rw [hchg]
    unfold tensorExpectation
    apply Finset.sum_congr rfl; intro π _
    congr 1
    rw [← Fintype.prod_sum (fun j q => w j q⁻¹ * w j (q * π j))]
    apply Finset.prod_congr rfl; intro j _
    let eInv : S3 ≃ S3 := Equiv.inv S3
    have hrew : ∑ q : S3, w j q⁻¹ * w j (q * π j) = ∑ q : S3, w j q * w j (q⁻¹ * π j) := by
      rw [← Equiv.sum_comp eInv]
      apply Finset.sum_congr rfl; intro q _; simp [eInv]
    exact (hrew.trans (hidem j (π j))).symm
  rw [hnorm]
  constructor
  · rw [Complex.im_sum]
    apply Finset.sum_eq_zero; intro i _
    simp [Complex.mul_conj]
  · rw [Complex.re_sum]
    apply Finset.sum_nonneg; intro i _
    have hre : (φ i * star (φ i)).re = (φ i).re ^ 2 + (φ i).im ^ 2 := by
      simp [Complex.mul_re, sq]
    rw [hre]
    positivity

/-! ### Fast 2-Phase Exact Polynomial Expansion on `Orb72` (List Size ≤ 64) -/

abbrev Tuple6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Orb72 := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

def evalAssoc {α : Type*} (l : List (α × ℤ)) (G : α → ℂ) : ℂ :=
  (l.map (fun kv => (kv.2 : ℂ) * G kv.1)).sum

def assocAdd {α : Type*} [DecidableEq α] (k : α) (v : ℤ) : List (α × ℤ) → List (α × ℤ)
  | [] => [(k, v)]
  | (k', v') :: tl =>
    if k = k' then (k', v' + v) :: tl else (k', v') :: assocAdd k v tl

def assocPrune {α : Type*} (l : List (α × ℤ)) : List (α × ℤ) :=
  l.filter (fun kv => kv.2 != 0)

lemma evalAssoc_assocAdd {α : Type*} [DecidableEq α] (k : α) (v : ℤ)
    (l : List (α × ℤ)) (G : α → ℂ) :
    evalAssoc (assocAdd k v l) G = evalAssoc l G + (v : ℂ) * G k := by
  induction l with
  | nil => simp [assocAdd, evalAssoc]
  | cons kv tl ih =>
    rcases kv with ⟨k', v'⟩
    simp only [assocAdd]
    split_ifs with h
    · subst h; simp only [evalAssoc, List.map_cons, List.sum_cons, Int.cast_add]; ring
    · simp only [evalAssoc, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]; ring

lemma evalAssoc_assocPrune {α : Type*} (l : List (α × ℤ)) (G : α → ℂ) :
    evalAssoc (assocPrune l) G = evalAssoc l G := by
  induction l with
  | nil => simp [assocPrune, evalAssoc]
  | cons kv tl ih =>
    unfold assocPrune at ih ⊢
    simp only [List.filter_cons]
    split_ifs with h
    · simp only [evalAssoc, List.map_cons, List.sum_cons] at ih ⊢; rw [ih]
    · have hz : kv.2 = 0 := by simpa using h
      simp only [evalAssoc, List.map_cons, List.sum_cons, hz, Int.cast_zero, zero_mul, zero_add] at ih ⊢
      exact ih

lemma evalAssoc_foldl_assocAdd {α β : Type*} [DecidableEq β]
    (f : α → β) (w : ℤ) (l : List (α × ℤ)) (acc : List (β × ℤ)) (G : β → ℂ) :
    evalAssoc (l.foldl (fun a kv => assocAdd (f kv.1) (w * kv.2) a) acc) G =
      evalAssoc acc G + (w : ℂ) * evalAssoc l (fun x => G (f x)) := by
  induction l generalizing acc with
  | nil => simp [evalAssoc]
  | cons kv tl ih =>
    simp only [List.foldl_cons]
    rw [ih, evalAssoc_assocAdd]
    simp only [evalAssoc, List.map_cons, List.sum_cons, Int.cast_mul]
    ring

def multVecTuple {n : ℕ} (π : Fin n → S3) : Tuple6 :=
  (multVec π s3_e, multVec π s3_c, multVec π s3_c2,
   multVec π s3_t01, multVec π s3_t02, multVec π s3_t12)

lemma multVec_snoc {n : ℕ} (π : Fin (n + 1) → S3) (q : S3) :
    multVec π q =
      multVec (fun j : Fin n => π j.castSucc) q + if π (Fin.last n) = q then 1 else 0 := by
  unfold multVec
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) (Finset.univ.image Fin.castSucc) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) j
  have hnotin : Fin.last n ∉ (Finset.univ.image Fin.castSucc : Finset (Fin (n + 1))) := by
    simp [Fin.castSucc_ne_last]
  have hfilt_img : (Finset.univ.image Fin.castSucc).filter (fun j => π j = q) =
      (Finset.univ.filter (fun i : Fin n => π i.castSucc = q)).image Fin.castSucc := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩
  rw [huniv, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by intro hm; exact hnotin (Finset.mem_filter.mp hm).1),
      hfilt_img, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
  · rw [add_zero, hfilt_img, Finset.card_image_of_injective _ (Fin.castSucc_injective n)]

private lemma s3_univ_eq :
    (Finset.univ : Finset S3) = {s3_e, s3_c, s3_c2, s3_t01, s3_t02, s3_t12} := by decide

private lemma s3_disj :
    s3_e ∉ ({s3_c, s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
    s3_c ∉ ({s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
    s3_c2 ∉ ({s3_t01, s3_t02, s3_t12} : Finset S3) ∧
    s3_t01 ∉ ({s3_t02, s3_t12} : Finset S3) ∧
    s3_t02 ∉ ({s3_t12} : Finset S3) := by decide

private lemma s3_all_ne :
    s3_e ≠ s3_c ∧ s3_e ≠ s3_c2 ∧ s3_e ≠ s3_t01 ∧ s3_e ≠ s3_t02 ∧ s3_e ≠ s3_t12 ∧
    s3_c ≠ s3_c2 ∧ s3_c ≠ s3_t01 ∧ s3_c ≠ s3_t02 ∧ s3_c ≠ s3_t12 ∧
    s3_c2 ≠ s3_t01 ∧ s3_c2 ≠ s3_t02 ∧ s3_c2 ≠ s3_t12 ∧
    s3_t01 ≠ s3_t02 ∧ s3_t01 ≠ s3_t12 ∧ s3_t02 ≠ s3_t12 := by decide

/-- Phase 1: exact polynomial of `(6 P_{(2,1)})^m` on `(c_e, c_c, c_{c^2})` (at most 36 entries). -/
def stepW21 (l : List ((ℕ × ℕ × ℕ) × ℤ)) : List ((ℕ × ℕ × ℕ) × ℤ) :=
  assocPrune (l.foldl (fun acc kv =>
    let (a, b, c) := kv.1
    let v := kv.2
    let acc := assocAdd (a + 1, b, c) (4 * v) acc
    let acc := assocAdd (a, b + 1, c) (-2 * v) acc
    assocAdd (a, b, c + 1) (-2 * v) acc) [])

def phase1 : ℕ → List ((ℕ × ℕ × ℕ) × ℤ)
  | 0 => [((0, 0, 0), 1)]
  | m + 1 => stepW21 (phase1 m)

lemma evalAssoc_stepW21 (l : List ((ℕ × ℕ × ℕ) × ℤ)) (F : ℕ × ℕ × ℕ → ℂ) :
    evalAssoc (stepW21 l) F =
      evalAssoc l (fun t =>
        (4 : ℂ) * F (t.1 + 1, t.2.1, t.2.2) +
        (-2 : ℂ) * F (t.1, t.2.1 + 1, t.2.2) +
        (-2 : ℂ) * F (t.1, t.2.1, t.2.2 + 1)) := by
  unfold stepW21
  rw [evalAssoc_assocPrune]
  suffices ∀ acc : List ((ℕ × ℕ × ℕ) × ℤ),
      evalAssoc (l.foldl (fun acc kv =>
        let (a, b, c) := kv.1
        let v := kv.2
        let acc := assocAdd (a + 1, b, c) (4 * v) acc
        let acc := assocAdd (a, b + 1, c) (-2 * v) acc
        assocAdd (a, b, c + 1) (-2 * v) acc) acc) F =
      evalAssoc acc F +
        evalAssoc l (fun t =>
          (4 : ℂ) * F (t.1 + 1, t.2.1, t.2.2) +
          (-2 : ℂ) * F (t.1, t.2.1 + 1, t.2.2) +
          (-2 : ℂ) * F (t.1, t.2.1, t.2.2 + 1)) by
    simpa [evalAssoc] using this []
  induction l with
  | nil => intro acc; simp [evalAssoc]
  | cons kv tl ih =>
    intro acc
    rcases kv with ⟨⟨a, b, c⟩, v⟩
    simp only [List.foldl_cons]
    rw [ih, evalAssoc_assocAdd, evalAssoc_assocAdd, evalAssoc_assocAdd]
    simp only [evalAssoc, List.map_cons, List.sum_cons, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
    ring

lemma evalAssoc_phase1 (m : ℕ) (F : ℕ × ℕ × ℕ → ℂ) :
    ∑ π : Fin m → S3,
      (∏ j : Fin m, (sixP21 (π j) : ℂ)) *
        F (multVec π s3_e, multVec π s3_c, multVec π s3_c2) =
    evalAssoc (phase1 m) F := by
  induction m generalizing F with
  | zero =>
    simp [phase1, evalAssoc, multVec]
  | succ m ih =>
    simp only [phase1, evalAssoc_stepW21]
    rw [← ih]
    let e : (Fin (m + 1) → S3) ≃ (Fin m → S3) × S3 :=
      { toFun := fun π => (fun j => π j.castSucc, π (Fin.last m))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun π => by ext j; exact Fin.lastCases (by simp) (fun i => by simp) j
        right_inv := fun p => by rcases p with ⟨π', q⟩; ext j <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro π' _
    have h6 : ∀ p : S3, (sixP21 p : ℂ) =
        if p = s3_e then 4 else if p = s3_c then -2 else if p = s3_c2 then -2 else 0 := by
      intro p
      have : sixP21 p = if p = s3_e then 4 else if p = s3_c then -2 else if p = s3_c2 then -2 else 0 := by
        revert p; decide
      rw [this]; split_ifs <;> norm_num
    have hterm : ∀ p : S3,
        (∏ j : Fin (m + 1), (sixP21 (e.symm (π', p) j) : ℂ)) *
          F (multVec (e.symm (π', p)) s3_e, multVec (e.symm (π', p)) s3_c, multVec (e.symm (π', p)) s3_c2) =
        (∏ j : Fin m, (sixP21 (π' j) : ℂ)) * ((sixP21 p : ℂ) *
          F (multVec π' s3_e + if p = s3_e then 1 else 0,
             multVec π' s3_c + if p = s3_c then 1 else 0,
             multVec π' s3_c2 + if p = s3_c2 then 1 else 0)) := by
      intro p
      rw [Fin.prod_univ_castSucc]
      have hme := multVec_snoc (e.symm (π', p)) s3_e
      have hmc := multVec_snoc (e.symm (π', p)) s3_c
      have hmc2 := multVec_snoc (e.symm (π', p)) s3_c2
      simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last] at hme hmc hmc2 ⊢
      rw [hme, hmc, hmc2]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    apply congrArg ((∏ j : Fin m, (sixP21 (π' j) : ℂ)) * ·)
    rw [s3_univ_eq]
    simp only [Finset.sum_insert s3_disj.1, Finset.sum_insert s3_disj.2.1,
      Finset.sum_insert s3_disj.2.2.1, Finset.sum_insert s3_disj.2.2.2.1,
      Finset.sum_insert s3_disj.2.2.2.2, Finset.sum_singleton, h6]
    simp only [s3_all_ne, s3_all_ne.1.symm, s3_all_ne.2.1.symm, s3_all_ne.2.2.1.symm,
      s3_all_ne.2.2.2.1.symm, s3_all_ne.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      ↓reduceIte, add_zero, zero_mul]
    ring

lemma sort3_perm_eq (x y z : ℕ) :
    sort3 x y z = sort3 x z y ∧ sort3 x y z = sort3 y x z ∧
    sort3 x y z = sort3 y z x ∧ sort3 x y z = sort3 z x y ∧
    sort3 x y z = sort3 z y x := by
  unfold sort3
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp only <;> omega

lemma sort3_eq_perm_aux (x y z : ℕ) :
    sort3 x y z = (x, y, z) ∨ sort3 x y z = (x, z, y) ∨
    sort3 x y z = (y, x, z) ∨ sort3 x y z = (y, z, x) ∨
    sort3 x y z = (z, x, y) ∨ sort3 x y z = (z, y, x) := by
  unfold sort3
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  · exact Or.inl (by ext <;> dsimp only <;> omega)
  · exact Or.inl (by ext <;> dsimp only <;> omega)
  · exact Or.inr (Or.inl (by ext <;> dsimp only <;> omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> dsimp only <;> omega)))))
  · exact Or.inr (Or.inr (Or.inl (by ext <;> dsimp only <;> omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> dsimp only <;> omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> dsimp only <;> omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> dsimp only <;> omega)))))

lemma sum_inc_sort3 (f : ℕ × ℕ × ℕ → ℂ) (x y z : ℕ) :
    f (sort3 (x + 1) y z) + f (sort3 x (y + 1) z) + f (sort3 x y (z + 1)) =
      let s := sort3 x y z
      f (sort3 (s.1 + 1) s.2.1 s.2.2) + f (sort3 s.1 (s.2.1 + 1) s.2.2) + f (sort3 s.1 s.2.1 (s.2.2 + 1)) := by
  dsimp only
  rcases sort3_eq_perm_aux x y z with h | h | h | h | h | h <;> rw [h] <;> dsimp only
  · rw [(sort3_perm_eq (x + 1) y z).1, (sort3_perm_eq x (y + 1) z).1, (sort3_perm_eq x y (z + 1)).1]; ring
  · rw [(sort3_perm_eq (x + 1) y z).2.1, (sort3_perm_eq x (y + 1) z).2.1, (sort3_perm_eq x y (z + 1)).2.1]; ring
  · rw [(sort3_perm_eq (x + 1) y z).2.2.1, (sort3_perm_eq x (y + 1) z).2.2.1, (sort3_perm_eq x y (z + 1)).2.2.1]; ring
  · rw [(sort3_perm_eq (x + 1) y z).2.2.2.1, (sort3_perm_eq x (y + 1) z).2.2.2.1, (sort3_perm_eq x y (z + 1)).2.2.2.1]; ring
  · rw [(sort3_perm_eq (x + 1) y z).2.2.2.2, (sort3_perm_eq x (y + 1) z).2.2.2.2, (sort3_perm_eq x y (z + 1)).2.2.2.2]; ring

/-- Phase 2: exact polynomial step of `6 P_{(1,1,1)}` directly on sorted `(A_3, O_3)` pairs (≤ 64 entries). -/
def stepW111 (l : List (Orb72 × ℤ)) : List (Orb72 × ℤ) :=
  assocPrune (l.foldl (fun acc kv =>
    let ((a0, a1, a2), (b0, b1, b2)) := kv.1
    let v := kv.2
    let acc := assocAdd (sort3 (a0 + 1) a1 a2, (b0, b1, b2)) v acc
    let acc := assocAdd (sort3 a0 (a1 + 1) a2, (b0, b1, b2)) v acc
    let acc := assocAdd (sort3 a0 a1 (a2 + 1), (b0, b1, b2)) v acc
    let acc := assocAdd ((a0, a1, a2), sort3 (b0 + 1) b1 b2) (-v) acc
    let acc := assocAdd ((a0, a1, a2), sort3 b0 (b1 + 1) b2) (-v) acc
    assocAdd ((a0, a1, a2), sort3 b0 b1 (b2 + 1)) (-v) acc) [])

def phase2 : ℕ → List (Orb72 × ℤ) → List (Orb72 × ℤ)
  | 0, l => l
  | r + 1, l => stepW111 (phase2 r l)

lemma evalAssoc_stepW111 (l : List (Orb72 × ℤ)) (G : Orb72 → ℂ) :
    evalAssoc (stepW111 l) G =
      evalAssoc l (fun o =>
        G (sort3 (o.1.1 + 1) o.1.2.1 o.1.2.2, o.2) +
        G (sort3 o.1.1 (o.1.2.1 + 1) o.1.2.2, o.2) +
        G (sort3 o.1.1 o.1.2.1 (o.1.2.2 + 1), o.2) -
        G (o.1, sort3 (o.2.1 + 1) o.2.2.1 o.2.2.2) -
        G (o.1, sort3 o.2.1 (o.2.2.1 + 1) o.2.2.2) -
        G (o.1, sort3 o.2.1 o.2.2.1 (o.2.2.2 + 1))) := by
  unfold stepW111
  rw [evalAssoc_assocPrune]
  suffices ∀ acc : List (Orb72 × ℤ),
      evalAssoc (l.foldl (fun acc kv =>
        let ((a0, a1, a2), (b0, b1, b2)) := kv.1
        let v := kv.2
        let acc := assocAdd (sort3 (a0 + 1) a1 a2, (b0, b1, b2)) v acc
        let acc := assocAdd (sort3 a0 (a1 + 1) a2, (b0, b1, b2)) v acc
        let acc := assocAdd (sort3 a0 a1 (a2 + 1), (b0, b1, b2)) v acc
        let acc := assocAdd ((a0, a1, a2), sort3 (b0 + 1) b1 b2) (-v) acc
        let acc := assocAdd ((a0, a1, a2), sort3 b0 (b1 + 1) b2) (-v) acc
        assocAdd ((a0, a1, a2), sort3 b0 b1 (b2 + 1)) (-v) acc) acc) G =
      evalAssoc acc G +
        evalAssoc l (fun o =>
          G (sort3 (o.1.1 + 1) o.1.2.1 o.1.2.2, o.2) +
          G (sort3 o.1.1 (o.1.2.1 + 1) o.1.2.2, o.2) +
          G (sort3 o.1.1 o.1.2.1 (o.1.2.2 + 1), o.2) -
          G (o.1, sort3 (o.2.1 + 1) o.2.2.1 o.2.2.2) -
          G (o.1, sort3 o.2.1 (o.2.2.1 + 1) o.2.2.2) -
          G (o.1, sort3 o.2.1 o.2.2.1 (o.2.2.2 + 1))) by
    simpa [evalAssoc] using this []
  induction l with
  | nil => intro acc; simp [evalAssoc]
  | cons kv tl ih =>
    intro acc
    rcases kv with ⟨⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩, v⟩
    simp only [List.foldl_cons]
    rw [ih, evalAssoc_assocAdd, evalAssoc_assocAdd, evalAssoc_assocAdd,
      evalAssoc_assocAdd, evalAssoc_assocAdd, evalAssoc_assocAdd]
    simp only [evalAssoc, List.map_cons, List.sum_cons, Int.cast_neg]
    ring

lemma evalAssoc_sum {α β : Type*} [Fintype β] (l : List (α × ℤ)) (f : α → β → ℂ) :
    evalAssoc l (fun a => ∑ b : β, f a b) = ∑ b : β, evalAssoc l (fun a => f a b) := by
  induction l with
  | nil => simp [evalAssoc]
  | cons kv tl ih =>
    simp only [evalAssoc, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]

lemma evalAssoc_phase2 (r : ℕ) (l : List (Orb72 × ℤ)) (G : Orb72 → ℂ) :
    ∑ π : Fin r → S3,
      (∏ j : Fin r, (sixP111 (π j) : ℂ)) *
        evalAssoc l (fun o =>
          G (sort3 (o.1.1 + multVec π s3_e) (o.1.2.1 + multVec π s3_c) (o.1.2.2 + multVec π s3_c2),
             sort3 (o.2.1 + multVec π s3_t01) (o.2.2.1 + multVec π s3_t02) (o.2.2.2 + multVec π s3_t12))) =
    evalAssoc (phase2 r (l.map fun kv =>
      ((sort3 kv.1.1.1 kv.1.1.2.1 kv.1.1.2.2, sort3 kv.1.2.1 kv.1.2.2.1 kv.1.2.2.2), kv.2))) G := by
  induction r generalizing G with
  | zero =>
    simp [phase2, evalAssoc, multVec, List.map_map, Function.comp_def]
  | succ r ih =>
    simp only [phase2, evalAssoc_stepW111]
    rw [← ih]
    let e : (Fin (r + 1) → S3) ≃ (Fin r → S3) × S3 :=
      { toFun := fun π => (fun j => π j.castSucc, π (Fin.last r))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun π => by ext j; exact Fin.lastCases (by simp) (fun i => by simp) j
        right_inv := fun p => by rcases p with ⟨π', q⟩; ext j <;> simp }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro π' _
    have h6 : ∀ p : S3, (sixP111 p : ℂ) =
        if p = s3_e then 1 else if p = s3_c then 1 else if p = s3_c2 then 1 else -1 := by
      intro p
      have : sixP111 p = if p = s3_e then 1 else if p = s3_c then 1 else if p = s3_c2 then 1 else -1 := by
        revert p; decide
      rw [this]; split_ifs <;> norm_num
    have hterm : ∀ p : S3,
        (∏ j : Fin (r + 1), (sixP111 (e.symm (π', p) j) : ℂ)) *
          evalAssoc l (fun o =>
            G (sort3 (o.1.1 + multVec (e.symm (π', p)) s3_e)
                     (o.1.2.1 + multVec (e.symm (π', p)) s3_c)
                     (o.1.2.2 + multVec (e.symm (π', p)) s3_c2),
               sort3 (o.2.1 + multVec (e.symm (π', p)) s3_t01)
                     (o.2.2.1 + multVec (e.symm (π', p)) s3_t02)
                     (o.2.2.2 + multVec (e.symm (π', p)) s3_t12))) =
        (∏ j : Fin r, (sixP111 (π' j) : ℂ)) *
          evalAssoc l (fun o => (sixP111 p : ℂ) *
            G (sort3 (o.1.1 + (multVec π' s3_e + if p = s3_e then 1 else 0))
                     (o.1.2.1 + (multVec π' s3_c + if p = s3_c then 1 else 0))
                     (o.1.2.2 + (multVec π' s3_c2 + if p = s3_c2 then 1 else 0)),
               sort3 (o.2.1 + (multVec π' s3_t01 + if p = s3_t01 then 1 else 0))
                     (o.2.2.1 + (multVec π' s3_t02 + if p = s3_t02 then 1 else 0))
                     (o.2.2.2 + (multVec π' s3_t12 + if p = s3_t12 then 1 else 0)))) := by
      intro p
      rw [Fin.prod_univ_castSucc]
      have he := multVec_snoc (e.symm (π', p)) s3_e
      have hc := multVec_snoc (e.symm (π', p)) s3_c
      have hc2 := multVec_snoc (e.symm (π', p)) s3_c2
      have ht01 := multVec_snoc (e.symm (π', p)) s3_t01
      have ht02 := multVec_snoc (e.symm (π', p)) s3_t02
      have ht12 := multVec_snoc (e.symm (π', p)) s3_t12
      simp only [e, Equiv.coe_fn_symm_mk, Fin.snoc_castSucc, Fin.snoc_last] at he hc hc2 ht01 ht02 ht12 ⊢
      rw [he, hc, hc2, ht01, ht02, ht12]
      have hmul_eval : ∀ (l' : List (Orb72 × ℤ)) (c : ℂ) (f : Orb72 → ℂ),
          evalAssoc l' (fun o => c * f o) = c * evalAssoc l' f := by
        intro l' c f; induction l' with
        | nil => simp [evalAssoc]
        | cons kv tl ihl => simp only [evalAssoc, List.map_cons, List.sum_cons] at ihl ⊢; rw [ihl]; ring
      rw [hmul_eval]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← evalAssoc_sum]
    apply congrArg ((∏ j : Fin r, (sixP111 (π' j) : ℂ)) * ·)
    congr 1; funext o
    rw [s3_univ_eq]
    simp only [Finset.sum_insert s3_disj.1, Finset.sum_insert s3_disj.2.1,
      Finset.sum_insert s3_disj.2.2.1, Finset.sum_insert s3_disj.2.2.2.1,
      Finset.sum_insert s3_disj.2.2.2.2, Finset.sum_singleton, h6]
    simp only [s3_all_ne, s3_all_ne.1.symm, s3_all_ne.2.1.symm, s3_all_ne.2.2.1.symm,
      s3_all_ne.2.2.2.1.symm, s3_all_ne.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.2.2.2.2.2.2.1.symm, s3_all_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm,
      s3_all_ne.2.2.2.2.2.2.2.2.2.2.2.2.2.2.symm,
      ↓reduceIte, add_zero, one_mul, neg_mul, ← add_assoc]
    have hA := sum_inc_sort3
      (fun a => G (a, sort3 (o.2.1 + multVec π' s3_t01) (o.2.2.1 + multVec π' s3_t02) (o.2.2.2 + multVec π' s3_t12)))
      (o.1.1 + multVec π' s3_e) (o.1.2.1 + multVec π' s3_c) (o.1.2.2 + multVec π' s3_c2)
    have hB := sum_inc_sort3
      (fun b => G (sort3 (o.1.1 + multVec π' s3_e) (o.1.2.1 + multVec π' s3_c) (o.1.2.2 + multVec π' s3_c2), b))
      (o.2.1 + multVec π' s3_t01) (o.2.2.1 + multVec π' s3_t02) (o.2.2.2 + multVec π' s3_t12)
    dsimp only at hA hB
    linear_combination hA - hB

lemma evalAssoc_phase2_congr (r : ℕ) (l₁ l₂ : List (Orb72 × ℤ))
    (heq : ∀ F : Orb72 → ℂ, evalAssoc l₁ F = evalAssoc l₂ F) (G : Orb72 → ℂ) :
    evalAssoc (phase2 r l₁) G = evalAssoc (phase2 r l₂) G := by
  induction r generalizing G with
  | zero => exact heq G
  | succ r ih =>
    simp only [phase2, evalAssoc_stepW111]
    exact ih _

def canonPair (o : Orb72) : Orb72 :=
  if lexLe3 o.1 o.2 then o else (o.2, o.1)

/-- Exact `G_72`-orbit polynomial of `(6 P_{(1,1,1)})^{k_1} (6 P_{(2,1)})^{7 - k_1}` (≤ 37 entries!). -/
def sliceOrb7 (k1 : ℕ) : List (Orb72 × ℤ) :=
  let init : List (Orb72 × ℤ) :=
    assocPrune ((phase1 (7 - k1)).foldl (fun acc kv =>
      assocAdd (sort3 kv.1.1 kv.1.2.1 kv.1.2.2, (0, 0, 0)) kv.2 acc) [])
  let after2 := phase2 k1 init
  assocPrune (after2.foldl (fun acc kv => assocAdd (canonPair kv.1) kv.2 acc) [])

/-- Lookup coefficient of orbit `o` in an orbit-grouped association list. -/
def assocGet (l : List (Orb72 × ℤ)) (o : Orb72) : ℤ :=
  (l.filter (fun kv => kv.1 = o)).map Prod.snd |>.sum

/-- The 6 unconstrained `n = 7` `G_72`-orbits from Theorem 3. -/
def unconOrbs7 : List Orb72 :=
  [((0, 0, 0), (1, 3, 3)),
   ((0, 0, 0), (2, 2, 3)),
   ((0, 0, 1), (2, 2, 2)),
   ((0, 1, 1), (1, 2, 2)),
   ((0, 2, 2), (1, 1, 1)),
   ((1, 1, 1), (1, 1, 2))]

/-- Orbit-grouped polynomial of `6^7 * O_7` (at most `37` entries!). -/
def O7OrbPoly : List (Orb72 × ℤ) :=
  let addScaled (w : ℤ) (l : List (Orb72 × ℤ)) (acc : List (Orb72 × ℤ)) :=
    l.foldl (fun a kv => assocAdd kv.1 (w * kv.2) a) acc
  assocPrune (addScaled 312 (sliceOrb7 5)
    (addScaled 210 (sliceOrb7 4)
      (addScaled 80 (sliceOrb7 3)
        (addScaled 9 (sliceOrb7 2) []))))

/-- Contraction exponent `e = (7 - a_2 - b_2) + min(s, 7 - s)` of a fixed `n = 7` orbit `o`. -/
def contractionExp7 (o : Orb72) : ℕ :=
  let (a, b) := o
  let s := a.1 + a.2.1 + b.2.2
  (7 - a.2.2 - b.2.2) + min s (7 - s)

/-- Sum of `O7OrbPoly` coefficients over fixed orbits with contraction exponent `ex`. -/
def O7ExpCoeff (ex : ℕ) : ℤ :=
  (O7OrbPoly.filter (fun kv => !isUnconstrainedOrbit 7 kv.1 && contractionExp7 kv.1 = ex)).map Prod.snd |>.sum

def checkO7OrbPoly (p : List (Orb72 × ℤ)) : Bool :=
  let expCoeff (ex : ℕ) : ℤ :=
    (p.filter (fun kv => !isUnconstrainedOrbit 7 kv.1 && contractionExp7 kv.1 = ex)).map Prod.snd |>.sum
  p.all (fun kv => !isUnconstrainedOrbit 7 kv.1 || kv.2 == 0) &&
  p.all (fun kv => isUnconstrainedOrbit 7 kv.1 || decide (contractionExp7 kv.1 ≤ 6)) &&
  p.all (fun kv =>
    decide (kv.1.1.1 + kv.1.1.2.1 + kv.1.1.2.2 + kv.1.2.1 + kv.1.2.2.1 + kv.1.2.2.2 = 7) &&
    decide (kv.1.1.1 ≤ kv.1.1.2.1) && decide (kv.1.1.2.1 ≤ kv.1.1.2.2) &&
    decide (kv.1.2.1 ≤ kv.1.2.2.1) && decide (kv.1.2.2.1 ≤ kv.1.2.2.2) &&
    lexLe3 kv.1.1 kv.1.2) &&
  (expCoeff 0 == 49248) &&
  (expCoeff 1 == -492480) &&
  (expCoeff 2 == 2065824) &&
  (expCoeff 3 == -4613760) &&
  (expCoeff 4 == 5725728) &&
  (expCoeff 5 == -3706560) &&
  (expCoeff 6 == 972000)

set_option maxRecDepth 2048 in
private lemma checkO7OrbPoly_true : checkO7OrbPoly O7OrbPoly = true := by decide

private lemma O7OrbPoly_sum7_ord7 :
    (∀ kv ∈ O7OrbPoly,
      kv.1.1.1 + kv.1.1.2.1 + kv.1.1.2.2 + kv.1.2.1 + kv.1.2.2.1 + kv.1.2.2.2 = 7) ∧
    (∀ kv ∈ O7OrbPoly,
      kv.1.1.1 ≤ kv.1.1.2.1 ∧ kv.1.1.2.1 ≤ kv.1.1.2.2 ∧
      kv.1.2.1 ≤ kv.1.2.2.1 ∧ kv.1.2.2.1 ≤ kv.1.2.2.2 ∧
      lexLe3 kv.1.1 kv.1.2 = true) := by
  have h := checkO7OrbPoly_true
  unfold checkO7OrbPoly at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hall := h.1.1.1.1.1.1.1.2
  constructor
  · intro kv hkv; exact (hall kv hkv).1.1.1.1.1
  · intro kv hkv; exact ⟨(hall kv hkv).1.1.1.1.2, (hall kv hkv).1.1.1.2, (hall kv hkv).1.1.2,
      (hall kv hkv).1.2, (hall kv hkv).2⟩

/-- **Theorem 4, Part 1 & Exact Expansion Coefficients**:
- `C(12, 5) = 792`.
- Every unconstrained orbit in `O7OrbPoly` has coefficient `0`.
- The exponent-grouped coefficients of `6^7 Tr(O_7 ρ^{⊗ 3})` are
  `[49248, -492480, 2065824, -4613760, 5725728, -3706560, 972000]`. -/
theorem O7_exact_expansion_check :
    Nat.choose 12 5 = 792 ∧
    (∀ kv ∈ O7OrbPoly, isUnconstrainedOrbit 7 kv.1 = true → kv.2 = 0) ∧
    (∀ kv ∈ O7OrbPoly, isUnconstrainedOrbit 7 kv.1 = false → contractionExp7 kv.1 ≤ 6) ∧
    O7ExpCoeff 0 = 49248 ∧
    O7ExpCoeff 1 = -492480 ∧
    O7ExpCoeff 2 = 2065824 ∧
    O7ExpCoeff 3 = -4613760 ∧
    O7ExpCoeff 4 = 5725728 ∧
    O7ExpCoeff 5 = -3706560 ∧
    O7ExpCoeff 6 = 972000 := by
  have h := checkO7OrbPoly_true
  unfold checkO7OrbPoly at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨by decide, ?_, ?_, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
    h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · intro kv hkv hu
    rcases h.1.1.1.1.1.1.1.1.1 kv hkv with hf | hz
    · rw [hu] at hf; cases hf
    · exact hz
  · intro kv hkv hf
    rcases h.1.1.1.1.1.1.1.1.2 kv hkv with hu | hle
    · rw [hf] at hu; cases hu
    · exact hle

/-- Algebraic factorization of Eq. (20). -/
theorem O7_rational_formula (d : ℂ) (hd : d ≠ 0) :
    ((49248 : ℂ) + (-492480 : ℂ) * d⁻¹ + (2065824 : ℂ) * (d ^ 2)⁻¹ +
     (-4613760 : ℂ) * (d ^ 3)⁻¹ + (5725728 : ℂ) * (d ^ 4)⁻¹ +
     (-3706560 : ℂ) * (d ^ 5)⁻¹ + (972000 : ℂ) * (d ^ 6)⁻¹) / (6 ^ 7 : ℂ) =
    (d - 1) ^ 2 * (19 * d ^ 4 - 152 * d ^ 3 + 474 * d ^ 2 - 680 * d + 375) / (108 * d ^ 6) := by
  field_simp [hd]
  ring

/-- Evaluation of Eq. (20) at `d = 2` gives `-1 / 6912 < 0` (and `+4 / 2187` at `d = 3`). -/
theorem O7_eval_d2_d3 :
    ((2 - 1 : ℚ) ^ 2 * (19 * 2 ^ 4 - 152 * 2 ^ 3 + 474 * 2 ^ 2 - 680 * 2 + 375) / (108 * 2 ^ 6) = -1 / 6912) ∧
    ((3 - 1 : ℚ) ^ 2 * (19 * 3 ^ 4 - 152 * 3 ^ 3 + 474 * 3 ^ 2 - 680 * 3 + 375) / (108 * 3 ^ 6) = 4 / 2187) := by
  norm_num

/-! ### Part 4: Uniqueness in the `k_0 = 0` Central-Projector Slice -/

def sliceUnconMat (r k1 : Fin 6) : ℤ :=
  assocGet (sliceOrb7 k1.val) (unconOrbs7.getD r.val ((0,0,0),(0,0,0)))

def ray1 : Fin 6 → ℤ := ![0, 0, 9, 80, 210, 312]
def ray2 : Fin 6 → ℤ := ![39, 364, 1344, 2240, 2240, 0]

def sliceUnconMatTable : Fin 6 → Fin 6 → ℤ :=
  ![![322560, -65280,   7680,    576,  -192,  -240],
    ![     0,  23040, -11520,   2592,   576,  -720],
    ![     0, -69120,  34560,  -7776, -1728,  2160],
    ![     0,      0, -34560,  15552,  5184, -6480],
    ![     0,      0,      0,  -5184,  5184, -2160],
    ![     0,      0,      0,      0,     0,     0]]

private def checkCol (k1 : Fin 6) : Bool :=
  let col := sliceOrb7 k1.val
  (List.finRange 6).all fun r =>
    assocGet col (unconOrbs7.getD r.val ((0,0,0),(0,0,0))) == sliceUnconMatTable r k1

private lemma sliceUnconMat_eq_table : ∀ r c : Fin 6, sliceUnconMat r c = sliceUnconMatTable r c := by
  have hall : (List.finRange 6).all checkCol = true := by decide
  intro r c
  rw [List.all_eq_true] at hall
  have hc := hall c (List.mem_finRange c)
  unfold checkCol at hc
  rw [List.all_eq_true] at hc
  have hr := hc r (List.mem_finRange r)
  simpa [sliceUnconMat] using hr

private lemma sliceOrb7_6_zero : ∀ kv ∈ sliceOrb7 6, kv.2 = 0 := by decide

set_option maxRecDepth 2048 in
private lemma sliceOrb7_7_zero : ∀ kv ∈ sliceOrb7 7, kv.2 = 0 := by decide

/-- **Theorem 4, Part 4 (Uniqueness of `O_7` in the `k_0 = 0` Slice)**. -/
theorem O7_k0_slice_uniqueness :
    (∀ kv ∈ sliceOrb7 6, kv.2 = 0) ∧
    (∀ kv ∈ sliceOrb7 7, kv.2 = 0) ∧
    (∀ r : Fin 6, ∑ c : Fin 6, sliceUnconMat r c * ray1 c = 0) ∧
    (∀ r : Fin 6, ∑ c : Fin 6, sliceUnconMat r c * ray2 c = 0) ∧
    (∀ v : Fin 6 → ℝ, (∀ r : Fin 6, ∑ c : Fin 6, (sliceUnconMat r c : ℝ) * v c = 0) →
      (∀ c : Fin 6, 0 ≤ v c) →
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ ∀ c : Fin 6, v c = α * (ray1 c : ℝ) + β * (ray2 c : ℝ)) := by
  have hk6 := sliceOrb7_6_zero
  have hk7 := sliceOrb7_7_zero
  have hker1 : ∀ r : Fin 6, ∑ c : Fin 6, sliceUnconMat r c * ray1 c = 0 := by
    intro r; simp_rw [sliceUnconMat_eq_table]; revert r; decide
  have hker2 : ∀ r : Fin 6, ∑ c : Fin 6, sliceUnconMat r c * ray2 c = 0 := by
    intro r; simp_rw [sliceUnconMat_eq_table]; revert r; decide
  have hrref1 : ∀ c : Fin 6,
      (-9 : ℤ) * sliceUnconMat 0 c + (-12) * sliceUnconMat 1 c +
      2 * sliceUnconMat 3 c + (-1) * sliceUnconMat 4 c =
      (![-2903040, 311040, 0, 0, 0, 0] : Fin 6 → ℤ) c := by
    intro c; simp_rw [sliceUnconMat_eq_table]; revert c; decide
  have hrref2 : ∀ c : Fin 6,
      (-144 : ℤ) * sliceUnconMat 0 c + (-408) * sliceUnconMat 1 c +
      65 * sliceUnconMat 3 c + (-25) * sliceUnconMat 4 c =
      (![-46448640, 0, 1347840, 0, 0, -38880] : Fin 6 → ℤ) c := by
    intro c; simp_rw [sliceUnconMat_eq_table]; revert c; decide
  have hrref3 : ∀ c : Fin 6,
      (-18 : ℤ) * sliceUnconMat 0 c + (-51) * sliceUnconMat 1 c +
      13 * sliceUnconMat 3 c + (-8) * sliceUnconMat 4 c =
      (![-5806080, 0, 0, 101088, 0, -25920] : Fin 6 → ℤ) c := by
    intro c; simp_rw [sliceUnconMat_eq_table]; revert c; decide
  have hrref4 : ∀ c : Fin 6,
      (-36 : ℤ) * sliceUnconMat 0 c + (-102) * sliceUnconMat 1 c +
      26 * sliceUnconMat 3 c + 23 * sliceUnconMat 4 c =
      (![-11612160, 0, 0, 0, 202176, -136080] : Fin 6 → ℤ) c := by
    intro c; simp_rw [sliceUnconMat_eq_table]; revert c; decide
  refine ⟨hk6, hk7, hker1, hker2, ?_⟩
  intro v hv hnn
  have hcomb : ∀ (w0 w1 w3 w4 : ℤ) (rhs : Fin 6 → ℤ),
      (∀ c : Fin 6, w0 * sliceUnconMat 0 c + w1 * sliceUnconMat 1 c +
        w3 * sliceUnconMat 3 c + w4 * sliceUnconMat 4 c = rhs c) →
      ∑ c : Fin 6, (rhs c : ℝ) * v c = 0 := by
    intro w0 w1 w3 w4 rhs h
    have h0 := hv 0; have h1 := hv 1; have h3 := hv 3; have h4 := hv 4
    calc ∑ c : Fin 6, (rhs c : ℝ) * v c
        = ∑ c : Fin 6, ((w0 : ℝ) * (sliceUnconMat 0 c : ℝ) + (w1 : ℝ) * (sliceUnconMat 1 c : ℝ) +
            (w3 : ℝ) * (sliceUnconMat 3 c : ℝ) + (w4 : ℝ) * (sliceUnconMat 4 c : ℝ)) * v c := by
          apply Finset.sum_congr rfl; intro c _; rw [← h c]; push_cast; ring
      _ = (w0 : ℝ) * (∑ c, (sliceUnconMat 0 c : ℝ) * v c) +
          (w1 : ℝ) * (∑ c, (sliceUnconMat 1 c : ℝ) * v c) +
          (w3 : ℝ) * (∑ c, (sliceUnconMat 3 c : ℝ) * v c) +
          (w4 : ℝ) * (∑ c, (sliceUnconMat 4 c : ℝ) * v c) := by
          simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 0 := by rw [h0, h1, h3, h4]; ring
  have heq1 := hcomb (-9) (-12) 2 (-1) _ hrref1
  have heq2 := hcomb (-144) (-408) 65 (-25) _ hrref2
  have heq3 := hcomb (-18) (-51) 13 (-8) _ hrref3
  have heq4 := hcomb (-36) (-102) 26 23 _ hrref4
  simp [Fin.sum_univ_six] at heq1 heq2 heq3 heq4
  refine ⟨v 5 / 312, v 0 / 39, div_nonneg (hnn 5) (by norm_num), div_nonneg (hnn 0) (by norm_num), ?_⟩
  intro c
  fin_cases c <;> simp [ray1, ray2] <;> linarith

/-! ### End-to-End Operator Expectation Formula Eq. (20) and Non-Existence of `AME(7, 2)` -/

noncomputable def sliceMonomialExp {d : ℕ} (k1 : ℕ) (ψ : (Fin 7 → Fin d) → ℂ) : ℂ :=
  ((Nat.factorial 7 : ℂ))⁻¹ *
    ∑ σ : Equiv.Perm (Fin 7),
      tensorExpectation (fun j p => if (σ j).val < k1 then (P111Q p : ℂ) else (P21Q p : ℂ)) ψ

noncomputable def O7Expectation {d : ℕ} (ψ : (Fin 7 → Fin d) → ℂ) : ℂ :=
  9 * sliceMonomialExp 2 ψ + 80 * sliceMonomialExp 3 ψ +
  210 * sliceMonomialExp 4 ψ + 312 * sliceMonomialExp 5 ψ

theorem O7Expectation_nonneg {d : ℕ} (ψ : (Fin 7 → Fin d) → ℂ) :
    (O7Expectation ψ).im = 0 ∧ 0 ≤ (O7Expectation ψ).re := by
  have hmono : ∀ k1 : ℕ, (sliceMonomialExp k1 ψ).im = 0 ∧ 0 ≤ (sliceMonomialExp k1 ψ).re := by
    intro k1
    unfold sliceMonomialExp
    have hterm : ∀ σ : Equiv.Perm (Fin 7),
        (tensorExpectation (fun j p => if (σ j).val < k1 then (P111Q p : ℂ) else (P21Q p : ℂ)) ψ).im = 0 ∧
        0 ≤ (tensorExpectation (fun j p => if (σ j).val < k1 then (P111Q p : ℂ) else (P21Q p : ℂ)) ψ).re := by
      intro σ
      apply tensorExpectation_nonneg
      · intro j p
        split_ifs
        · have h := s3_central_projectors_spec.2.1 p
          unfold s3Conv at h
          exact_mod_cast h
        · have h := s3_central_projectors_spec.2.2.1 p
          unfold s3Conv at h
          exact_mod_cast h
      · intro j p
        split_ifs
        · have h := (s3_central_projectors_spec.2.2.2.2.2.2.2.1 p).2.1
          simp [h]
        · have h := (s3_central_projectors_spec.2.2.2.2.2.2.2.1 p).2.2
          simp [h]
    have him : (∑ σ : Equiv.Perm (Fin 7),
        tensorExpectation (fun j p => if (σ j).val < k1 then (P111Q p : ℂ) else (P21Q p : ℂ)) ψ).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero (fun σ _ => (hterm σ).1)
    have hre : 0 ≤ (∑ σ : Equiv.Perm (Fin 7),
        tensorExpectation (fun j p => if (σ j).val < k1 then (P111Q p : ℂ) else (P21Q p : ℂ)) ψ).re := by
      rw [Complex.re_sum]
      exact Finset.sum_nonneg (fun σ _ => (hterm σ).2)
    have hfac_im : (((Nat.factorial 7 : ℂ))⁻¹).im = 0 := by simp
    have hfac_re : 0 ≤ (((Nat.factorial 7 : ℂ))⁻¹).re := by simp
    constructor
    · rw [Complex.mul_im, hfac_im, him]; ring
    · rw [Complex.mul_re, hfac_im, him]; nlinarith
  unfold O7Expectation
  have h2 := hmono 2; have h3 := hmono 3; have h4 := hmono 4; have h5 := hmono 5
  constructor
  · simp [h2.1, h3.1, h4.1, h5.1]
  · simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      h2.1, h3.1, h4.1, h5.1, mul_zero, sub_zero]
    linarith [h2.2, h3.2, h4.2, h5.2]

noncomputable def avgTrace7 {d : ℕ} (ψ : (Fin 7 → Fin d) → ℂ) (π : Fin 7 → S3) : ℂ :=
  ((Nat.factorial 7 : ℂ) * 2)⁻¹ *
    ∑ σ : Equiv.Perm (Fin 7),
      (threeCopyTrace (fun x => ψ (x ∘ σ)) π + threeCopyTrace (fun x => star (ψ (x ∘ σ))) π)

lemma avgTrace7_party_perm {d : ℕ} (ψ : (Fin 7 → Fin d) → ℂ) (π : Fin 7 → S3)
    (τ : Equiv.Perm (Fin 7)) :
    avgTrace7 ψ (π ∘ τ) = avgTrace7 ψ π := by
  unfold avgTrace7
  apply congrArg (((Nat.factorial 7 : ℂ) * 2)⁻¹ * ·)
  have hterm : ∀ σ : Equiv.Perm (Fin 7),
      threeCopyTrace (fun x => ψ (x ∘ σ)) (π ∘ τ) +
      threeCopyTrace (fun x => star (ψ (x ∘ σ))) (π ∘ τ) =
      threeCopyTrace (fun x => ψ (x ∘ ⇑(τ * σ))) π +
      threeCopyTrace (fun x => star (ψ (x ∘ ⇑(τ * σ)))) π := by
    intro σ
    have h1 := threeCopyTrace_party_perm (fun x => ψ (x ∘ ⇑(τ * σ))) π τ.symm
    have h2 := threeCopyTrace_party_perm (fun x => star (ψ (x ∘ ⇑(τ * σ)))) π τ.symm
    have heq1 : (fun x : Fin 7 → Fin d => ψ ((x ∘ ⇑τ.symm) ∘ ⇑(τ * σ))) = (fun x => ψ (x ∘ ⇑σ)) := by
      funext x; apply congrArg ψ; funext j; simp
    have heq2 : (fun x : Fin 7 → Fin d => star (ψ ((x ∘ ⇑τ.symm) ∘ ⇑(τ * σ)))) = (fun x => star (ψ (x ∘ ⇑σ))) := by
      funext x; apply congrArg star; apply congrArg ψ; funext j; simp
    rw [heq1, Equiv.symm_symm] at h1; rw [heq2, Equiv.symm_symm] at h2
    rw [h1, h2]
  simp_rw [hterm]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ => threeCopyTrace (fun x => ψ (x ∘ σ)) π + threeCopyTrace (fun x => star (ψ (x ∘ σ))) π)

lemma avgTrace7_g72_inv {d : ℕ} (ψ : (Fin 7 → Fin d) → ℂ) (π : Fin 7 → S3)
    (α : Equiv.Perm S3) (hα : α ∈ G72Set) :
    avgTrace7 ψ (α ∘ π) = avgTrace7 ψ π := by
  have h36 : ∀ (gh : S3 × S3) (π' : Fin 7 → S3), avgTrace7 ψ (g36Perm gh ∘ π') = avgTrace7 ψ π' := by
    intro gh π'
    unfold avgTrace7
    apply congrArg (((Nat.factorial 7 : ℂ) * 2)⁻¹ * ·)
    apply Finset.sum_congr rfl; intro σ _
    have h1 := threeCopyTrace_g36_inv (fun x => ψ (x ∘ σ)) π' gh.1 gh.2
    have h2 := threeCopyTrace_g36_inv (fun x => star (ψ (x ∘ σ))) π' gh.1 gh.2
    exact congrArg₂ (· + ·) h1 h2
  have hinv : avgTrace7 ψ (invPerm ∘ π) = avgTrace7 ψ π := by
    unfold avgTrace7
    apply congrArg (((Nat.factorial 7 : ℂ) * 2)⁻¹ * ·)
    apply Finset.sum_congr rfl; intro σ _
    have h1 := (threeCopyTrace_conj (fun x => ψ (x ∘ σ)) π).symm
    have h2 : threeCopyTrace (fun x => star (ψ (x ∘ σ))) (fun j => (π j)⁻¹) =
        threeCopyTrace (fun x => ψ (x ∘ σ)) π := by
      rw [← threeCopyTrace_conj]; simp
    change threeCopyTrace (fun x => ψ (x ∘ σ)) (fun j => (π j)⁻¹) +
      threeCopyTrace (fun x => star (ψ (x ∘ σ))) (fun j => (π j)⁻¹) = _
    rw [h1, h2, add_comm]
  unfold G72Set G36Set at hα
  rcases Finset.mem_union.mp hα with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨gh, _, rfl⟩; exact h36 gh π
  · rcases Finset.mem_image.mp h2 with ⟨τ, hτ, rfl⟩
    rcases Finset.mem_image.mp hτ with ⟨gh, _, rfl⟩
    change avgTrace7 ψ (g36Perm gh ∘ (invPerm ∘ π)) = _
    rw [h36 gh (invPerm ∘ π), hinv]

def permsA3 : List (S3 × S3 × S3) :=
  [(s3_e, s3_c, s3_c2), (s3_e, s3_c2, s3_c), (s3_c, s3_e, s3_c2),
   (s3_c, s3_c2, s3_e), (s3_c2, s3_e, s3_c), (s3_c2, s3_c, s3_e)]

def permsO3 : List (S3 × S3 × S3) :=
  [(s3_t01, s3_t02, s3_t12), (s3_t01, s3_t12, s3_t02), (s3_t02, s3_t01, s3_t12),
   (s3_t02, s3_t12, s3_t01), (s3_t12, s3_t01, s3_t02), (s3_t12, s3_t02, s3_t01)]

/-- Direct action formula `g * (if b then x⁻¹ else x) * h⁻¹` (avoids `Equiv.Perm S3` in `decide`). -/
def actG72 (g h : S3) (b : Bool) (x : S3) : S3 :=
  g * (if b then x⁻¹ else x) * h⁻¹

lemma actG72_eq (g h : S3) (b : Bool) (x : S3) :
    actG72 g h b x = (if b then g36Perm (g, h) * invPerm else g36Perm (g, h)) x := by
  cases b <;> rfl

private lemma hrealize1_aux : ∀ p ∈ permsA3, ∀ q ∈ permsO3,
    ∃ h ∈ s3List, ∃ b : Bool,
      actG72 (p.1 * h) h b s3_e = p.1 ∧ actG72 (p.1 * h) h b s3_c = p.2.1 ∧
      actG72 (p.1 * h) h b s3_c2 = p.2.2 ∧ actG72 (p.1 * h) h b s3_t01 = q.1 ∧
      actG72 (p.1 * h) h b s3_t02 = q.2.1 ∧ actG72 (p.1 * h) h b s3_t12 = q.2.2 := by
  decide

private lemma mem_s3List_aux (x : S3) : x ∈ s3List := by revert x; decide

set_option maxRecDepth 2048 in
private lemma mul_t01_mem_permsA3 : ∀ p ∈ permsO3,
    (s3_t01 * p.1, s3_t01 * p.2.1, s3_t01 * p.2.2) ∈ permsA3 := by decide

set_option maxRecDepth 2048 in
private lemma mul_t01_mem_permsO3 : ∀ q ∈ permsA3,
    (s3_t01 * q.1, s3_t01 * q.2.1, s3_t01 * q.2.2) ∈ permsO3 := by decide

private lemma sort3_eq_perm (x y z : ℕ) :
    sort3 x y z = (x, y, z) ∨ sort3 x y z = (x, z, y) ∨
    sort3 x y z = (y, x, z) ∨ sort3 x y z = (y, z, x) ∨
    sort3 x y z = (z, x, y) ∨ sort3 x y z = (z, y, x) := by
  unfold sort3
  rcases le_total x y with hxy | hyx <;> rcases le_total y z with hyz | hzy <;>
    rcases le_total x z with hxz | hzx
  · exact Or.inl (by ext <;> dsimp only <;> omega)
  · exact Or.inl (by ext <;> dsimp only <;> omega)
  · exact Or.inr (Or.inl (by ext <;> dsimp only <;> omega))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> dsimp only <;> omega)))))
  · exact Or.inr (Or.inr (Or.inl (by ext <;> dsimp only <;> omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by ext <;> dsimp only <;> omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> dsimp only <;> omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by ext <;> dsimp only <;> omega)))))

private lemma hsort_aux : ∀ x1 y1 z1 x2 y2 z2 : ℕ, sort3 x1 y1 z1 = sort3 x2 y2 z2 →
    (x2 = x1 ∧ y2 = y1 ∧ z2 = z1) ∨ (x2 = x1 ∧ y2 = z1 ∧ z2 = y1) ∨
    (x2 = y1 ∧ y2 = x1 ∧ z2 = z1) ∨ (x2 = y1 ∧ y2 = z1 ∧ z2 = x1) ∨
    (x2 = z1 ∧ y2 = x1 ∧ z2 = y1) ∨ (x2 = z1 ∧ y2 = y1 ∧ z2 = x1) := by
  intro x1 y1 z1 x2 y2 z2 hs
  have h1 := sort3_eq_perm x1 y1 z1
  have h2 := sort3_eq_perm x2 y2 z2
  rw [hs] at h1
  rcases h1 with h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h2 with h2 | h2 | h2 | h2 | h2 | h2 <;>
    (have heq := h1.symm.trans h2; simp only [Prod.mk.injEq] at heq;
     rcases heq with ⟨rfl, rfl, rfl⟩; simp)

lemma exists_g72_of_canonG72_eq (c₁ c₂ : S3 → ℕ) (h : canonG72 c₁ = canonG72 c₂) :
    ∃ α ∈ G72Set, c₂ = c₁ ∘ α := by
  have hsort := hsort_aux
  have hrealize1 := hrealize1_aux
  have hrealize1' : ∀ p ∈ permsA3, ∀ q ∈ permsO3,
      ∃ g ∈ s3List, ∃ h ∈ s3List, ∃ b : Bool,
        actG72 g h b s3_e = p.1 ∧ actG72 g h b s3_c = p.2.1 ∧ actG72 g h b s3_c2 = p.2.2 ∧
        actG72 g h b s3_t01 = q.1 ∧ actG72 g h b s3_t02 = q.2.1 ∧ actG72 g h b s3_t12 = q.2.2 := by
    intro p hp q hq
    obtain ⟨h, hh, b, h0, h1, h2, h3, h4, h5⟩ := hrealize1 p hp q hq
    exact ⟨p.1 * h, mem_s3List_aux _, h, hh, b, h0, h1, h2, h3, h4, h5⟩
  have hrealize2 : ∀ p ∈ permsO3, ∀ q ∈ permsA3,
      ∃ g ∈ s3List, ∃ h ∈ s3List, ∃ b : Bool,
        actG72 g h b s3_e = p.1 ∧ actG72 g h b s3_c = p.2.1 ∧ actG72 g h b s3_c2 = p.2.2 ∧
        actG72 g h b s3_t01 = q.1 ∧ actG72 g h b s3_t02 = q.2.1 ∧ actG72 g h b s3_t12 = q.2.2 := by
    intro p hp q hq
    obtain ⟨g, _, h, hh, b, h0, h1, h2, h3, h4, h5⟩ :=
      hrealize1' _ (mul_t01_mem_permsA3 p hp) _ (mul_t01_mem_permsO3 q hq)
    have ht01_sq : s3_t01 * s3_t01 = (1 : S3) := by decide
    have hact_mul : ∀ x : S3, actG72 (s3_t01 * g) h b x = s3_t01 * actG72 g h b x := by
      intro x; simp [actG72, mul_assoc]
    refine ⟨s3_t01 * g, mem_s3List_aux _, h, hh, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hact_mul, h0, ← mul_assoc, ht01_sq, one_mul]
    · rw [hact_mul, h1, ← mul_assoc, ht01_sq, one_mul]
    · rw [hact_mul, h2, ← mul_assoc, ht01_sq, one_mul]
    · rw [hact_mul, h3, ← mul_assoc, ht01_sq, one_mul]
    · rw [hact_mul, h4, ← mul_assoc, ht01_sq, one_mul]
    · rw [hact_mul, h5, ← mul_assoc, ht01_sq, one_mul]
  have hmem72 : ∀ (g h : S3) (b : Bool),
      (if b then g36Perm (g, h) * invPerm else g36Perm (g, h)) ∈ G72Set := by
    intro g h b
    cases b <;> unfold G72Set G36Set
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hmatch : ∀ (p q : S3 × S3 × S3),
      (∃ g ∈ s3List, ∃ h ∈ s3List, ∃ b : Bool,
        actG72 g h b s3_e = p.1 ∧ actG72 g h b s3_c = p.2.1 ∧ actG72 g h b s3_c2 = p.2.2 ∧
        actG72 g h b s3_t01 = q.1 ∧ actG72 g h b s3_t02 = q.2.1 ∧ actG72 g h b s3_t12 = q.2.2) →
      c₂ s3_e = c₁ p.1 ∧ c₂ s3_c = c₁ p.2.1 ∧ c₂ s3_c2 = c₁ p.2.2 ∧
      c₂ s3_t01 = c₁ q.1 ∧ c₂ s3_t02 = c₁ q.2.1 ∧ c₂ s3_t12 = c₁ q.2.2 →
      ∃ α ∈ G72Set, c₂ = c₁ ∘ α := by
    intro p q ⟨g, _, h, _, b, h0, h1, h2, h3, h4, h5⟩ hvals
    refine ⟨if b then g36Perm (g, h) * invPerm else g36Perm (g, h), hmem72 g h b, ?_⟩
    ext x
    have hx : x = s3_e ∨ x = s3_c ∨ x = s3_c2 ∨ x = s3_t01 ∨ x = s3_t02 ∨ x = s3_t12 := by
      revert x; decide
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Function.comp_apply, ← actG72_eq, h0, h1, h2, h3, h4, h5, hvals]
  have hpair : (evenTriple c₁ = evenTriple c₂ ∧ oddTriple c₁ = oddTriple c₂) ∨
      (evenTriple c₁ = oddTriple c₂ ∧ oddTriple c₁ = evenTriple c₂) := by
    unfold canonG72 at h
    dsimp only at h
    split_ifs at h with h1 h2 h2
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact Or.inr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
    · exact Or.inl ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
  rcases hpair with ⟨hE, hO⟩ | ⟨hEO, hOE⟩
  · have hA : ∃ p ∈ permsA3, c₂ s3_e = c₁ p.1 ∧ c₂ s3_c = c₁ p.2.1 ∧ c₂ s3_c2 = c₁ p.2.2 := by
      rcases hsort _ _ _ _ _ _ hE with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨(s3_e, s3_c, s3_c2), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_e, s3_c2, s3_c), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c, s3_e, s3_c2), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c, s3_c2, s3_e), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c2, s3_e, s3_c), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c2, s3_c, s3_e), by simp [permsA3], h0, h1, h2⟩
    have hB : ∃ q ∈ permsO3, c₂ s3_t01 = c₁ q.1 ∧ c₂ s3_t02 = c₁ q.2.1 ∧ c₂ s3_t12 = c₁ q.2.2 := by
      rcases hsort _ _ _ _ _ _ hO with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨(s3_t01, s3_t02, s3_t12), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t01, s3_t12, s3_t02), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t02, s3_t01, s3_t12), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t02, s3_t12, s3_t01), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t12, s3_t01, s3_t02), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t12, s3_t02, s3_t01), by simp [permsO3], h0, h1, h2⟩
    obtain ⟨p, hp, h0, h1, h2⟩ := hA
    obtain ⟨q, hq, h3, h4, h5⟩ := hB
    exact hmatch p q (hrealize1' p hp q hq) ⟨h0, h1, h2, h3, h4, h5⟩
  · have hA : ∃ p ∈ permsO3, c₂ s3_e = c₁ p.1 ∧ c₂ s3_c = c₁ p.2.1 ∧ c₂ s3_c2 = c₁ p.2.2 := by
      rcases hsort _ _ _ _ _ _ hOE with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨(s3_t01, s3_t02, s3_t12), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t01, s3_t12, s3_t02), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t02, s3_t01, s3_t12), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t02, s3_t12, s3_t01), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t12, s3_t01, s3_t02), by simp [permsO3], h0, h1, h2⟩
      · exact ⟨(s3_t12, s3_t02, s3_t01), by simp [permsO3], h0, h1, h2⟩
    have hB : ∃ q ∈ permsA3, c₂ s3_t01 = c₁ q.1 ∧ c₂ s3_t02 = c₁ q.2.1 ∧ c₂ s3_t12 = c₁ q.2.2 := by
      rcases hsort _ _ _ _ _ _ hEO with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact ⟨(s3_e, s3_c, s3_c2), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_e, s3_c2, s3_c), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c, s3_e, s3_c2), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c, s3_c2, s3_e), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c2, s3_e, s3_c), by simp [permsA3], h0, h1, h2⟩
      · exact ⟨(s3_c2, s3_c, s3_e), by simp [permsA3], h0, h1, h2⟩
    obtain ⟨p, hp, h0, h1, h2⟩ := hA
    obtain ⟨q, hq, h3, h4, h5⟩ := hB
    exact hmatch p q (hrealize2 p hp q hq) ⟨h0, h1, h2, h3, h4, h5⟩

lemma avgTrace7_eq_of_canon_eq {d : ℕ} (ψ : (Fin 7 → Fin d) → ℂ) (π₁ π₂ : Fin 7 → S3)
    (h : canonG72Tuple (multVecTuple π₁) = canonG72Tuple (multVecTuple π₂)) :
    avgTrace7 ψ π₁ = avgTrace7 ψ π₂ := by
  have hcan : canonG72 (multVec π₁) = canonG72 (multVec π₂) := h
  obtain ⟨α, hα, hmult⟩ := exists_g72_of_canonG72_eq (multVec π₁) (multVec π₂) hcan
  let π₁' : Fin 7 → S3 := α.symm ∘ π₁
  have hmult' : ∀ p : S3, multVec π₁' p = multVec π₂ p := by
    intro p
    rw [hmult]
    unfold multVec
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, π₁', Function.comp_apply]
    exact Equiv.symm_apply_eq α
  have hex_tau : ∃ τ : Equiv.Perm (Fin 7), π₁' ∘ τ = π₂ := by
    have hfib : ∀ p : S3,
        Nonempty ({j : Fin 7 // π₂ j = p} ≃ {j : Fin 7 // π₁' j = p}) := by
      intro p
      have hc : Fintype.card {j : Fin 7 // π₂ j = p} = Fintype.card {j : Fin 7 // π₁' j = p} := by
        simpa [multVec, Fintype.card_subtype] using (hmult' p).symm
      exact ⟨Fintype.equivOfCardEq hc⟩
    let e : ∀ p : S3, {j : Fin 7 // π₂ j = p} ≃ {j : Fin 7 // π₁' j = p} :=
      fun p => Classical.choice (hfib p)
    let τ_fun : Fin 7 → Fin 7 := fun j => (e (π₂ j) ⟨j, rfl⟩).1
    let τ_inv : Fin 7 → Fin 7 := fun j => ((e (π₁' j)).symm ⟨j, rfl⟩).1
    have hleft : Function.LeftInverse τ_inv τ_fun := by
      intro j
      have hmem : π₁' (τ_fun j) = π₂ j := (e (π₂ j) ⟨j, rfl⟩).2
      dsimp only [τ_inv, τ_fun]
      have : ∀ (p q : S3) (hpq : p = q) (x : {k : Fin 7 // π₁' k = p}),
          ((e q).symm ⟨x.1, hpq ▸ x.2⟩).1 = ((e p).symm x).1 := by
        rintro p _ rfl x; rfl
      rw [this (π₂ j) (π₁' (e (π₂ j) ⟨j, rfl⟩).1) hmem.symm (e (π₂ j) ⟨j, rfl⟩)]
      simp
    have hright : Function.RightInverse τ_inv τ_fun := by
      intro j
      have hmem : π₂ (τ_inv j) = π₁' j := ((e (π₁' j)).symm ⟨j, rfl⟩).2
      dsimp only [τ_inv, τ_fun]
      have : ∀ (p q : S3) (hpq : p = q) (x : {k : Fin 7 // π₂ k = p}),
          (e q ⟨x.1, hpq ▸ x.2⟩).1 = (e p x).1 := by
        rintro p _ rfl x; rfl
      rw [this (π₁' j) (π₂ ((e (π₁' j)).symm ⟨j, rfl⟩).1) hmem.symm ((e (π₁' j)).symm ⟨j, rfl⟩)]
      simp
    refine ⟨⟨τ_fun, τ_inv, hleft, hright⟩, ?_⟩
    funext j
    exact (e (π₂ j) ⟨j, rfl⟩).2
  obtain ⟨τ, hτ⟩ := hex_tau
  have hα_inv : α.symm ∈ G72Set := by
    have hclosed : ∀ σ ∈ G72Set, σ.symm ∈ G72Set := by
      intro σ hσ
      unfold G72Set G36Set at hσ ⊢
      rcases Finset.mem_union.mp hσ with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨gh, _, rfl⟩
        have : (g36Perm gh).symm = g36Perm (gh.1⁻¹, gh.2⁻¹) := by ext x; simp [g36Perm]
        rw [this]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · rcases Finset.mem_image.mp h2 with ⟨τ', hτ', rfl⟩
        rcases Finset.mem_image.mp hτ' with ⟨gh, _, rfl⟩
        have hmul1 : (g36Perm gh * invPerm) * (g36Perm (gh.2⁻¹, gh.1⁻¹) * invPerm) = 1 := by
          ext x : 1
          simp only [Equiv.Perm.coe_mul, Equiv.Perm.coe_one, Function.comp_apply, id_eq,
            g36Perm, invPerm, Equiv.coe_fn_mk, mul_inv_rev, inv_inv]
          group
        have hsymm : (g36Perm gh * invPerm).symm = g36Perm (gh.2⁻¹, gh.1⁻¹) * invPerm :=
          inv_eq_of_mul_eq_one_right hmul1
        rw [hsymm]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact hclosed α hα
  calc avgTrace7 ψ π₁
      = avgTrace7 ψ (α.symm ∘ π₁) := (avgTrace7_g72_inv ψ π₁ α.symm hα_inv).symm
    _ = avgTrace7 ψ (π₁' ∘ τ) := (avgTrace7_party_perm ψ π₁' τ).symm
    _ = avgTrace7 ψ π₂ := by rw [hτ]

lemma sliceMonomialExp_eq_avgTrace7 {d : ℕ} (k1 : ℕ) (ψ : (Fin 7 → Fin d) → ℂ) :
    sliceMonomialExp k1 ψ =
      ((6 ^ 7 : ℂ))⁻¹ *
        ∑ π : Fin 7 → S3,
          (∏ j : Fin 7, (if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ))) *
            avgTrace7 ψ π := by
  unfold sliceMonomialExp tensorExpectation avgTrace7
  have hprod6 : ∀ (σ : Equiv.Perm (Fin 7)) (π : Fin 7 → S3),
      (∏ j : Fin 7, if (σ j).val < k1 then (P111Q (π j) : ℂ) else (P21Q (π j) : ℂ)) =
      ((6 ^ 7 : ℂ))⁻¹ *
        ∏ j : Fin 7, if (σ j).val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ) := by
    intro σ π
    have hfactor : ∀ j : Fin 7,
        (if (σ j).val < k1 then (P111Q (π j) : ℂ) else (P21Q (π j) : ℂ)) =
        (6 : ℂ)⁻¹ * (if (σ j).val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ)) := by
      intro j; split_ifs <;> simp [P111Q, P21Q, div_eq_inv_mul]
    simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  simp_rw [hprod6]
  have hreidx : ∀ σ : Equiv.Perm (Fin 7),
      ∑ π : Fin 7 → S3,
        (((6 ^ 7 : ℂ))⁻¹ * ∏ j : Fin 7, if (σ j).val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ)) *
          threeCopyTrace ψ π =
      ((6 ^ 7 : ℂ))⁻¹ *
        ∑ π : Fin 7 → S3,
          (∏ j : Fin 7, if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ)) *
            threeCopyTrace (fun x => ψ (x ∘ σ)) π := by
    intro σ
    rw [Finset.mul_sum]
    let eP : (Fin 7 → S3) ≃ (Fin 7 → S3) :=
      { toFun := fun π j => π (σ.symm j)
        invFun := fun π j => π (σ j)
        left_inv := fun π => by ext j; simp
        right_inv := fun π => by ext j; simp }
    rw [← Equiv.sum_comp eP.symm]
    apply Finset.sum_congr rfl; intro π _
    have hprod_eq : (∏ j : Fin 7, if (σ j).val < k1 then (sixP111 (eP.symm π j) : ℂ) else (sixP21 (eP.symm π j) : ℂ)) =
        ∏ j : Fin 7, if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ) := by
      rw [← Equiv.prod_comp σ.symm]
      apply Finset.prod_congr rfl; intro j _
      simp [eP]
    have htr_eq : threeCopyTrace ψ (eP.symm π) = threeCopyTrace (fun x => ψ (x ∘ σ)) π := by
      have h3 := threeCopyTrace_party_perm ψ (eP.symm π) σ
      have heq3 : (eP.symm π) ∘ σ.symm = π := by ext j; simp [eP]
      rw [heq3] at h3
      exact h3.symm
    rw [hprod_eq, htr_eq]
    ring
  simp_rw [hreidx]
  have hconj_eq : ∀ σ : Equiv.Perm (Fin 7),
      ∑ π : Fin 7 → S3,
        (∏ j : Fin 7, if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ)) *
          threeCopyTrace (fun x => ψ (x ∘ σ)) π =
      ∑ π : Fin 7 → S3,
        (∏ j : Fin 7, if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ)) *
          threeCopyTrace (fun x => star (ψ (x ∘ σ))) π := by
    intro σ
    let eInv : (Fin 7 → S3) ≃ (Fin 7 → S3) :=
      { toFun := fun π j => (π j)⁻¹
        invFun := fun π j => (π j)⁻¹
        left_inv := fun π => by ext j; simp
        right_inv := fun π => by ext j; simp }
    rw [← Equiv.sum_comp eInv]
    apply Finset.sum_congr rfl; intro π _
    have hpinv : ∀ p : S3, sixP111 p⁻¹ = sixP111 p ∧ sixP21 p⁻¹ = sixP21 p := by decide
    have hprod_eq : (∏ j : Fin 7, if j.val < k1 then (sixP111 (eInv π j) : ℂ) else (sixP21 (eInv π j) : ℂ)) =
        ∏ j : Fin 7, if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ) := by
      apply Finset.prod_congr rfl; intro j _
      simp [eInv, (hpinv (π j)).1, (hpinv (π j)).2]
    rw [hprod_eq]
    have htr := (threeCopyTrace_conj (fun x => ψ (x ∘ σ)) π).symm
    change _ * threeCopyTrace (fun x => ψ (x ∘ σ)) (fun j => (π j)⁻¹) = _
    rw [htr]
  have havg : ∀ σ : Equiv.Perm (Fin 7),
      ∑ π : Fin 7 → S3,
        (∏ j : Fin 7, if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ)) *
          threeCopyTrace (fun x => ψ (x ∘ σ)) π =
      (2 : ℂ)⁻¹ *
        ∑ π : Fin 7 → S3,
          (∏ j : Fin 7, if j.val < k1 then (sixP111 (π j) : ℂ) else (sixP21 (π j) : ℂ)) *
            (threeCopyTrace (fun x => ψ (x ∘ σ)) π + threeCopyTrace (fun x => star (ψ (x ∘ σ))) π) := by
    intro σ
    simp_rw [mul_add, Finset.sum_add_distrib, ← hconj_eq σ]
    ring
  simp_rw [havg]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_left_comm]
  apply congrArg (((6 ^ 7 : ℂ))⁻¹ * ·)
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro π _
  rw [← Finset.mul_sum, mul_inv]
  simp only [mul_assoc, mul_left_comm]

/-- **Theorem 4, Part 2 (Exact Dimension-Free Formula Eq. (20))**:
For every `d ≥ 2` and every pure `AME(7, d)` state `ψ`,
`Tr(O_7 ρ^{⊗ 3}) = (d - 1)^2 (19 d^4 - 152 d^3 + 474 d^2 - 680 d + 375) / (108 d^6)`. -/
theorem O7Expectation_ame7_eq {d : ℕ} (hd : 2 ≤ d) {ψ : (Fin 7 → Fin d) → ℂ}
    (hAME : IsAME 7 d ψ) :
    O7Expectation ψ =
      ((d : ℂ) - 1) ^ 2 *
        (19 * (d : ℂ) ^ 4 - 152 * (d : ℂ) ^ 3 + 474 * (d : ℂ) ^ 2 - 680 * (d : ℂ) + 375) /
      (108 * (d : ℂ) ^ 6) := by
  classical
  let H : Orb72 → ℂ := fun o =>
    if h : ∃ π : Fin 7 → S3, canonG72Tuple (multVecTuple π) = o
    then avgTrace7 ψ h.choose
    else 0
  have hH_eq : ∀ π : Fin 7 → S3, avgTrace7 ψ π = H (canonG72Tuple (multVecTuple π)) := by
    intro π
    dsimp only [H]
    have hex : ∃ π' : Fin 7 → S3, canonG72Tuple (multVecTuple π') = canonG72Tuple (multVecTuple π) := ⟨π, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact avgTrace7_eq_of_canon_eq ψ π hex.choose hex.choose_spec.symm
  have hH_fixed : ∀ o : Orb72, (∃ π : Fin 7 → S3, canonG72Tuple (multVecTuple π) = o) →
      isUnconstrainedOrbit 7 o = false →
      H o = ((d : ℂ) ^ contractionExp7 o)⁻¹ := by
    intro o hex hfix
    dsimp only [H]
    simp only [hex, ↓reduceDIte]
    set π := hex.choose
    have hπ : canonG72Tuple (multVecTuple π) = o := hex.choose_spec
    have hAME_perm : ∀ σ : Equiv.Perm (Fin 7), IsAME 7 d (fun x => ψ (x ∘ σ)) := by
      intro σ
      constructor
      · let e : (Fin 7 → Fin d) ≃ (Fin 7 → Fin d) :=
          { toFun := fun x j => x (σ j)
            invFun := fun x j => x (σ.symm j)
            left_inv := fun x => by ext j; simp
            right_inv := fun x => by ext j; simp }
        exact (Equiv.sum_comp e (fun x => ψ x * star (ψ x))).trans hAME.1
      · intro S hS u v
        let S' : Finset (Fin 7) := S.image σ.symm
        have hS' : S'.card ≤ 7 / 2 := by rw [Finset.card_image_of_injective _ σ.symm.injective]; exact hS
        have hmem_iff : ∀ j : Fin 7, σ j ∈ S ↔ j ∈ S' := by
          intro j
          simp only [S', Finset.mem_image]
          constructor
          · intro h; exact ⟨σ j, h, by simp⟩
          · rintro ⟨i, hi, heq⟩
            have hi' : i = σ j := by rw [← heq]; simp
            exact hi' ▸ hi
        let u' : {j : Fin 7 // j ∈ S'} → Fin d := fun j => u ⟨σ j.1, (hmem_iff j.1).mpr j.2⟩
        let v' : {j : Fin 7 // j ∈ S'} → Fin d := fun j => v ⟨σ j.1, (hmem_iff j.1).mpr j.2⟩
        have hred_eq : reducedDensity (fun x => ψ (x ∘ σ)) S u v = reducedDensity ψ S' u' v' := by
          unfold reducedDensity
          let eW : ({j : Fin 7 // j ∉ S} → Fin d) ≃ ({j : Fin 7 // j ∉ S'} → Fin d) :=
            { toFun := fun w j => w ⟨σ j.1, fun hm => j.2 ((hmem_iff j.1).mp hm)⟩
              invFun := fun w j => w ⟨σ.symm j.1, fun hm => j.2 (by
                have := (hmem_iff (σ.symm j.1)).mpr hm
                simpa using this)⟩
              left_inv := fun w => by funext ⟨j, hj⟩; simp
              right_inv := fun w => by funext ⟨j, hj⟩; simp }
          rw [← Equiv.sum_comp eW.symm]
          apply Finset.sum_congr rfl; intro w _
          congr 1
          · dsimp only; congr 1; funext j
            by_cases hj : j ∈ S'
            · have hσj : σ j ∈ S := (hmem_iff j).mpr hj
              simp only [hj, hσj, ↓reduceDIte, Function.comp_apply, u']
            · have hσj : σ j ∉ S := fun h => hj ((hmem_iff j).mp h)
              simp only [hj, hσj, ↓reduceDIte, Function.comp_apply, eW, Equiv.coe_fn_symm_mk]
              congr 1; ext; simp
          · congr 1; dsimp only; congr 1; funext j
            by_cases hj : j ∈ S'
            · have hσj : σ j ∈ S := (hmem_iff j).mpr hj
              simp only [hj, hσj, ↓reduceDIte, Function.comp_apply, v']
            · have hσj : σ j ∉ S := fun h => hj ((hmem_iff j).mp h)
              simp only [hj, hσj, ↓reduceDIte, Function.comp_apply, eW, Equiv.coe_fn_symm_mk]
              congr 1; ext; simp
        rw [hred_eq, hAME.2 S' hS' u' v']
        have hcard' : S'.card = S.card := Finset.card_image_of_injective _ σ.symm.injective
        rw [hcard']
        congr 1; apply propext
        constructor
        · intro h; funext ⟨j, hj⟩
          have hmem : σ.symm j ∈ S' := Finset.mem_image_of_mem σ.symm hj
          have hval := congrFun h ⟨σ.symm j, hmem⟩
          simpa [u', v'] using hval
        · intro h; subst h; rfl
    have hAME_conj : ∀ σ : Equiv.Perm (Fin 7), IsAME 7 d (fun x => star (ψ (x ∘ σ))) := by
      intro σ
      have hP := hAME_perm σ
      constructor
      · simpa [mul_comm] using hP.1
      · intro S hS u v
        have h := congrArg star (hP.2 S hS u v)
        unfold reducedDensity at h ⊢
        rw [star_sum] at h
        have hrhs : star (if u = v then ((d : ℂ) ^ S.card)⁻¹ else (0 : ℂ)) =
            if u = v then ((d : ℂ) ^ S.card)⁻¹ else 0 := by
          split_ifs <;> simp
        rw [hrhs] at h
        rw [← h]
        apply Finset.sum_congr rfl; intro w _; simp
    have hbound : (7 + 1) / 2 ≤ (evenTriple (multVec π)).2.2 + (oddTriple (multVec π)).2.2 := by
      unfold isUnconstrainedOrbit at hfix
      simp only [decide_eq_false_iff_not, not_lt] at hfix
      rw [← hπ] at hfix
      unfold canonG72Tuple multVecTuple at hfix
      change (7 + 1) / 2 ≤ (if lexLe3 (evenTriple (multVec π)) (oddTriple (multVec π))
        then (evenTriple (multVec π), oddTriple (multVec π))
        else (oddTriple (multVec π), evenTriple (multVec π))).1.2.2 +
        (if lexLe3 (evenTriple (multVec π)) (oddTriple (multVec π))
        then (evenTriple (multVec π), oddTriple (multVec π))
        else (oddTriple (multVec π), evenTriple (multVec π))).2.2.2 at hfix
      split_ifs at hfix <;> dsimp only at hfix <;> omega
    have hexp_match : (7 - (evenTriple (multVec π)).2.2 - (oddTriple (multVec π)).2.2) +
        min ((evenTriple (multVec π)).1 + (evenTriple (multVec π)).2.1 + (oddTriple (multVec π)).2.2)
            (7 - ((evenTriple (multVec π)).1 + (evenTriple (multVec π)).2.1 + (oddTriple (multVec π)).2.2)) =
        contractionExp7 o := by
      rw [← hπ]
      unfold contractionExp7 canonG72Tuple multVecTuple
      have htot : (evenTriple (multVec π)).1 + (evenTriple (multVec π)).2.1 + (evenTriple (multVec π)).2.2 +
          (oddTriple (multVec π)).1 + (oddTriple (multVec π)).2.1 + (oddTriple (multVec π)).2.2 = 7 := by
        have h1 := (sort3_spec (multVec π s3_e) (multVec π s3_c) (multVec π s3_c2)).2.2.1
        have h2 := (sort3_spec (multVec π s3_t01) (multVec π s3_t02) (multVec π s3_t12)).2.2.1
        have htot' : ∑ p : S3, multVec π p = 7 := by
          unfold multVec; rw [← Finset.card_biUnion]
          · have : Finset.univ.biUnion (fun p : S3 => Finset.univ.filter (fun j : Fin 7 => π j = p)) = Finset.univ := by
              ext j; simp
            rw [this, Finset.card_univ, Fintype.card_fin]
          · intro p1 _ p2 _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro j hj1 hj2
            rw [Finset.mem_filter] at hj1 hj2; exact hne (hj1.2.symm.trans hj2.2)
        have huniv : (Finset.univ : Finset S3) = {s3_e, s3_c, s3_c2, s3_t01, s3_t02, s3_t12} := by decide
        rw [huniv] at htot'
        have hdis : s3_e ∉ ({s3_c, s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
            s3_c ∉ ({s3_c2, s3_t01, s3_t02, s3_t12} : Finset S3) ∧
            s3_c2 ∉ ({s3_t01, s3_t02, s3_t12} : Finset S3) ∧
            s3_t01 ∉ ({s3_t02, s3_t12} : Finset S3) ∧
            s3_t02 ∉ ({s3_t12} : Finset S3) := by decide
        simp only [Finset.sum_insert hdis.1, Finset.sum_insert hdis.2.1, Finset.sum_insert hdis.2.2.1,
          Finset.sum_insert hdis.2.2.2.1, Finset.sum_insert hdis.2.2.2.2, Finset.sum_singleton] at htot'
        change (sort3 _ _ _).1 + (sort3 _ _ _).2.1 + (sort3 _ _ _).2.2 +
          (sort3 _ _ _).1 + (sort3 _ _ _).2.1 + (sort3 _ _ _).2.2 = 7
        omega
      dsimp only [evenTriple, oddTriple] at htot ⊢
      generalize hea : sort3 (multVec π s3_e) (multVec π s3_c) (multVec π s3_c2) = ea at htot ⊢
      generalize heb : sort3 (multVec π s3_t01) (multVec π s3_t02) (multVec π s3_t12) = eb at htot ⊢
      rcases ea with ⟨a0, a1, a2⟩; rcases eb with ⟨b0, b1, b2⟩
      dsimp only at htot ⊢
      split_ifs <;> dsimp only <;> omega
    unfold avgTrace7
    have hterm_eq : ∀ σ : Equiv.Perm (Fin 7),
        threeCopyTrace (fun x => ψ (x ∘ σ)) π + threeCopyTrace (fun x => star (ψ (x ∘ σ))) π =
        2 * ((d : ℂ) ^ contractionExp7 o)⁻¹ := by
      intro σ
      rw [threeCopyTrace_contraction (by omega) (hAME_perm σ) π hbound,
          threeCopyTrace_contraction (by omega) (hAME_conj σ) π hbound, hexp_match]
      ring
    simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfac_ne : (Nat.factorial 7 : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero 7
    have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
    field_simp [hfac_ne, h2_ne]
  have hO7_eval : O7Expectation ψ = evalAssoc O7OrbPoly H / (6 ^ 7 : ℂ) := by
    have hmono : ∀ k1 : ℕ, k1 ≤ 7 →
        sliceMonomialExp k1 ψ = evalAssoc (sliceOrb7 k1) H / (6 ^ 7 : ℂ) := by
      intro k1 hk1
      rw [sliceMonomialExp_eq_avgTrace7, div_eq_inv_mul]
      apply congrArg (((6 ^ 7 : ℂ))⁻¹ * ·)
      simp_rw [hH_eq]
      let eSplit : (Fin 7 → S3) ≃ (Fin (7 - k1) → S3) × (Fin k1 → S3) :=
        { toFun := fun π => (fun i => π ⟨k1 + i.val, by omega⟩, fun i => π ⟨i.val, by omega⟩)
          invFun := fun p j =>
            if h : j.val < k1 then p.2 ⟨j.val, h⟩ else p.1 ⟨j.val - k1, by omega⟩
          left_inv := fun π => by
            funext j; by_cases h : j.val < k1
            · simp only [h, ↓reduceDIte]
            · simp only [h, ↓reduceDIte]; congr 1; ext; dsimp only; omega
          right_inv := fun ⟨π₁, π₂⟩ => by
            ext i
            · have h : ¬ (k1 + i.val < k1) := by omega
              simp only [h, ↓reduceDIte]
              have hi : (⟨k1 + i.val - k1, by omega⟩ : Fin (7 - k1)) = i := by ext; dsimp only; omega
              rw [hi]
            · simp only [i.isLt, ↓reduceDIte] }
      rw [← Equiv.sum_comp eSplit.symm, Fintype.sum_prod_type]
      let f1 : Fin (7 - k1) ↪ Fin 7 := ⟨fun i => ⟨k1 + i.val, by omega⟩, by
        intro a b h; ext; have := congrArg Fin.val h; dsimp only at this; omega⟩
      let f2 : Fin k1 ↪ Fin 7 := ⟨fun i => ⟨i.val, by omega⟩, by
        intro a b h; ext; have := congrArg Fin.val h; dsimp only at this; omega⟩
      have hf1 : ∀ i : Fin (7 - k1), f1 i = ⟨k1 + i.val, by omega⟩ := fun _ => rfl
      have hf2 : ∀ i : Fin k1, f2 i = ⟨i.val, by omega⟩ := fun _ => rfl
      have huniv_split : (Finset.univ : Finset (Fin 7)) =
          Finset.univ.map f1 ∪ Finset.univ.map f2 := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
        by_cases h : j.val < k1
        · exact Or.inr ⟨⟨j.val, h⟩, by rw [hf2]⟩
        · exact Or.inl ⟨⟨j.val - k1, by omega⟩, by rw [hf1]; ext; dsimp only; omega⟩
      have hdisj_split : Disjoint (Finset.univ.map f1) (Finset.univ.map f2) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨b, _, hEq⟩
        rw [hf1, hf2] at hEq
        have := congrArg Fin.val hEq; dsimp only at this; omega
      have hmult_split : ∀ (π₁ : Fin (7 - k1) → S3) (π₂ : Fin k1 → S3) (q : S3),
          multVec (eSplit.symm (π₁, π₂)) q = multVec π₁ q + multVec π₂ q := by
        intro π₁ π₂ q
        unfold multVec
        rw [huniv_split, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_split)]
        congr 1
        · rw [Finset.filter_map, Finset.card_map]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            hf1, eSplit, Equiv.coe_fn_symm_mk]
          have h : ¬ (k1 + i.val < k1) := by omega
          simp only [h, ↓reduceDIte]
          have : (⟨k1 + i.val - k1, by omega⟩ : Fin (7 - k1)) = i := by ext; dsimp only; omega
          rw [this]
        · rw [Finset.filter_map, Finset.card_map]
          congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
            hf2, eSplit, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
      have hprod_split : ∀ (π₁ : Fin (7 - k1) → S3) (π₂ : Fin k1 → S3),
          (∏ j : Fin 7, if j.val < k1 then (sixP111 (eSplit.symm (π₁, π₂) j) : ℂ) else (sixP21 (eSplit.symm (π₁, π₂) j) : ℂ)) =
          (∏ i : Fin (7 - k1), (sixP21 (π₁ i) : ℂ)) * (∏ i : Fin k1, (sixP111 (π₂ i) : ℂ)) := by
        intro π₁ π₂
        rw [huniv_split, Finset.prod_union hdisj_split, Finset.prod_map, Finset.prod_map]
        congr 1
        · apply Finset.prod_congr rfl; intro i _
          have h : ¬ (k1 + i.val < k1) := by omega
          simp only [hf1, eSplit, Equiv.coe_fn_symm_mk, h, ↓reduceDIte, ↓reduceIte]
          have : (⟨k1 + i.val - k1, by omega⟩ : Fin (7 - k1)) = i := by ext; dsimp only; omega
          rw [this]
        · apply Finset.prod_congr rfl; intro i _
          simp only [hf2, eSplit, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte, ↓reduceIte]
      have hterm_eq : ∀ (π₁ : Fin (7 - k1) → S3) (π₂ : Fin k1 → S3),
          (∏ j : Fin 7, if j.val < k1 then (sixP111 (eSplit.symm (π₁, π₂) j) : ℂ) else (sixP21 (eSplit.symm (π₁, π₂) j) : ℂ)) *
            H (canonG72Tuple (multVecTuple (eSplit.symm (π₁, π₂)))) =
          (∏ i : Fin (7 - k1), (sixP21 (π₁ i) : ℂ)) * ((∏ i : Fin k1, (sixP111 (π₂ i) : ℂ)) *
            H (canonPair (sort3 (multVec π₁ s3_e + multVec π₂ s3_e)
                                (multVec π₁ s3_c + multVec π₂ s3_c)
                                (multVec π₁ s3_c2 + multVec π₂ s3_c2),
                          sort3 (0 + multVec π₂ s3_t01)
                                (0 + multVec π₂ s3_t02)
                                (0 + multVec π₂ s3_t12)))) := by
        intro π₁ π₂
        rw [hprod_split, mul_assoc]
        by_cases h0 : (∏ i : Fin (7 - k1), (sixP21 (π₁ i) : ℂ)) = 0
        · simp [h0]
        · have hall_even : ∀ i : Fin (7 - k1), π₁ i ≠ s3_t01 ∧ π₁ i ≠ s3_t02 ∧ π₁ i ≠ s3_t12 := by
            intro i
            have hne : (sixP21 (π₁ i) : ℂ) ≠ 0 := by
              intro hz; apply h0; exact Finset.prod_eq_zero (Finset.mem_univ i) hz
            have hzi : sixP21 (π₁ i) ≠ 0 := by intro hz; apply hne; simp [hz]
            have : ∀ p : S3, sixP21 p ≠ 0 → p ≠ s3_t01 ∧ p ≠ s3_t02 ∧ p ≠ s3_t12 := by decide
            exact this (π₁ i) hzi
          have hm01 : multVec π₁ s3_t01 = 0 := by
            unfold multVec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _; exact (hall_even i).1
          have hm02 : multVec π₁ s3_t02 = 0 := by
            unfold multVec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _; exact (hall_even i).2.1
          have hm12 : multVec π₁ s3_t12 = 0 := by
            unfold multVec; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i _; exact (hall_even i).2.2
          congr 2; apply congrArg H
          unfold canonG72Tuple canonPair multVecTuple
          simp only [hmult_split, hm01, hm02, hm12]
      simp_rw [hterm_eq]
      rw [Finset.sum_comm]
      have hinner : ∀ π₂ : Fin k1 → S3,
          ∑ π₁ : Fin (7 - k1) → S3,
            (∏ i : Fin (7 - k1), (sixP21 (π₁ i) : ℂ)) * ((∏ i : Fin k1, (sixP111 (π₂ i) : ℂ)) *
              H (canonPair (sort3 (multVec π₁ s3_e + multVec π₂ s3_e)
                                  (multVec π₁ s3_c + multVec π₂ s3_c)
                                  (multVec π₁ s3_c2 + multVec π₂ s3_c2),
                            sort3 (0 + multVec π₂ s3_t01)
                                  (0 + multVec π₂ s3_t02)
                                  (0 + multVec π₂ s3_t12)))) =
          (∏ i : Fin k1, (sixP111 (π₂ i) : ℂ)) *
            evalAssoc ((phase1 (7 - k1)).map fun kv => ((kv.1, (0, 0, 0)), kv.2)) (fun o =>
              H (canonPair (sort3 (o.1.1 + multVec π₂ s3_e)
                                  (o.1.2.1 + multVec π₂ s3_c)
                                  (o.1.2.2 + multVec π₂ s3_c2),
                            sort3 (o.2.1 + multVec π₂ s3_t01)
                                  (o.2.2.1 + multVec π₂ s3_t02)
                                  (o.2.2.2 + multVec π₂ s3_t12)))) := by
        intro π₂
        have hpull : ∀ π₁ : Fin (7 - k1) → S3,
            (∏ i : Fin (7 - k1), (sixP21 (π₁ i) : ℂ)) * ((∏ i : Fin k1, (sixP111 (π₂ i) : ℂ)) *
              H (canonPair (sort3 (multVec π₁ s3_e + multVec π₂ s3_e)
                                  (multVec π₁ s3_c + multVec π₂ s3_c)
                                  (multVec π₁ s3_c2 + multVec π₂ s3_c2),
                            sort3 (0 + multVec π₂ s3_t01)
                                  (0 + multVec π₂ s3_t02)
                                  (0 + multVec π₂ s3_t12)))) =
            (∏ i : Fin k1, (sixP111 (π₂ i) : ℂ)) * ((∏ i : Fin (7 - k1), (sixP21 (π₁ i) : ℂ)) *
              H (canonPair (sort3 (multVec π₁ s3_e + multVec π₂ s3_e)
                                  (multVec π₁ s3_c + multVec π₂ s3_c)
                                  (multVec π₁ s3_c2 + multVec π₂ s3_c2),
                            sort3 (0 + multVec π₂ s3_t01)
                                  (0 + multVec π₂ s3_t02)
                                  (0 + multVec π₂ s3_t12)))) := fun _ => by ring
        simp_rw [hpull, ← Finset.mul_sum]
        apply congrArg ((∏ i : Fin k1, (sixP111 (π₂ i) : ℂ)) * ·)
        rw [evalAssoc_phase1 (7 - k1) (fun t =>
          H (canonPair (sort3 (t.1 + multVec π₂ s3_e) (t.2.1 + multVec π₂ s3_c) (t.2.2 + multVec π₂ s3_c2),
                        sort3 (0 + multVec π₂ s3_t01) (0 + multVec π₂ s3_t02) (0 + multVec π₂ s3_t12))))]
        simp [evalAssoc, List.map_map, Function.comp_def]
      simp_rw [hinner]
      rw [evalAssoc_phase2 k1 _ (fun o => H (canonPair o))]
      unfold sliceOrb7
      rw [evalAssoc_assocPrune]
      have hfold_canon := evalAssoc_foldl_assocAdd canonPair 1
        (phase2 k1 (assocPrune ((phase1 (7 - k1)).foldl (fun acc kv =>
          assocAdd (sort3 kv.1.1 kv.1.2.1 kv.1.2.2, (0, 0, 0)) kv.2 acc) []))) [] H
      have hnilH : evalAssoc ([] : List (Orb72 × ℤ)) H = 0 := rfl
      simp only [one_mul, Int.cast_one, hnilH, zero_add] at hfold_canon
      rw [hfold_canon]
      apply evalAssoc_phase2_congr
      intro F
      rw [evalAssoc_assocPrune]
      have hfold_init := evalAssoc_foldl_assocAdd (fun t : ℕ × ℕ × ℕ => (sort3 t.1 t.2.1 t.2.2, (0, 0, 0))) 1
        (phase1 (7 - k1)) [] F
      have hnilF : evalAssoc ([] : List (Orb72 × ℤ)) F = 0 := rfl
      simp only [one_mul, Int.cast_one, hnilF, zero_add] at hfold_init
      rw [hfold_init]
      have hsort0 : sort3 0 0 0 = (0, 0, 0) := by decide
      simp [evalAssoc, List.map_map, Function.comp_def, hsort0]
    have hm2 := hmono 2 (by omega)
    have hm3 := hmono 3 (by omega)
    have hm4 := hmono 4 (by omega)
    have hm5 := hmono 5 (by omega)
    unfold O7Expectation O7OrbPoly
    dsimp only
    rw [hm2, hm3, hm4, hm5, evalAssoc_assocPrune]
    rw [evalAssoc_foldl_assocAdd (fun x => x) 312, evalAssoc_foldl_assocAdd (fun x => x) 210,
        evalAssoc_foldl_assocAdd (fun x => x) 80, evalAssoc_foldl_assocAdd (fun x => x) 9]
    simp only [evalAssoc, List.map_nil, List.sum_nil, zero_add]
    push_cast
    ring
  rw [hO7_eval]
  have hsum7 := O7OrbPoly_sum7_ord7.1
  have hord7 := O7OrbPoly_sum7_ord7.2
  have hex_pi : ∀ o : Orb72,
      o.1.1 + o.1.2.1 + o.1.2.2 + o.2.1 + o.2.2.1 + o.2.2.2 = 7 →
      o.1.1 ≤ o.1.2.1 ∧ o.1.2.1 ≤ o.1.2.2 ∧ o.2.1 ≤ o.2.2.1 ∧ o.2.2.1 ≤ o.2.2.2 ∧
      lexLe3 o.1 o.2 = true →
      ∃ π : Fin 7 → S3, canonG72Tuple (multVecTuple π) = o := by
    intro o hsum hord
    let l : List S3 :=
      List.replicate o.1.1 s3_e ++ List.replicate o.1.2.1 s3_c ++ List.replicate o.1.2.2 s3_c2 ++
      List.replicate o.2.1 s3_t01 ++ List.replicate o.2.2.1 s3_t02 ++ List.replicate o.2.2.2 s3_t12
    have hlen : l.length = 7 := by simp [l]; omega
    let π : Fin 7 → S3 := fun j => l[j.val]'(by omega)
    refine ⟨π, ?_⟩
    have hcnt : ∀ p : S3, multVec π p = l.count p := by
      intro p
      unfold multVec
      have : (Finset.univ.filter (fun j : Fin 7 => π j = p)).card =
          ((List.finRange 7).filter (fun j => decide (π j = p))).length := by
        rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 7).filter _)]
        congr 1; ext j; simp
      rw [this]
      have hmap : (List.finRange 7).map π = l := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp [π]
      rw [List.count_eq_length_filter, ← hmap, List.filter_map, List.length_map]
      rfl
    have hmv : multVecTuple π = (o.1.1, o.1.2.1, o.1.2.2, o.2.1, o.2.2.1, o.2.2.2) := by
      unfold multVecTuple
      simp only [hcnt, l, List.count_append, List.count_replicate]
      have hd_ne : s3_e ≠ s3_c ∧ s3_e ≠ s3_c2 ∧ s3_e ≠ s3_t01 ∧ s3_e ≠ s3_t02 ∧ s3_e ≠ s3_t12 ∧
          s3_c ≠ s3_c2 ∧ s3_c ≠ s3_t01 ∧ s3_c ≠ s3_t02 ∧ s3_c ≠ s3_t12 ∧
          s3_c2 ≠ s3_t01 ∧ s3_c2 ≠ s3_t02 ∧ s3_c2 ≠ s3_t12 ∧
          s3_t01 ≠ s3_t02 ∧ s3_t01 ≠ s3_t12 ∧ s3_t02 ≠ s3_t12 := by decide
      simp [hd_ne, Ne.symm]
    rw [hmv]
    unfold canonG72Tuple sort3
    dsimp only
    have hs1 : (min o.1.1 (min o.1.2.1 o.1.2.2), o.1.1 + o.1.2.1 + o.1.2.2 - min o.1.1 (min o.1.2.1 o.1.2.2) - max o.1.1 (max o.1.2.1 o.1.2.2), max o.1.1 (max o.1.2.1 o.1.2.2)) = o.1 := by
      rcases o with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩; ext <;> dsimp only at hord ⊢ <;> omega
    have hs2 : (min o.2.1 (min o.2.2.1 o.2.2.2), o.2.1 + o.2.2.1 + o.2.2.2 - min o.2.1 (min o.2.2.1 o.2.2.2) - max o.2.1 (max o.2.2.1 o.2.2.2), max o.2.1 (max o.2.2.1 o.2.2.2)) = o.2 := by
      rcases o with ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩; ext <;> dsimp only at hord ⊢ <;> omega
    rw [hs1, hs2, hord.2.2.2.2]
    rfl
  have hsum_eval : evalAssoc O7OrbPoly H =
      (49248 : ℂ) + (-492480 : ℂ) * (d : ℂ)⁻¹ + (2065824 : ℂ) * ((d : ℂ) ^ 2)⁻¹ +
      (-4613760 : ℂ) * ((d : ℂ) ^ 3)⁻¹ + (5725728 : ℂ) * ((d : ℂ) ^ 4)⁻¹ +
      (-3706560 : ℂ) * ((d : ℂ) ^ 5)⁻¹ + (972000 : ℂ) * ((d : ℂ) ^ 6)⁻¹ := by
    have hsplit_ex : evalAssoc O7OrbPoly H =
        ∑ ex ∈ Finset.range 7, (O7ExpCoeff ex : ℂ) * ((d : ℂ) ^ ex)⁻¹ := by
      have hterm : ∀ kv ∈ O7OrbPoly,
          (kv.2 : ℂ) * H kv.1 =
          if isUnconstrainedOrbit 7 kv.1 then 0
          else (kv.2 : ℂ) * ((d : ℂ) ^ contractionExp7 kv.1)⁻¹ := by
        intro kv hkv
        cases hu : isUnconstrainedOrbit 7 kv.1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hH_fixed kv.1 (hex_pi kv.1 (hsum7 kv hkv) (hord7 kv hkv)) hu]
        · simp only [↓reduceIte]
          rw [O7_exact_expansion_check.2.1 kv hkv hu]
          simp
      unfold evalAssoc
      have hmap_eq : (O7OrbPoly.map fun kv => (kv.2 : ℂ) * H kv.1) =
          O7OrbPoly.map fun kv =>
            if isUnconstrainedOrbit 7 kv.1 then 0
            else (kv.2 : ℂ) * ((d : ℂ) ^ contractionExp7 kv.1)⁻¹ :=
        List.map_congr_left hterm
      rw [hmap_eq]
      have hgroup : ∀ l : List (Orb72 × ℤ),
          (∀ kv ∈ l, isUnconstrainedOrbit 7 kv.1 = false → contractionExp7 kv.1 < 7) →
          (l.map fun kv => if isUnconstrainedOrbit 7 kv.1 then (0 : ℂ)
            else (kv.2 : ℂ) * ((d : ℂ) ^ contractionExp7 kv.1)⁻¹).sum =
          ∑ ex ∈ Finset.range 7,
            (((l.filter (fun kv => !isUnconstrainedOrbit 7 kv.1 && contractionExp7 kv.1 = ex)).map Prod.snd).sum : ℂ) *
              ((d : ℂ) ^ ex)⁻¹ := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons kv tl ih =>
          intro hlt
          simp only [List.map_cons, List.sum_cons]
          rw [ih (fun x hx => hlt x (List.mem_cons_of_mem _ hx))]
          cases hu : isUnconstrainedOrbit 7 kv.1
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hlt_kv : contractionExp7 kv.1 < 7 := hlt kv List.mem_cons_self hu
            have hmem_ex : contractionExp7 kv.1 ∈ Finset.range 7 := Finset.mem_range.mpr hlt_kv
            have hstep : ∀ ex ∈ Finset.range 7,
                ((((kv :: tl).filter (fun x => !isUnconstrainedOrbit 7 x.1 && contractionExp7 x.1 = ex)).map Prod.snd).sum : ℂ) *
                  ((d : ℂ) ^ ex)⁻¹ =
                (if contractionExp7 kv.1 = ex then (kv.2 : ℂ) * ((d : ℂ) ^ ex)⁻¹ else 0) +
                (((tl.filter (fun x => !isUnconstrainedOrbit 7 x.1 && contractionExp7 x.1 = ex)).map Prod.snd).sum : ℂ) *
                  ((d : ℂ) ^ ex)⁻¹ := by
              intro ex _
              simp only [List.filter_cons, hu, Bool.not_false, Bool.true_and]
              by_cases he : contractionExp7 kv.1 = ex
              · simp [he, add_mul]
              · simp [he]
            rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
              Finset.sum_ite_eq (Finset.range 7) (contractionExp7 kv.1)]
            simp [hmem_ex]
          · simp only [↓reduceIte, zero_add]
            apply Finset.sum_congr rfl; intro ex _
            simp [hu]
      exact hgroup O7OrbPoly (fun kv hkv h => Nat.lt_succ_of_le (O7_exact_expansion_check.2.2.1 kv hkv h))
    rw [hsplit_ex]
    have hr7 : Finset.range 7 = {0, 1, 2, 3, 4, 5, 6} := by decide
    rw [hr7]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    rw [O7_exact_expansion_check.2.2.2.1, O7_exact_expansion_check.2.2.2.2.1,
        O7_exact_expansion_check.2.2.2.2.2.1, O7_exact_expansion_check.2.2.2.2.2.2.1,
        O7_exact_expansion_check.2.2.2.2.2.2.2.1, O7_exact_expansion_check.2.2.2.2.2.2.2.2.1,
        O7_exact_expansion_check.2.2.2.2.2.2.2.2.2]
    push_cast
    simp only [pow_zero, inv_one, mul_one, pow_one]
    ring
  rw [hsum_eval]
  exact O7_rational_formula (d : ℂ) (by exact_mod_cast (by omega : d ≠ 0))

/-- **Theorem 4, Part 3 (Non-Existence of `AME(7, 2)`)**:
No 7-qubit absolutely maximally entangled state exists. -/
theorem no_AME_7_2 : ¬ ∃ ψ : (Fin 7 → Fin 2) → ℂ, IsAME 7 2 ψ := by
  rintro ⟨ψ, hAME⟩
  have hval := O7Expectation_ame7_eq (by omega : 2 ≤ 2) hAME
  have hnn := (O7Expectation_nonneg ψ).2
  have hneg : (O7Expectation ψ).re = -1 / 6912 := by
    rw [hval]
    norm_num
  linarith

/-- Orbit-grouped polynomial of `6^7 * R_2` for the second extreme ray
`ray2 = (39, 364, 1344, 2240, 2240, 0)` in Theorem 4, Part 4. -/
def ray2OrbPoly : List (Orb72 × ℤ) :=
  let addScaled (w : ℤ) (l : List (Orb72 × ℤ)) (acc : List (Orb72 × ℤ)) :=
    l.foldl (fun a kv => assocAdd kv.1 (w * kv.2) a) acc
  assocPrune (addScaled 2240 (sliceOrb7 4)
    (addScaled 2240 (sliceOrb7 3)
      (addScaled 1344 (sliceOrb7 2)
        (addScaled 364 (sliceOrb7 1)
          (addScaled 39 (sliceOrb7 0) [])))))

/-- Exact rational `AME(7, 2)` contraction expectation of the second extreme ray `ray2` at `d = 2`. -/
def ray2EvalD2 : ℚ :=
  ((ray2OrbPoly.filter (fun kv => !isUnconstrainedOrbit 7 kv.1)).map fun kv =>
    (kv.2 : ℚ) / (2 : ℚ) ^ contractionExp7 kv.1).sum / (6 ^ 7 : ℚ)

private def checkRay2OrbPoly (p : List (Orb72 × ℤ)) : Bool :=
  let num6 : ℤ :=
    ((p.filter (fun kv => !isUnconstrainedOrbit 7 kv.1)).map fun kv =>
      kv.2 * (2 : ℤ) ^ (6 - contractionExp7 kv.1)).sum
  p.all (fun kv => !isUnconstrainedOrbit 7 kv.1 || kv.2 == 0) &&
  p.all (fun kv => isUnconstrainedOrbit 7 kv.1 || decide (contractionExp7 kv.1 ≤ 6)) &&
  (num6 == 10305792)

set_option maxRecDepth 2048 in
private lemma checkRay2OrbPoly_true : checkRay2OrbPoly ray2OrbPoly = true := by decide

/-- **Theorem 4, Part 4 (`ray2` positivity at `d = 2`)**:
The second extreme ray `ray2 = (39, 364, 1344, 2240, 2240, 0)` eliminates all 6 unconstrained
orbits and evaluates to `+497 / 864 > 0` at `d = 2`, completing 100% Lean verification of the
uniqueness of `O_7` as the sole negative extreme ray in the `k_0 = 0` slice. -/
theorem ray2_eval_d2 :
    (∀ kv ∈ ray2OrbPoly, isUnconstrainedOrbit 7 kv.1 = true → kv.2 = 0) ∧
    ray2EvalD2 = 497 / 864 ∧
    (0 : ℚ) < ray2EvalD2 := by
  have h := checkRay2OrbPoly_true
  unfold checkRay2OrbPoly at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq] at h
  have huncon : ∀ kv ∈ ray2OrbPoly, isUnconstrainedOrbit 7 kv.1 = true → kv.2 = 0 := by
    intro kv hkv hu
    rcases h.1.1 kv hkv with hf | hz
    · rw [hu] at hf; cases hf
    · exact hz
  have hle6 : ∀ kv ∈ ray2OrbPoly.filter (fun kv => !isUnconstrainedOrbit 7 kv.1),
      contractionExp7 kv.1 ≤ 6 := by
    intro kv hkv
    rw [List.mem_filter] at hkv
    rcases h.1.2 kv hkv.1 with hu | hle
    · simp [hu] at hkv
    · exact hle
  have hsum_q :
      ((ray2OrbPoly.filter (fun kv => !isUnconstrainedOrbit 7 kv.1)).map fun kv =>
        (kv.2 : ℚ) / (2 : ℚ) ^ contractionExp7 kv.1).sum = (10305792 : ℚ) / 64 := by
    have hmul : ∀ l : List (Orb72 × ℤ), (∀ kv ∈ l, contractionExp7 kv.1 ≤ 6) →
        (l.map fun kv => (kv.2 : ℚ) / (2 : ℚ) ^ contractionExp7 kv.1).sum * 64 =
        ((l.map fun kv => kv.2 * (2 : ℤ) ^ (6 - contractionExp7 kv.1)).sum : ℚ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons kv tl ih =>
        intro hl
        have hkv := hl kv List.mem_cons_self
        have htl := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, add_mul, Int.cast_add, htl]
        congr 1
        have hpow : (2 : ℚ) ^ 6 = (2 : ℚ) ^ contractionExp7 kv.1 * (2 : ℚ) ^ (6 - contractionExp7 kv.1) := by
          rw [← pow_add, Nat.add_sub_cancel' hkv]
        have h64 : (64 : ℚ) = (2 : ℚ) ^ 6 := by norm_num
        have hne : (2 : ℚ) ^ contractionExp7 kv.1 ≠ 0 := by positivity
        rw [h64, hpow, div_mul_eq_mul_div, mul_comm ((2 : ℚ) ^ contractionExp7 kv.1), ← mul_assoc,
            mul_div_cancel_right₀ _ hne]
        push_cast; rfl
    have heq := hmul _ hle6
    rw [h.2] at heq
    linarith
  have heval : ray2EvalD2 = 497 / 864 := by
    unfold ray2EvalD2
    rw [hsum_q]
    norm_num
  exact ⟨huncon, heval, by rw [heval]; norm_num⟩

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers
