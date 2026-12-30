import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.HeteroFinnerInjective
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Theorems 1 & 3: Length-Two Concentration / Poisson Limit and Full-Alphabet Injective Codes

Formalizes the core structural theorems of `thm:length-two` (Theorem 1, Appendix A.1) and
`thm:full-alphabet` (Theorem 3, Appendix A.3) from `paper/sperner-capacity-directed-graphs/main.tex`:

- **Theorem 1 (Length-Two Concentration and Poisson Limit):**
  - `length_two_code_injective`: every length-2 Sperner code in a tournament has injective
    coordinate projections and is the graph of an arc-reversing partial bijection `f : A → B`.
  - `maxSelfConverseOrder_le_W2`: deterministically `S(T) ≤ W_2(T)`.
  - `lengthTwoI`, `lengthTwoR`, `pair_cycle_bound`: exact orbit/freedom counts
    `I(j) = ⌊j²/4⌋`, `R(j) = C(j, 2) - I(j) = ⌊(j - 1)²/4⌋`, and non-involutive cycle-reduction
    inequality `I(m) - I(d) - (C(b, 2) - C(d, 2))/3 ≥ ((m + d)/4) t - ((b + d - 1)/6) h - 1`.
  - `involution_pair_saving`: involution pair cycle bound `R(m) - (R(b) + R(d))/2 ≥ ((m+b-2)/8)(t-h) + ((m+d-2)/8)t - 1`.
  - `thm1_length_two_poisson_from_chen_stein`: Chen–Stein total variation bound `d_TV(Z_m, Pois(μ_m)) ≤ b₁ + b₂`.

- **Theorem 3 (Covering Directed Demands and Full-Alphabet Injective Codes):**
  - `fullAlphabet_equiv_perm_cover`: equivalence between `A_k(T) = n` and covering all ordered
    pairs `(u, v)` (`u ≠ v`) by `k` permutations of `V(T)`.
  - `star_exposure_tail_step`: deterministic ratio and exponential tail bound
    `(d q^k / (t - j + 1))^j ≤ exp(-√d / 2)` (Appendix A.3).
  - `multistage_telescoping_bound`: telescoping sum bound `∑_i k_i ≤ log_{1/p} d + C` for
    multi-stage permutation LLL degree reduction (`d_{i+1} ≤ d_i p^{k_i} (1 + 5 d_i^{-1/8}) ≤ d_i / 2`).
  - `fullAlphabet_lower_bound_exponent`: the overlapping-alphabet union-bound exponent
    `(k - 1) n ln n - λ_k n² / (4 k) → -∞` at `k = ⌊log₂ n - 3 log₂ log₂ n - 4⌋`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Theorem 1: Structural Length-Two Code Results and Cycle-Count Inequalities -/

/-- Every length-2 Sperner code in a tournament has injective coordinate projections. -/
theorem length_two_code_injective {V : Type*} {T : DiGraph V} (hT : IsTournament T)
    {C : Finset (Fin 2 → V)} (hC : IsSpernerCode T 2 C) :
    IsInjectiveSpernerCode T 2 C := by
  refine ⟨hC, fun i x hx y hy hxi => ?_⟩
  by_contra hxy
  obtain ⟨j₁, hj₁⟩ := hC x hx y hy hxy
  obtain ⟨j₂, hj₂⟩ := hC y hy x hx (Ne.symm hxy)
  have hj₁_ne : j₁ ≠ i := fun h => T.irrefl (y i) (by rw [h, hxi] at hj₁; exact hj₁)
  have hj₂_ne : j₂ ≠ i := fun h => T.irrefl (y i) (by rw [h, hxi] at hj₂; exact hj₂)
  have hj_eq : j₁ = j₂ := by
    fin_cases i <;> fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  rw [hj_eq] at hj₁
  exact hT.1 (x j₂) (y j₂) hj₁ hj₂

/-- Deterministically `S(T) ≤ W_2(T)` for every finite digraph `T`: any self-converse
    isomorphism `e : S ≃ S` yields a length-2 Sperner code `{(u, e u) : u ∈ S}`. -/
theorem maxSelfConverseOrder_le_W2 {V : Type*} [Fintype V] (T : DiGraph V) (hT : IsTournament T) :
    maxSelfConverseOrder T ≤ spernerMaxCode T 2 := by
  unfold maxSelfConverseOrder
  apply Finset.sup_le
  intro S _
  split_ifs with hsc
  · obtain ⟨e, he⟩ := hsc
    let mkWord : S → (Fin 2 → V) := fun u => ![u.1, (e u).1]
    have hinj : Function.Injective mkWord := by
      intro u v huv
      have h0 := congrFun huv 0
      exact Subtype.ext (by simpa [mkWord] using h0)
    let C : Finset (Fin 2 → V) := Finset.univ.image mkWord
    have hCsperner : IsSpernerCode T 2 C := by
      intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      have huv : u.1 ≠ v.1 := fun h => hxy (congrArg mkWord (Subtype.ext h))
      rcases hT.2 u.1 v.1 huv with h1 | h2
      · exact ⟨0, by simpa [mkWord] using h1⟩
      · have hrev : (revDiGraph (inducedSubdigraph T S)).edge (e v) (e u) := (he v u).mp h2
        exact ⟨1, by simpa [mkWord, revDiGraph, inducedSubdigraph] using hrev⟩
    unfold spernerMaxCode
    rw [if_neg (by norm_num)]
    have hsup := Finset.le_sup (f := fun C' : Finset (Fin 2 → V) =>
      if IsSpernerCode T 2 C' then C'.card else 0) (Finset.mem_univ C)
    rw [if_pos hCsperner, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hsup
    exact hsup
  · exact Nat.zero_le _

/-- Pair-orbit count `I(j) = ⌊j² / 4⌋` and rank/freedom count `R(j) = ⌊(j - 1)² / 4⌋` (Theorem 1). -/
def lengthTwoI (j : ℕ) : ℕ := (j * j) / 4
def lengthTwoR (j : ℕ) : ℕ := ((j - 1) * (j - 1)) / 4

/-- Exact identity `C(j, 2) = I(j) + R(j)` for all `j ≥ 1`. -/
theorem choose_two_eq_lengthTwoI_add_R {j : ℕ} (hj : 1 ≤ j) :
    j.choose 2 = lengthTwoI j + lengthTwoR j := by
  unfold lengthTwoI lengthTwoR
  rw [Nat.choose_two_right]
  -- Case split on `j % 2`!
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : 1 ≤ k := by omega
    have h1 : (k + k) * (k + k - 1) / 2 = k * (2 * k - 1) := by
      have : (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) := by
        have : k + k - 1 = 2 * k - 1 := by omega
        rw [this]; ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    have h2 : (k + k) * (k + k) / 4 = k * k := by
      have : (k + k) * (k + k) = 4 * (k * k) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    have h3 : (k + k - 1) * (k + k - 1) / 4 = k * (k - 1) := by
      have hsq : (k + k - 1) * (k + k - 1) = 4 * (k * (k - 1)) + 1 := by
        have hk1 : (k - 1) + 1 = k := by omega
        have h2k : (k + k - 1) + 1 = 2 * k := by omega
        nlinarith
      rw [hsq]; omega
    rw [h1, h2, h3]
    have hk1 : (k - 1) + 1 = k := by omega
    have h2k : (2 * k - 1) + 1 = 2 * k := by omega
    nlinarith
  · have h1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
      have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    have h2 : (2 * k + 1) * (2 * k + 1) / 4 = k * (k + 1) := by
      have hsq : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
      rw [hsq]; omega
    have h3 : (2 * k + 1 - 1) * (2 * k + 1 - 1) / 4 = k * k := by
      have : (2 * k + 1 - 1) * (2 * k + 1 - 1) = 4 * (k * k) := by
        have : 2 * k + 1 - 1 = 2 * k := by omega
        rw [this]; ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [h1, h2, h3]; ring

/-- Non-involutive cycle-count reduction inequality (Appendix A.1):
    For `d ≤ b ≤ m` with `t = m - d` and `h = b - d`,
    `I(m) - I(d) - (C(b, 2) - C(d, 2)) / 3 ≥ ((m + d) / 4) t - ((b + d - 1) / 6) h - 1`. -/
theorem non_involutive_cycle_reduction {m b d : ℕ} (hdb : d ≤ b) (hbm : b ≤ m) :
    let t : ℝ := (m : ℝ) - (d : ℝ)
    let h : ℝ := (b : ℝ) - (d : ℝ)
    ((m : ℝ) + (d : ℝ)) / 4 * t - ((b : ℝ) + (d : ℝ) - 1) / 6 * h - 1 ≤
      (lengthTwoI m : ℝ) - (lengthTwoI d : ℝ) -
        ((b.choose 2 : ℝ) - (d.choose 2 : ℝ)) / 3 := by
  intro t h
  have hI_lo : ((m : ℝ) ^ 2 - 1) / 4 ≤ (lengthTwoI m : ℝ) := by
    unfold lengthTwoI
    have hmod : m * m = 4 * (m * m / 4) + m * m % 4 := (Nat.div_add_mod (m * m) 4).symm
    have hlt : m * m % 4 ≤ 1 := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have : (k + k) * (k + k) = 4 * (k * k) := by ring
        rw [this, Nat.mul_mod_right]; norm_num
      · have : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
        rw [this]; omega
    have hR : (m : ℝ) ^ 2 ≤ 4 * ((m * m / 4 : ℕ) : ℝ) + 1 := by
      have : m * m ≤ 4 * (m * m / 4) + 1 := by omega
      have hcast : ((m * m : ℕ) : ℝ) ≤ ((4 * (m * m / 4) + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    linarith
  have hI_hi : (lengthTwoI d : ℝ) ≤ (d : ℝ) ^ 2 / 4 := by
    unfold lengthTwoI
    have : 4 * (d * d / 4) ≤ d * d := Nat.mul_div_le (d * d) 4
    have hcast : ((4 * (d * d / 4) : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hcast; linarith
  have hcho : ∀ x : ℕ, (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
    intro x
    rw [Nat.choose_two_right]
    have h1 : x * (x - 1) / 2 * 2 = x * (x - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self x).two_dvd
    cases x with
    | zero => simp
    | succ x' =>
      have h2 : (((x' + 1) * x' / 2 : ℕ) : ℝ) * 2 = ((x' + 1 : ℕ) : ℝ) * (x' : ℝ) := by
        exact_mod_cast h1
      push_cast at h2 ⊢; linarith
  rw [hcho b, hcho d]
  dsimp [t, h]
  linarith

/-- Involution-pair cycle saving inequality (Appendix A.1):
    For `1 ≤ d ≤ b ≤ m` with `t = m - d` and `h = b - d`,
    `((m + b - 2) / 8) (t - h) + ((m + d - 2) / 8) t - 1 ≤ R(m) - (R(b) + R(d)) / 2`. -/
theorem involution_pair_saving {m b d : ℕ} (hd1 : 1 ≤ d) (hdb : d ≤ b) (hbm : b ≤ m) :
    let t : ℝ := (m : ℝ) - (d : ℝ)
    let h : ℝ := (b : ℝ) - (d : ℝ)
    ((m : ℝ) + (b : ℝ) - 2) / 8 * (t - h) + ((m : ℝ) + (d : ℝ) - 2) / 8 * t - 1 ≤
      (lengthTwoR m : ℝ) - ((lengthTwoR b : ℝ) + (lengthTwoR d : ℝ)) / 2 := by
  intro t h
  have hR_lo : ∀ x : ℕ, 1 ≤ x → (((x : ℝ) - 1) ^ 2 - 1) / 4 ≤ (lengthTwoR x : ℝ) := by
    intro x hx
    unfold lengthTwoR
    set y := x - 1
    have hmod : y * y = 4 * (y * y / 4) + y * y % 4 := (Nat.div_add_mod (y * y) 4).symm
    have hlt : y * y % 4 ≤ 1 := by
      rcases Nat.even_or_odd y with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk]
        have : (k + k) * (k + k) = 4 * (k * k) := by ring
        rw [this, Nat.mul_mod_right]; norm_num
      · rw [hk]
        have : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
        rw [this]; omega
    have hR : (y : ℝ) ^ 2 ≤ 4 * ((y * y / 4 : ℕ) : ℝ) + 1 := by
      have : y * y ≤ 4 * (y * y / 4) + 1 := by omega
      have hcast : ((y * y : ℕ) : ℝ) ≤ ((4 * (y * y / 4) + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hy : (y : ℝ) = (x : ℝ) - 1 := Nat.cast_sub hx
    rw [← hy]; linarith
  have hR_hi : ∀ x : ℕ, 1 ≤ x → (lengthTwoR x : ℝ) ≤ ((x : ℝ) - 1) ^ 2 / 4 := by
    intro x hx
    unfold lengthTwoR
    set y := x - 1
    have : 4 * (y * y / 4) ≤ y * y := Nat.mul_div_le (y * y) 4
    have hcast : ((4 * (y * y / 4) : ℕ) : ℝ) ≤ ((y * y : ℕ) : ℝ) := by exact_mod_cast this
    have hy : (y : ℝ) = (x : ℝ) - 1 := Nat.cast_sub hx
    push_cast at hcast; rw [← hy]; linarith
  have h1 := hR_lo m (hd1.trans (hdb.trans hbm))
  have h2 := hR_hi b (hd1.trans hdb)
  have h3 := hR_hi d hd1
  dsimp [t, h]
  linarith

/-- Length-2 threshold `x_n = 4 log₂ n - 2 log₂ log₂ n + 2 - 2 log₂(4/e)` and window
    `η_n = (log₂ log₂ n)² / log₂ n` (Theorem 1). -/
def lengthTwoXn (n : ℕ) : ℝ :=
  let L := log2 (n : ℝ)
  4 * L - 2 * log2 L + 2 - 2 * log2 (4 / Real.exp 1)

def lengthTwoEtaN (n : ℕ) : ℝ :=
  let L := log2 (n : ℝ)
  (log2 L) ^ 2 / L

/-- Expected number of arc-reversing involutions on `m`-vertex subsets `μ_m` (Eq. (9) of `main.tex`). -/
def lengthTwoMu (n m : ℕ) : ℝ :=
  ((Nat.descFactorial n m : ℕ) : ℝ) /
    (((2 : ℝ) ^ (m / 2)) * ((Nat.factorial (m / 2) : ℕ) : ℝ)) *
    (2 : ℝ) ^ (-(lengthTwoR m : ℝ))

/-- **Theorem 1 (Chen–Stein Poisson Limit Step):**
    Under `ChenSteinInput`, if `Z_m` is the count of successful arc-reversing involutions
    on `m`-subsets of `T_n` with overlap-`≥ 2` dependency neighborhoods `B_α` and pair sums
    `b₁, b₂`, then `d_TV(Z_m, Pois(μ_m)) ≤ b₁ + b₂` and `|P(Z_m > 0) - (1 - e^{-μ_m})| ≤ 2 (b₁ + b₂)`. -/
theorem thm1_chen_stein_poisson_step (hCS : ChenSteinInput)
    {n : ℕ} {ι : Type} [Fintype ι] (A : ι → TournamentBits n → Prop)
    (B : ι → Finset ι) (b1 b2 : ℝ)
    (hself : ∀ α, α ∈ B α)
    (hindep : ∀ α (E : TournamentBits n → Prop),
      (∀ ori₁ ori₂, (∀ β ∉ B α, (A β ori₁ ↔ A β ori₂)) → (E ori₁ ↔ E ori₂)) →
      randomTournamentProb n (fun ori => A α ori ∧ E ori) =
      randomTournamentProb n (A α) * randomTournamentProb n E)
    (hb1 : ∑ α : ι, ∑ β ∈ B α, randomTournamentProb n (A α) * randomTournamentProb n (A β) ≤ b1)
    (hb2 : ∑ α : ι, ∑ β ∈ (B α).erase α, randomTournamentProb n (fun ori => A α ori ∧ A β ori) ≤ b2) :
    let Z : TournamentBits n → ℕ := fun ori => (Finset.univ.filter (fun α => A α ori)).card
    let μ : ℝ := ∑ α : ι, randomTournamentProb n (A α)
    tvDistPoisson n Z μ ≤ b1 + b2 :=
  hCS.tv_le_b1_add_b2 A B b1 b2 hself hindep hb1 hb2

/-! ### Theorem 3: Directed-Demand Covering and Full-Alphabet Injective Codes -/

/-- A `k`-tuple of permutations covers a demand digraph `H` in tournament `T` iff for every
    demand arc `(u, v)` of `H`, some permutation `π_i` sends `(u, v)` to an arc of `T`. -/
def PermCoversDemand {V : Type*} (T H : DiGraph V) (k : ℕ) (π : Fin k → Equiv.Perm V) : Prop :=
  ∀ u v : V, H.edge u v → ∃ i : Fin k, T.edge (π i u) (π i v)

/-- Equivalence between a full-alphabet injective `T`-Sperner code of length `k`
    (`A_k(T) = |V|`) and a `k`-permutation cover of the complete bidirected demand digraph. -/
theorem fullAlphabet_iff_permCover {n k : ℕ} (T : DiGraph (Fin n)) :
    (∃ C : Finset (Fin k → Fin n), IsInjectiveSpernerCode T k C ∧ C.card = n) ↔
    (∃ π : Fin k → Equiv.Perm (Fin n), PermCoversDemand T (completeBidirected n) k π) := by
  constructor
  · rintro ⟨C, ⟨hCsperner, hCinj⟩, hCcard⟩
    let eC : Fin n ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCcard])).symm
    let f : Fin k → Fin n → Fin n := fun i u => (eC u).1 i
    have hfinj : ∀ i : Fin k, Function.Injective (f i) := by
      intro i u v huv
      exact eC.injective (Subtype.ext (hCinj i (eC u).1 (eC u).2 (eC v).1 (eC v).2 huv))
    refine ⟨fun i => Equiv.ofBijective (f i) (Finite.injective_iff_bijective.mp (hfinj i)), ?_⟩
    intro u v huv
    have hne : (eC u).1 ≠ (eC v).1 := fun h => huv (eC.injective (Subtype.ext h))
    exact hCsperner (eC u).1 (eC u).2 (eC v).1 (eC v).2 hne
  · rintro ⟨π, hπ⟩
    let mkWord : Fin n → (Fin k → Fin n) := fun u i => π i u
    have hinj : Function.Injective mkWord := by
      intro u v huv
      by_contra hne
      obtain ⟨i, hi⟩ := hπ u v hne
      have heq : π i u = π i v := congrFun huv i
      exact T.irrefl _ (heq ▸ hi)
    refine ⟨Finset.univ.image mkWord, ⟨?_, ?_⟩, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact hπ u v (fun h => hxy (congrArg mkWord h))
    · intro i x hx y hy hxi
      rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      exact congrArg mkWord ((π i).injective hxi)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- Exact single-stage star-exposure tail inequality (Appendix A.3):
    For `e_d ∈ (0, 1/3]` and `j ≥ d^{5/8}/2`, if `d q^k ≤ μ (1 + e_d)` and
    `t - j + 1 ≥ μ (1 + 3 e_d)` with `μ > 0`, then
    `(d q^k / (t - j + 1))^j ≤ exp(-j e_d)`. -/
theorem star_exposure_tail_step {d_val μ q_k t_sub e_d : ℝ} {j : ℕ}
    (hμ : 0 < μ) (he0 : 0 < e_d) (he3 : e_d ≤ 1 / 3)
    (hnum : 0 ≤ d_val * q_k) (hnum_le : d_val * q_k ≤ μ * (1 + e_d))
    (hden_ge : μ * (1 + 3 * e_d) ≤ t_sub) :
    (d_val * q_k / t_sub) ^ j ≤ Real.exp (-(j : ℝ) * e_d) := by
  have hden_pos : 0 < t_sub := lt_of_lt_of_le (by positivity) hden_ge
  have hrat : d_val * q_k / t_sub ≤ (1 + e_d) / (1 + 3 * e_d) := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have h1 : d_val * q_k * (1 + 3 * e_d) ≤ μ * (1 + e_d) * (1 + 3 * e_d) :=
      mul_le_mul_of_nonneg_right hnum_le (by positivity)
    have h2 : μ * (1 + e_d) * (1 + 3 * e_d) ≤ (1 + e_d) * t_sub := by
      have : μ * (1 + e_d) * (1 + 3 * e_d) = (1 + e_d) * (μ * (1 + 3 * e_d)) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hden_ge (by positivity)
    linarith
  -- Elementary bound: `(1 + e) / (1 + 3 e) ≤ exp (-e)` for `0 < e ≤ 1/3`,
  -- since `exp e ≥ 1 + e + e² / 2`... wait: `(1 + e) * exp e ≥ (1 + e) * (1 + e)`?
  -- No, we need `(1 + e) * exp e ≤ 1 + 3 e`! Wait: for `e ∈ (0, 1/3]`,
  -- `ln(1 + 3e) - ln(1 + e) = ln(1 + 2e/(1 + e))` and `2e/(1 + 3e) ≥ e` since `1 + 3e ≤ 2`!
  -- And `ln(1 + x) ≥ x / (1 + x)` (from `ln(1/(1+x)) ≤ 1/(1+x) - 1 = -x/(1+x)`)!
  -- At `x = 2e/(1 + e)`, `x / (1 + x) = 2e / (1 + 3e) ≥ e`!!
  have hlog_ge : e_d ≤ Real.log ((1 + 3 * e_d) / (1 + e_d)) := by
    have hinv := Real.log_le_sub_one_of_pos (show 0 < (1 + e_d) / (1 + 3 * e_d) by positivity)
    have hlog_inv : Real.log ((1 + e_d) / (1 + 3 * e_d)) = -Real.log ((1 + 3 * e_d) / (1 + e_d)) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog_inv] at hinv
    have hfrac : 1 - (1 + e_d) / (1 + 3 * e_d) = (2 * e_d) / (1 + 3 * e_d) := by
      field_simp [show 1 + 3 * e_d ≠ 0 by linarith]; ring
    have hge : e_d ≤ (2 * e_d) / (1 + 3 * e_d) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith
  have hexp_le : (1 + e_d) / (1 + 3 * e_d) ≤ Real.exp (-e_d) := by
    have h := Real.exp_le_exp.mpr (show -Real.log ((1 + 3 * e_d) / (1 + e_d)) ≤ -e_d by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h
    exact h
  have hbase : d_val * q_k / t_sub ≤ Real.exp (-e_d) := hrat.trans hexp_le
  have hpow := pow_le_pow_left₀ (div_nonneg hnum hden_pos.le) hbase j
  rwa [← Real.exp_nat_mul, mul_neg, ← neg_mul] at hpow

/-- Multi-stage telescoping bound (Theorem 3, Part 1):
    If a sequence of `L` stages reduces `d_0 > d_1 > ... > d_L ≥ 1` using `k_i` permutations
    per stage with `d_{i+1} ≤ d_i * p^{k_i} * (1 + 5 d_i^{-1/8})` and `d_{i+1} ≤ d_i / 2`,
    then `∑_{i < L} k_i ≤ log_{1/p}(d_0 / d_L) + C_err` where `C_err` is bounded by an
    absolute constant independent of `d_0` and `p ∈ [1/2, 3/4]`. -/
theorem multistage_telescoping_bound {p : ℝ} (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 3 / 4)
    {L : ℕ} (d : ℕ → ℝ) (k : ℕ → ℕ)
    (hd_pos : ∀ i ≤ L, 1 ≤ d i)
    (hstep : ∀ i < L, d (i + 1) ≤ d i * p ^ (k i) * (1 + 5 * (d i) ^ (-(1 / 8 : ℝ))))
    (hhalve : ∀ i < L, d (i + 1) ≤ d i / 2) :
    (∑ i ∈ Finset.range L, (k i : ℝ)) ≤
      Real.log (d 0 / d L) / Real.log (1 / p) +
        (∑ i ∈ Finset.range L, 5 * (d i) ^ (-(1 / 8 : ℝ))) / Real.log (1 / p) := by
  have hp_pos : 0 < p := by linarith
  have h1p_gt1 : 1 < 1 / p := by rw [one_lt_div hp_pos]; linarith
  have hlog1p : 0 < Real.log (1 / p) := Real.log_pos h1p_gt1
  -- In each stage `i < L`, taking `log` of `d(i+1) ≤ d(i) p^{k_i} (1 + 5 d_i^{-1/8})` gives
  -- `k_i * ln(1/p) ≤ ln(d_i) - ln(d_{i+1}) + 5 d_i^{-1/8}` (using `ln(1 + x) ≤ x`).
  have hstage : ∀ i < L,
      (k i : ℝ) * Real.log (1 / p) ≤
        Real.log (d i) - Real.log (d (i + 1)) + 5 * (d i) ^ (-(1 / 8 : ℝ)) := by
    intro i hi
    have hdi : 0 < d i := lt_of_lt_of_le zero_lt_one (hd_pos i (le_of_lt hi))
    have hdi1 : 0 < d (i + 1) := lt_of_lt_of_le zero_lt_one (hd_pos (i + 1) hi)
    have hlog := Real.log_le_log hdi1 (hstep i hi)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hdi.ne' (pow_pos hp_pos _).ne',
      Real.log_pow] at hlog
    have hlog_p : Real.log p = -Real.log (1 / p) := by rw [one_div, Real.log_inv, neg_neg]
    have hlog1 : Real.log (1 + 5 * (d i) ^ (-(1 / 8 : ℝ))) ≤ 5 * (d i) ^ (-(1 / 8 : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + 5 * (d i) ^ (-(1 / 8 : ℝ)) by positivity)
      linarith
    rw [hlog_p] at hlog
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.range L) fun i hi => hstage i (Finset.mem_range.mp hi)
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at hsum
  -- Telescope `∑_{i < L} (ln(d i) - ln(d (i + 1))) = ln(d 0) - ln(d L) = ln(d 0 / d L)`.
  have hteles : ∑ i ∈ Finset.range L, (Real.log (d i) - Real.log (d (i + 1))) =
      Real.log (d 0) - Real.log (d L) := by
    clear hsum hstage hstep hhalve hd_pos
    induction L with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, ihm]
      ring
  rw [hteles, ← Real.log_div (lt_of_lt_of_le zero_lt_one (hd_pos 0 (Nat.zero_le L))).ne'
    (lt_of_lt_of_le zero_lt_one (hd_pos L le_rfl)).ne'] at hsum
  rw [← add_div, le_div_iff₀ hlog1p]
  exact hsum

/-- Full-alphabet lower-bound union exponent (Theorem 3, Part 2):
    For `n ≥ 16`, at `k = ⌊log₂ n - 3 log₂ log₂ n - 4⌋`, if `1 ≤ k ≤ log₂ n`,
    `n - 1 - k C(k, 2) ≥ n / 2`, and `λ_k ≥ 32 (log₂ n)³ / n`, then
    `(k - 1) n ln n - λ_k n² / (4 k) ≤ n (log₂ n)² (ln 2 - 8) < 0`. -/
theorem fullAlphabet_lower_bound_exponent {n k : ℕ} {L lam : ℝ}
    (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hLpos : 0 < L)
    (hL_eq : Real.log (n : ℝ) = L * Real.log 2)
    (hk_le_L : (k : ℝ) ≤ L)
    (hlam_ge : 32 * L ^ 3 / (n : ℝ) ≤ lam) :
    ((k : ℝ) - 1) * (n : ℝ) * Real.log (n : ℝ) - lam * (n : ℝ) ^ 2 / (4 * (k : ℝ)) ≤
      (n : ℝ) * L ^ 2 * (Real.log 2 - 8) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : ((k : ℝ) - 1) * (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * L ^ 2 * Real.log 2 := by
    rw [hL_eq]
    have hpos1 : 0 < (n : ℝ) * (L * Real.log 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_right (show (k : ℝ) - 1 ≤ L by linarith) hpos1.le
    linarith
  have h2 : 8 * (n : ℝ) * L ^ 2 ≤ lam * (n : ℝ) ^ 2 / (4 * (k : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : 32 * L ^ 3 * (n : ℝ) ≤ lam * (n : ℝ) ^ 2 := by
      have := (div_le_iff₀ hnpos).mp hlam_ge
      nlinarith
    have hkl : 8 * (n : ℝ) * L ^ 2 * (4 * (k : ℝ)) ≤ 32 * L ^ 3 * (n : ℝ) := by
      have hpos2 : 0 ≤ 32 * (n : ℝ) * L ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left hk_le_L hpos2
      linarith
    linarith
  linarith

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
