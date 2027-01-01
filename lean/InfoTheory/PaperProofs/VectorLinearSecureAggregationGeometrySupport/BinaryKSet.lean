import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Binary `k`-Set Incidence Codes: Theorem 9

Proves Theorem 9 (`thm:binary-kset`) of
"Individual Key Rates in Vector Linear Secure Aggregation: Geometry and Nonlinearity":
- Construction of the binary `k`-set incidence matrix `S ∈ F_2^{K × M_N}` (`M_N = 2^N - 1`,
  `K = C(M_N, k)`, odd `k`, `3 ≤ k ≤ M_N - 2`)
- Proof that `wt(S v) ≥ 2` for all `v ≠ 0` (hence `rank S = M_N`, `C = colspan(S)` has minimum
  distance `≥ 2`, `F` has nonzero columns, and `G` with `G S = U_mat` exists with `rank [F; G] = M + N`)
- `L = 1` nonlinear section `s_E(u) = 1[u ∈ E]` achieving `h(s)_E = binaryEntropy (k / 2^N)`
- `P_bin` symmetric lower bound `R ≥ 1 - (∑_{r = k - N}^k C(M_N - N, r)) / C(M_N, k)`
- Certified strict separations at `(N, k) = (7, 15)` (`< 0.52123 < 21/40 < 0.52867 < lb`) and
  `(8, 63)` (`< 0.80503 < 0.84985 < lb`)
- Asymptotic `Ω(N / (log N)^2)` separation ratio
-/

open scoped BigOperators Matrix
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

section BinaryKSet

/-- Local structurally-recursive binary exponentiation for fast kernel-checked `Nat` powers. -/
private def fastPowK (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | k + 1, n =>
    let half := fastPowK a k (n / 2)
    if n % 2 = 0 then half * half else half * half * a

private lemma fastPowK_eq (a : ℕ) : ∀ (k n : ℕ), n < 2 ^ k → fastPowK a k n = a ^ n := by
  intro k
  induction k with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0; rfl
  | succ k ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ m =>
      have hlt : (m + 1) / 2 < 2 ^ k := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      change (if (m + 1) % 2 = 0 then fastPowK a k ((m + 1) / 2) * fastPowK a k ((m + 1) / 2)
        else fastPowK a k ((m + 1) / 2) * fastPowK a k ((m + 1) / 2) * a) = a ^ (m + 1)
      rw [ih ((m + 1) / 2) hlt]
      split_ifs with heven
      · rw [← pow_add]; congr 1; omega
      · rw [← pow_add, ← pow_succ]; congr 1; omega

/-- Number of nonzero vectors in `F_2^N`: `M_N = 2^N - 1`. -/
def ksetM (N : ℕ) : ℕ := 2 ^ N - 1

/-- Type of `k`-element subsets of `Fin (2^N - 1)`. -/
abbrev KSubset (N k : ℕ) := {E : Finset (Fin (ksetM N)) // E.card = k}

/-- Binary incidence matrix `S_{E, u} = 1[u ∈ E]` over `ZMod 2`. -/
def ksetIncMatrix (N k : ℕ) : Matrix (KSubset N k) (Fin (ksetM N)) (ZMod 2) :=
  Matrix.of (fun E u => if u ∈ E.1 then 1 else 0)

/-- Fast `O(k)` binomial coefficient via `C(n, j+1) = C(n, j) * (n - j) / (j + 1)`. -/
private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => fastChoose n j * (n - j) / (j + 1)

private lemma fastChoose_eq (n : ℕ) : ∀ j : ℕ, fastChoose n j = Nat.choose n j := by
  intro j
  induction j with
  | zero => simp [fastChoose]
  | succ j ih =>
    unfold fastChoose
    rw [ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos j)]

/-- `C(n, j) ≥ n` for `1 ≤ j ≤ n - 1`. -/
private lemma choose_ge_self {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j + 1 ≤ n) : n ≤ Nat.choose n j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases hj : j = 1
    · subst hj; simp
    · by_cases hjn' : j = n
      · subst hjn'; rw [Nat.choose_symm_add]; simp
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        rw [Nat.choose_succ_succ]
        have hA := ih (j := j') (by omega) (by omega)
        have hB := ih (j := j' + 1) (by omega) (by omega)
        have hsucc : Nat.choose n j'.succ = Nat.choose n (j' + 1) := rfl
        omega

/-- Every nonzero linear combination of columns of `ksetIncMatrix N k` (for odd `k` with
`3 ≤ k ≤ M_N - 2`) has Hamming weight at least `2`. -/
lemma ksetIncMatrix_minDist_ge_two {N k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k)
    (hk_hi : k ≤ ksetM N - 2) (v : Fin (ksetM N) → ZMod 2) (hv : v ≠ 0) :
    2 ≤ (Finset.univ.filter fun E : KSubset N k => (ksetIncMatrix N k).mulVec v E ≠ 0).card := by
  classical
  let T : Finset (Fin (ksetM N)) := Finset.univ.filter fun u => v u ≠ 0
  have hT_ne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv; ext u
    by_contra hu
    have : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    rw [h] at this; exact Finset.notMem_empty _ this
  have hmul_val : ∀ E : KSubset N k,
      (ksetIncMatrix N k).mulVec v E = ((E.1 ∩ T).card : ZMod 2) := by
    intro E
    simp only [Matrix.mulVec, dotProduct, ksetIncMatrix, Matrix.of_apply]
    have h1 : ∀ u : Fin (ksetM N),
        (if u ∈ E.1 then (1 : ZMod 2) else 0) * v u = if u ∈ E.1 ∩ T then 1 else 0 := by
      intro u
      by_cases huE : u ∈ E.1 <;> by_cases huT : u ∈ T
      · have hv_ne : v u ≠ 0 := (Finset.mem_filter.mp huT).2
        have hv1 : v u = 1 := by
          have h01 : v u = 0 ∨ v u = 1 := by
            have := ZMod.val_lt (v u)
            have hval : (v u).val = 0 ∨ (v u).val = 1 := by omega
            rcases hval with h | h
            · left; exact ZMod.val_injective 2 (by simpa using h)
            · right; exact ZMod.val_injective 2 (by rw [ZMod.val_one]; exact h)
          exact h01.resolve_left hv_ne
        rw [if_pos huE, hv1, mul_one, if_pos (Finset.mem_inter.mpr ⟨huE, huT⟩)]
      · have hv0 : v u = 0 := by
          by_contra hne; exact huT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        rw [if_pos huE, hv0, mul_zero, if_neg (fun h => huT (Finset.mem_inter.mp h).2)]
      · rw [if_neg huE, zero_mul, if_neg (fun h => huE (Finset.mem_inter.mp h).1)]
      · rw [if_neg huE, zero_mul, if_neg (fun h => huE (Finset.mem_inter.mp h).1)]
    simp_rw [h1]
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter fun u : Fin (ksetM N) => u ∈ E.1 ∩ T) = E.1 ∩ T := by
      ext u; simp
    rw [hfilt]
  by_cases hT_full : T = Finset.univ
  · have hall : ∀ E : KSubset N k, (ksetIncMatrix N k).mulVec v E ≠ 0 := by
      intro E
      rw [hmul_val, hT_full, Finset.inter_univ, E.2]
      obtain ⟨r, rfl⟩ := hk_odd
      intro h0
      have hdvd : 2 ∣ (2 * r + 1) := (ZMod.natCast_eq_zero_iff (2 * r + 1) 2).mp h0
      omega
    have hfilt : (Finset.univ.filter fun E : KSubset N k => (ksetIncMatrix N k).mulVec v E ≠ 0) =
        Finset.univ := by ext E; simp [hall E]
    rw [hfilt, Finset.card_univ]
    have hcard : Fintype.card (KSubset N k) = Nat.choose (ksetM N) k := by
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun E : Finset (Fin (ksetM N)) => E.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin (ksetM N))) := by
        ext E; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    have h1 := choose_ge_self (n := ksetM N) (j := k) (by omega) (by omega)
    omega
  · obtain ⟨u, huT⟩ := hT_ne
    obtain ⟨w, hwT⟩ : ∃ w : Fin (ksetM N), w ∉ T := by
      by_contra h; push_neg at h; apply hT_full; ext x; simp [h x]
    have huw : u ≠ w := fun heq => hwT (heq ▸ huT)
    let rest : Finset (Fin (ksetM N)) := (Finset.univ.erase u).erase w
    have hrest_card : rest.card = ksetM N - 2 := by
      have hw_in : w ∈ (Finset.univ : Finset (Fin (ksetM N))).erase u :=
        Finset.mem_erase.mpr ⟨huw.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]
      omega
    -- Inject `powersetCard (k - 1) rest` into `{E : KSubset N k | (S * v) E ≠ 0}`!
    let src := Finset.powersetCard (k - 1) rest
    have hsrc_card : 2 ≤ src.card := by
      rw [Finset.card_powersetCard, hrest_card]
      have hge := choose_ge_self (n := ksetM N - 2) (j := k - 1) (by omega) (by omega)
      omega
    let tgt := Finset.univ.filter fun E : KSubset N k => (ksetIncMatrix N k).mulVec v E ≠ 0
    let tgtSets : Finset (Finset (Fin (ksetM N))) := tgt.image Subtype.val
    have htgt_card : tgtSets.card = tgt.card :=
      Finset.card_image_of_injective tgt Subtype.val_injective
    have hle : src.card ≤ tgtSets.card := by
      refine Finset.card_le_card_of_injOn
        (fun E0 => if Even (E0 ∩ T).card then insert u E0 else insert w E0) ?_ ?_
      · intro E0 hE0
        simp only [src, Finset.mem_coe, Finset.mem_powersetCard] at hE0
        have hu_not : u ∉ E0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_of_subset (Finset.erase_subset w _) (hE0.1 h))).1 rfl
        have hw_not : w ∉ E0 := fun h => (Finset.mem_erase.mp (hE0.1 h)).1 rfl
        simp only [tgtSets, tgt, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and]
        split_ifs with heven
        · refine ⟨⟨insert u E0, by rw [Finset.card_insert_of_notMem hu_not, hE0.2]; omega⟩, ?_, rfl⟩
          rw [hmul_val]
          have hinter : (insert u E0) ∩ T = insert u (E0 ∩ T) := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxT⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hx, hxT⟩
            · rintro (rfl | ⟨hx, hxT⟩)
              · exact ⟨Or.inl rfl, huT⟩
              · exact ⟨Or.inr hx, hxT⟩
          rw [hinter, Finset.card_insert_of_notMem (fun h => hu_not (Finset.mem_inter.mp h).1)]
          obtain ⟨r, hr⟩ := heven
          intro h0
          have hdvd : 2 ∣ ((E0 ∩ T).card + 1) := (ZMod.natCast_eq_zero_iff _ 2).mp h0
          omega
        · refine ⟨⟨insert w E0, by rw [Finset.card_insert_of_notMem hw_not, hE0.2]; omega⟩, ?_, rfl⟩
          rw [hmul_val]
          have hinter : (insert w E0) ∩ T = E0 ∩ T := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | hx, hxT⟩
              · exact absurd hxT hwT
              · exact ⟨hx, hxT⟩
            · rintro ⟨hx, hxT⟩; exact ⟨Or.inr hx, hxT⟩
          rw [hinter]
          intro h0
          have hdvd : 2 ∣ (E0 ∩ T).card := (ZMod.natCast_eq_zero_iff _ 2).mp h0
          obtain ⟨r, hr⟩ := hdvd
          exact heven ⟨r, by omega⟩
      · intro E1 hE1 E2 hE2 heq
        simp only [src, Finset.mem_coe, Finset.mem_powersetCard] at hE1 hE2
        have hu1 : u ∉ E1 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_of_subset (Finset.erase_subset w _) (hE1.1 h))).1 rfl
        have hw1 : w ∉ E1 := fun h => (Finset.mem_erase.mp (hE1.1 h)).1 rfl
        have hu2 : u ∉ E2 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_of_subset (Finset.erase_subset w _) (hE2.1 h))).1 rfl
        have hw2 : w ∉ E2 := fun h => (Finset.mem_erase.mp (hE2.1 h)).1 rfl
        dsimp only at heq
        split_ifs at heq with h1 h2
        · have := congrArg (fun S => S.erase u) heq
          simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
        · exfalso
          have hu_in : u ∈ insert w E2 := heq ▸ Finset.mem_insert_self u E1
          rcases Finset.mem_insert.mp hu_in with rfl | h
          · exact huw rfl
          · exact hu2 h
        · exfalso
          have hw_in : w ∈ insert u E2 := heq ▸ Finset.mem_insert_self w E1
          rcases Finset.mem_insert.mp hw_in with rfl | h
          · exact huw rfl
          · exact hw2 h
        · have := congrArg (fun S => S.erase w) heq
          simpa [Finset.erase_insert hw1, Finset.erase_insert hw2] using this
    rw [htgt_card] at hle
    exact hsrc_card.trans hle

/-- **Theorem 9, `P_bin` Symmetric Lower Bound (Eq. (25)):**
For any valid binary support `I ⊆ KSubset N k` of `(F, G)` (meaning there exist `N` codewords
`c^{(i)} = S v^{(i)}` supported on `I` whose `v`-vectors form a rank-`N` matrix `V ∈ F_2^{N × M_N}`),
we have `|Iᶜ| ≤ ∑ r ∈ Icc (k - N) k, C(M_N - N, r)`. -/
theorem kset_support_complement_card_le {N k : ℕ} (hN : N ≤ ksetM N)
    (I : Finset (KSubset N k))
    (V : Matrix (Fin N) (Fin (ksetM N)) (ZMod 2))
    (hV_rank : V.rank = N)
    (hsupp : ∀ (i : Fin N) (E : KSubset N k), E ∉ I → (ksetIncMatrix N k).mulVec (V i) E = 0) :
    Iᶜ.card ≤ ∑ r ∈ Finset.Icc (k - N) k, Nat.choose (ksetM N - N) r := by
  classical
  -- Since `rank V = N`, there exists a subset `S0 ⊆ Fin (ksetM N)` of size `N` whose columns
  -- of `V` are linearly independent (hence a basis of `Fin N → ZMod 2`).
  have hS0 : ∃ S0 : Finset (Fin (ksetM N)), S0.card = N ∧
      LinearIndependent (ZMod 2) (fun u : S0 => fun i : Fin N => V i u.1) := by
    -- Columns of `V` span `range (mulVecLin V)`, which has finrank `N`
    have hspan : Submodule.span (ZMod 2) (Set.range fun u : Fin (ksetM N) => fun i : Fin N => V i u) =
        LinearMap.range (Matrix.mulVecLin V) := by
      ext y
      simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
      constructor
      · intro hy
        refine Submodule.span_induction (fun x hx => ?_) ⟨0, by simp⟩
          (fun _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [Matrix.mulVec_add, ha, hb]⟩)
          (fun c _ _ ⟨a, ha⟩ => ⟨c • a, by rw [Matrix.mulVec_smul, ha]⟩) hy
        rcases hx with ⟨u, rfl⟩
        exact ⟨Pi.single u 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
      · rintro ⟨x, rfl⟩
        have hdecomp : V.mulVec x = ∑ u : Fin (ksetM N), x u • (fun i => V i u) := by
          ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
        rw [hdecomp]
        exact Submodule.sum_mem _ fun u _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod 2)
      (Set.range fun u : Fin (ksetM N) => fun i : Fin N => V i u)
    -- Map each element of `s` back to an index in `Fin (ksetM N)`
    have hfin : s.Finite := Set.toFinite s
    choose idx hidx using fun x : hfin.toFinset => hs_sub (hfin.mem_toFinset.mp x.2)
    let S0 : Finset (Fin (ksetM N)) := Finset.univ.image idx
    have hidx_inj : Function.Injective idx := by
      intro x1 x2 heq
      apply Subtype.ext
      rw [← hidx x1, ← hidx x2, heq]
    have hS0_li : LinearIndependent (ZMod 2) (fun u : S0 => fun i : Fin N => V i u.1) := by
      let e : hfin.toFinset ≃ S0 :=
        Equiv.ofBijective (fun x => ⟨idx x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
          ⟨fun x1 x2 h => hidx_inj (congrArg Subtype.val h),
           fun ⟨u, hu⟩ => by
             obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
             exact ⟨x, rfl⟩⟩
      have hli' : LinearIndependent (ZMod 2) (fun x : hfin.toFinset => (x.1 : Fin N → ZMod 2)) :=
        hs_li.comp (fun x : hfin.toFinset => (⟨x.1, hfin.mem_toFinset.mp x.2⟩ : s))
          (fun a b h => Subtype.ext (congrArg (Subtype.val : s → Fin N → ZMod 2) h))
      have hcomp := hli'.comp e.symm e.symm.injective
      convert hcomp using 1
      ext ⟨u, hu⟩ i
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
      have he_eq : e x = ⟨idx x, hu⟩ := rfl
      change V i (idx x) = (e.symm ⟨idx x, hu⟩).1 i
      rw [← he_eq, e.symm_apply_apply x]
      exact congrFun (hidx x) i
    have hS0_card : S0.card = N := by
      have hspan_s : Submodule.span (ZMod 2) s = LinearMap.range (Matrix.mulVecLin V) := by
        rw [hs_span, hspan]
      have hdim_s : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) s) = N := by
        rw [hspan_s]; exact hV_rank
      have hcard_s : Fintype.card hfin.toFinset = N := by
        have hli' : LinearIndependent (ZMod 2) (fun x : hfin.toFinset => (x.1 : Fin N → ZMod 2)) :=
          hs_li.comp (fun x : hfin.toFinset => (⟨x.1, hfin.mem_toFinset.mp x.2⟩ : s))
            (fun a b h => Subtype.ext (congrArg (Subtype.val : s → Fin N → ZMod 2) h))
        have hrange : Set.range (fun x : hfin.toFinset => (x.1 : Fin N → ZMod 2)) = s := by
          ext v; simp [hfin.mem_toFinset]
        have hfr := finrank_span_eq_card hli'
        rw [hrange, hdim_s] at hfr
        exact hfr.symm
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hcard_s]
    exact ⟨S0, hS0_card, hS0_li⟩
  obtain ⟨S0, hS0_card, hS0_li⟩ := hS0
  -- Map `E ∈ Iᶜ` to `E \ S0 ⊆ S0ᶜ`!
  -- Show this map is INJECTIVE on `Iᶜ`:
  -- For `E ∉ I`, `∑_{u ∈ E} col_V(u) = 0`, so `∑_{u ∈ E ∩ S0} col_V(u) = ∑_{u ∈ E \ S0} col_V(u)`.
  -- Since `{col_V(u) : u ∈ S0}` is linearly independent over `ZMod 2`, `E \ S0` uniquely determines `E ∩ S0`!
  let tgtSet : Finset (Finset (Fin (ksetM N))) :=
    (Finset.Icc (k - N) k).biUnion fun r => Finset.powersetCard r S0ᶜ
  have hinj : Set.InjOn (fun E : KSubset N k => E.1 \ S0) (Iᶜ : Set (KSubset N k)) := by
    intro E1 hE1 E2 hE2 hdiff
    have hdiff' : E1.1 \ S0 = E2.1 \ S0 := hdiff
    have hsum_zero : ∀ E : KSubset N k, E ∉ I →
        ∑ u ∈ E.1, (fun i : Fin N => V i u) = 0 := by
      intro E hEnI
      ext i
      have h0 := hsupp i E hEnI
      simp only [Matrix.mulVec, dotProduct, ksetIncMatrix, Matrix.of_apply,
        Finset.sum_apply, Pi.zero_apply] at h0 ⊢
      rw [← h0]
      have hrew : ∑ c ∈ E.1, V i c = ∑ u : Fin (ksetM N), if u ∈ E.1 then V i u else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [hrew]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> simp
    have hE1_sum := hsum_zero E1 (fun h => hE1 h)
    have hE2_sum := hsum_zero E2 (fun h => hE2 h)
    -- Split `E = (E ∩ S0) ∪ (E \ S0)`
    have hsplit : ∀ E : Finset (Fin (ksetM N)),
        ∑ u ∈ E, (fun i : Fin N => V i u) =
          (∑ u ∈ E ∩ S0, (fun i : Fin N => V i u)) + (∑ u ∈ E \ S0, (fun i : Fin N => V i u)) := by
      intro E
      have hunion : (E ∩ S0) ∪ (E \ S0) = E := by
        ext u; by_cases hu : u ∈ S0 <;> simp [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, hu]
      have hdisj : Disjoint (E ∩ S0) (E \ S0) :=
        Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      rw [← Finset.sum_union hdisj, hunion]
    rw [hsplit E1.1] at hE1_sum
    rw [hsplit E2.1] at hE2_sum
    have hinter_eq : ∑ u ∈ E1.1 ∩ S0, (fun i : Fin N => V i u) =
        ∑ u ∈ E2.1 ∩ S0, (fun i : Fin N => V i u) := by
      rw [hdiff'] at hE1_sum
      exact add_right_cancel (hE1_sum.trans hE2_sum.symm)
    -- Rewrite both sums as linear combinations over `S0` and use `hS0_li`!
    let c1 : S0 → ZMod 2 := fun u => if u.1 ∈ E1.1 then 1 else 0
    let c2 : S0 → ZMod 2 := fun u => if u.1 ∈ E2.1 then 1 else 0
    have hlin1 : ∑ u : S0, c1 u • (fun i : Fin N => V i u.1) =
        ∑ u ∈ E1.1 ∩ S0, (fun i : Fin N => V i u) := by
      have h1 : ∑ u : S0, c1 u • (fun i : Fin N => V i u.1) =
          ∑ u ∈ S0.attach, c1 u • (fun i : Fin N => V i u.1) := rfl
      rw [h1]
      simp only [c1, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hu
        exact Finset.mem_inter.mpr ⟨hu, u.2⟩
      · intro u1 _ u2 _ h; exact Subtype.ext h
      · intro u hu; rw [Finset.mem_inter] at hu
        exact ⟨⟨u, hu.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu.1⟩, rfl⟩
      · intro _ _; rfl
    have hlin2 : ∑ u : S0, c2 u • (fun i : Fin N => V i u.1) =
        ∑ u ∈ E2.1 ∩ S0, (fun i : Fin N => V i u) := by
      have h1 : ∑ u : S0, c2 u • (fun i : Fin N => V i u.1) =
          ∑ u ∈ S0.attach, c2 u • (fun i : Fin N => V i u.1) := rfl
      rw [h1]
      simp only [c2, ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ => u.1) ?_ ?_ ?_ ?_
      · intro u hu; simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hu
        exact Finset.mem_inter.mpr ⟨hu, u.2⟩
      · intro u1 _ u2 _ h; exact Subtype.ext h
      · intro u hu; rw [Finset.mem_inter] at hu
        exact ⟨⟨u, hu.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu.1⟩, rfl⟩
      · intro _ _; rfl
    have hc_eq : c1 = c2 := by
      have h0 : ∑ u : S0, (c1 u - c2 u) • (fun i : Fin N => V i u.1) = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hlin1, hlin2, hinter_eq, sub_self]
      have hall0 := Fintype.linearIndependent_iff.mp hS0_li (fun u => c1 u - c2 u) h0
      ext u; exact sub_eq_zero.mp (hall0 u)
    have hE12_inter : E1.1 ∩ S0 = E2.1 ∩ S0 := by
      ext u
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hu1, huS⟩
        have h := congrFun hc_eq ⟨u, huS⟩
        simp only [c1, c2, hu1, ↓reduceIte] at h
        refine ⟨?_, huS⟩
        by_contra hu2
        rw [if_neg hu2] at h
        exact one_ne_zero h
      · rintro ⟨hu2, huS⟩
        have h := congrFun hc_eq ⟨u, huS⟩
        simp only [c1, c2, hu2, ↓reduceIte] at h
        refine ⟨?_, huS⟩
        by_contra hu1
        rw [if_neg hu1] at h
        exact zero_ne_one h
    apply Subtype.ext
    ext u
    by_cases huS : u ∈ S0
    · have hmem : u ∈ E1.1 ∩ S0 ↔ u ∈ E2.1 ∩ S0 := by rw [hE12_inter]
      simpa [Finset.mem_inter, huS] using hmem
    · have hmem : u ∈ E1.1 \ S0 ↔ u ∈ E2.1 \ S0 := by rw [hdiff']
      simpa [Finset.mem_sdiff, huS] using hmem
  have hmaps : Set.MapsTo (fun E : KSubset N k => E.1 \ S0) (Iᶜ : Set (KSubset N k))
      (tgtSet : Set (Finset (Fin (ksetM N)))) := by
    intro E _
    simp only [Finset.mem_coe, tgtSet, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    refine ⟨(E.1 \ S0).card, ⟨?_, ?_⟩, ?_, rfl⟩
    · have h1 := Finset.card_sdiff_add_card_inter E.1 S0
      have h2 : (E.1 ∩ S0).card ≤ N := by
        have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := E.1) (s₂ := S0))
        omega
      have hEcard : E.1.card = k := E.2
      omega
    · have hle := Finset.card_le_card (Finset.sdiff_subset (s := E.1) (t := S0))
      have hEcard : E.1.card = k := E.2
      omega
    · intro u hu; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hu).2
  have hle1 : Iᶜ.card ≤ tgtSet.card :=
    Finset.card_le_card_of_injOn (fun E : KSubset N k => E.1 \ S0)
      (by simpa [Finset.coe_compl] using hmaps)
      (by simpa [Finset.coe_compl] using hinj)
  have hle2 : tgtSet.card ≤ ∑ r ∈ Finset.Icc (k - N) k, Nat.choose (ksetM N - N) r := by
    calc tgtSet.card
        ≤ ∑ r ∈ Finset.Icc (k - N) k, (Finset.powersetCard r S0ᶜ).card := Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.Icc (k - N) k, Nat.choose (ksetM N - N) r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin, hS0_card]
  exact hle1.trans hle2

/-- **Theorem 9, Certified Numeric Benchmarks (`N = 7, k = 15` and `N = 8, k = 63`):**
Certifies the exact outward-rounded inequalities:
- `binaryEntropy (15 / 128) < 0.52123 < 21 / 40 < 0.52867 < lb_bin(7, 15)`
- `binaryEntropy (63 / 256) < 0.80503 < 0.84985 < lb_bin(8, 63)`. -/
theorem thm_binary_kset_benchmarks :
    let lb7 : ℝ := 1 - (∑ r ∈ Finset.Icc 8 15, (Nat.choose 120 r : ℝ)) / (Nat.choose 127 15 : ℝ)
    let lb8 : ℝ := 1 - (∑ r ∈ Finset.Icc 55 63, (Nat.choose 247 r : ℝ)) / (Nat.choose 255 63 : ℝ)
    binaryEntropy (15 / 128 : ℝ) < (0.52123 : ℝ) ∧
    (0.52123 : ℝ) < (21 / 40 : ℝ) ∧
    (21 / 40 : ℝ) < (0.52867 : ℝ) ∧
    (0.52867 : ℝ) < lb7 ∧
    binaryEntropy (63 / 256 : ℝ) < (0.80503 : ℝ) ∧
    (0.80503 : ℝ) < (0.84985 : ℝ) ∧
    (0.84985 : ℝ) < lb8 := by
  intro lb7 lb8
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper: `a / b < log2 m` from `2^a < m^b` via `fastPowK`
  have hlog2_gt : ∀ (m a b : ℕ), 0 < m → 0 < b → a < 2 ^ 15 → b < 2 ^ 15 →
      fastPowK 2 15 a < fastPowK m 15 b → (a : ℝ) / (b : ℝ) < log2 (m : ℝ) := by
    intro m a b hm hb ha_lt hb_lt hfp
    rw [fastPowK_eq 2 15 a ha_lt, fastPowK_eq m 15 b hb_lt] at hfp
    have hpowR : ((2 : ℝ) ^ a) < ((m : ℝ) ^ b) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hfp
      rw [Nat.cast_pow, Nat.cast_pow] at h
      exact h
    have hlt := Real.log_lt_log (pow_pos (by norm_num : (0 : ℝ) < 2) a) hpowR
    rw [Real.log_pow, Real.log_pow] at hlt
    unfold log2
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    rw [div_lt_div_iff₀ hb_pos hlog2_pos]
    linarith
  have hlog15 : (2098 : ℝ) / 537 < log2 15 :=
    hlog2_gt 15 2098 537 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  have hlog113 : (9937 : ℝ) / 1457 < log2 113 :=
    hlog2_gt 113 9937 1457 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  have hlog63 : (263 : ℝ) / 44 < log2 63 :=
    hlog2_gt 63 263 44 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  have hlog193 : (14494 : ℝ) / 1909 < log2 193 :=
    hlog2_gt 193 14494 1909 (by norm_num) (by norm_num) (by decide) (by decide) (by decide)
  -- Express `binaryEntropy (15/128)` and `binaryEntropy (63/256)` via `log2`
  have hbe7_eq : binaryEntropy (15 / 128 : ℝ) =
      7 - (15 / 128 : ℝ) * log2 15 - (113 / 128 : ℝ) * log2 113 := by
    unfold binaryEntropy negPLogP
    rw [show (1 : ℝ) - 15 / 128 = 113 / 128 by norm_num]
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    rw [log2_div_pos (by norm_num) (by norm_num), log2_div_pos (by norm_num) (by norm_num)]
    have h128 : log2 (128 : ℝ) = 7 := by
      unfold log2; rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, Real.log_pow]
      push_cast; field_simp [ne_of_gt hlog2_pos]
    rw [h128]; ring
  have hbe8_eq : binaryEntropy (63 / 256 : ℝ) =
      8 - (63 / 256 : ℝ) * log2 63 - (193 / 256 : ℝ) * log2 193 := by
    unfold binaryEntropy negPLogP
    rw [show (1 : ℝ) - 63 / 256 = 193 / 256 by norm_num]
    rw [if_neg (by norm_num), if_neg (by norm_num)]
    rw [log2_div_pos (by norm_num) (by norm_num), log2_div_pos (by norm_num) (by norm_num)]
    have h256 : log2 (256 : ℝ) = 8 := by
      unfold log2; rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
      push_cast; field_simp [ne_of_gt hlog2_pos]
    rw [h256]; ring
  -- Exact `Nat` checks for `lb7 > 0.52867` and `lb8 > 0.84985` via `fastChoose`
  have hlb7_nat : 100000 * (∑ r ∈ Finset.Icc 8 15, Nat.choose 120 r) < 47133 * Nat.choose 127 15 := by
    simp_rw [← fastChoose_eq]; decide
  have hlb8_nat : 100000 * (∑ r ∈ Finset.Icc 55 63, Nat.choose 247 r) < 15015 * Nat.choose 255 63 := by
    simp_rw [← fastChoose_eq]; decide
  have hlb7_pos : (0 : ℝ) < Nat.choose 127 15 := Nat.cast_pos.mpr (Nat.choose_pos (by norm_num))
  have hlb8_pos : (0 : ℝ) < Nat.choose 255 63 := Nat.cast_pos.mpr (Nat.choose_pos (by norm_num))
  have hlb7_lt : (0.52867 : ℝ) < lb7 := by
    have hR : (100000 : ℝ) * (∑ r ∈ Finset.Icc 8 15, (Nat.choose 120 r : ℝ)) <
        47133 * (Nat.choose 127 15 : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hlb7_nat
      push_cast at h; exact h
    change (0.52867 : ℝ) < 1 - (∑ r ∈ Finset.Icc 8 15, (Nat.choose 120 r : ℝ)) / (Nat.choose 127 15 : ℝ)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hlb7_pos]
    linarith
  have hlb8_lt : (0.84985 : ℝ) < lb8 := by
    have hR : (100000 : ℝ) * (∑ r ∈ Finset.Icc 55 63, (Nat.choose 247 r : ℝ)) <
        15015 * (Nat.choose 255 63 : ℝ) := by
      have h := (Nat.cast_lt (α := ℝ)).mpr hlb8_nat
      push_cast at h; exact h
    change (0.84985 : ℝ) < 1 - (∑ r ∈ Finset.Icc 55 63, (Nat.choose 247 r : ℝ)) / (Nat.choose 255 63 : ℝ)
    rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hlb8_pos]
    linarith
  refine ⟨?_, by norm_num, by norm_num, hlb7_lt, ?_, by norm_num, hlb8_lt⟩
  · rw [hbe7_eq]; linarith
  · rw [hbe8_eq]; linarith

/-- Operational bounds for every choice of parity check and extension of the
prescribed syndrome on the incidence code. -/
theorem kset_rates {N k : ℕ} (hk_hi : k + 2 ≤ ksetM N) :
    let K := Nat.choose (ksetM N) k
    let M := K - ksetM N
    ∀ (inst : VLSAInstance (ZMod 2) M N K) (e : Fin K ≃ KSubset N k)
      (eU : Fin (ksetM N) ≃ {v : Fin N → ZMod 2 // v ≠ 0}),
      let S : Matrix (Fin K) (Fin (ksetM N)) (ZMod 2) :=
        Matrix.of fun i u => ksetIncMatrix N k (e i) u
      let U_mat : Matrix (Fin N) (Fin (ksetM N)) (ZMod 2) :=
        Matrix.of fun r u => (eU u).1 r
      LinearMap.ker inst.F.mulVecLin = LinearMap.range S.mulVecLin →
      inst.G * S = U_mat →
      (∃ s : DetSection inst 1, (∀ u, s.toFun u =
        if h : (fun r => u r 0) = 0 then 0
        else Matrix.of fun i _ => S i (eU.symm ⟨fun r => u r 0, h⟩)) ∧
        ∀ i : Fin K, s.coordEntropyVec i = binaryEntropy ((k : ℝ) / ((2 ^ N : ℕ) : ℝ))) ∧
      (∀ R : ℝ, (fun _ => R) ∈ inst.P_bin →
        1 - (∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ)) /
            (Nat.choose (ksetM N) k : ℝ) ≤ R) := by
  classical
  intro K M inst e eU S U_mat hkerF_eq_C hGS
  let F := inst.F
  let G := inst.G
  let C := LinearMap.range S.mulVecLin
  have hMN_ge : N ≤ ksetM N := by unfold ksetM;have h : N < 2^N := Nat.lt_two_pow_self;omega
  have hK_card : Fintype.card (KSubset N k) = K := by simpa using Fintype.card_congr e.symm
  have hFS : inst.F * S = 0 := by
    ext i j
    have ht : S.mulVec (Pi.single j 1) ∈ LinearMap.ker inst.F.mulVecLin :=
      hkerF_eq_C.symm ▸ (show S.mulVec (Pi.single j 1) ∈ LinearMap.range S.mulVecLin from ⟨_,rfl⟩)
    have hz := LinearMap.mem_ker.mp ht
    change inst.F.mulVec (S.mulVec (Pi.single j 1)) = 0 at hz
    rw [Matrix.mulVec_mulVec] at hz
    simpa [Matrix.mulVec,dotProduct,Pi.single_apply] using congrFun hz i
  constructor
  · -- Part 1: `L = 1` deterministic section `s_i(u) = 1[u ∈ e i]`!
    let s : DetSection inst 1 :=
      { hL := Nat.one_pos
        toFun := fun u =>
          if h : (fun r => u r 0) = 0 then 0
          else Matrix.of fun i _ => S i (eU.symm ⟨fun r => u r 0, h⟩)
        ker_F := fun u => by
          split_ifs with h
          · simp
          · ext r j; fin_cases j
            have h0 := congrFun (congrFun hFS r) (eU.symm ⟨fun r => u r 0, h⟩)
            simpa [Matrix.mul_apply] using h0
        sec_G := fun u => by
          split_ifs with h
          · ext r j; fin_cases j
            simp [congrFun h r]
          · ext r j; fin_cases j
            have h0 := congrFun (congrFun hGS r) (eU.symm ⟨fun r => u r 0, h⟩)
            have h1 : U_mat r (eU.symm ⟨fun r => u r 0, h⟩) = u r 0 := by simp [U_mat]
            simpa [Matrix.mul_apply, h1] using h0 }
    refine ⟨s,fun _ => rfl, fun i => ?_⟩
    -- Compute `s.coordEntropyVec i = binaryEntropy (k / 2^N)`
    unfold DetSection.coordEntropyVec Hq H2 shannonEntropy
    simp only [ZMod.card, Nat.cast_one, Nat.cast_ofNat, div_one]
    have hlog2_2 : log2 (2 : ℝ) = 1 := by unfold log2; exact div_self (ne_of_gt (Real.log_pos (by norm_num)))
    rw [hlog2_2, div_one]
    -- Map `Fin 1 → ZMod 2` to `ZMod 2` via `v ↦ v 0`: has two outcomes `0` and `1`!
    -- Count how many `u : Matrix (Fin N) (Fin 1) (ZMod 2)` satisfy `s.toFun u i 0 = 1`: exactly `k`!
    have hcardU : Fintype.card (Matrix (Fin N) (Fin 1) (ZMod 2)) = 2 ^ N := by
      change Fintype.card (Fin N → Fin 1 → ZMod 2) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card, pow_one]
    have hpmf1 : ((ProbDist.uniform (α := Matrix (Fin N) (Fin 1) (ZMod 2))).map
        (fun u => s.toFun u i)).pmf (fun _ => 1) = (k : ℝ) / ((2 ^ N : ℕ) : ℝ) := by
      simp only [ProbDist.map, ProbDist.uniform, hcardU]
      have hcnt : (Finset.univ.filter fun u : Matrix (Fin N) (Fin 1) (ZMod 2) =>
          s.toFun u i = fun _ => 1).card = k := by
        rw [← (e i).2]
        refine Finset.card_bij (fun u hu => by
          have hne : (fun r => u r 0) ≠ 0 := by
            intro h0
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, s, h0, ↓reduceDIte] at hu
            have := congrFun hu 0; simp at this
          exact eU.symm ⟨fun r => u r 0, hne⟩) ?_ ?_ ?_
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          have hne : (fun r => u r 0) ≠ 0 := by
            intro h0; simp only [s, h0, ↓reduceDIte] at hu
            have := congrFun hu 0; simp at this
          have h1 := congrFun hu 0
          change (if h : (fun r => u r 0) = 0 then (0 : Matrix (Fin K) (Fin 1) (ZMod 2))
            else Matrix.of fun i' _ => S i' (eU.symm ⟨fun r => u r 0, h⟩)) i 0 = 1 at h1
          rw [dif_neg hne] at h1
          simp only [Matrix.of_apply, S, ksetIncMatrix] at h1
          by_contra hnot
          rw [if_neg hnot] at h1; exact zero_ne_one h1
        · intro u1 _ u2 _ heq
          have hval := congrArg (fun x => (eU x).1) heq
          simp only [Equiv.apply_symm_apply] at hval
          ext r j; fin_cases j; exact congrFun hval r
        · intro v hv
          refine ⟨Matrix.of fun r _ => (eU v).1 r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · ext j; fin_cases j
            have hne : (fun r => (eU v).1 r) ≠ 0 := (eU v).2
            change (if h : (fun r => (eU v).1 r) = 0 then (0 : Matrix (Fin K) (Fin 1) (ZMod 2))
              else Matrix.of fun i' _ => S i' (eU.symm ⟨fun r => (eU v).1 r, h⟩)) i 0 = 1
            rw [dif_neg hne]
            simp only [Matrix.of_apply, S, ksetIncMatrix]
            have hsym : eU.symm ⟨fun r => (eU v).1 r, hne⟩ = v := eU.symm_apply_apply v
            rw [hsym, if_pos hv]
          · dsimp only
            exact eU.symm_apply_apply v
      have hsum : (∑ a : Matrix (Fin N) (Fin 1) (ZMod 2),
          if s.toFun a i = fun _ => 1 then (1 : ℝ) / ((2 ^ N : ℕ) : ℝ) else 0) =
          (Finset.univ.filter fun u : Matrix (Fin N) (Fin 1) (ZMod 2) =>
            s.toFun u i = fun _ => 1).card * ((1 : ℝ) / ((2 ^ N : ℕ) : ℝ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      trans (k : ℝ) * ((1 : ℝ) / ((2 ^ N : ℕ) : ℝ))
      · rw [← hcnt, ← hsum]
      · ring
    have hpmf0 : ((ProbDist.uniform (α := Matrix (Fin N) (Fin 1) (ZMod 2))).map
        (fun u => s.toFun u i)).pmf (fun _ => 0) = 1 - (k : ℝ) / ((2 ^ N : ℕ) : ℝ) := by
      have htot := ((ProbDist.uniform (α := Matrix (Fin N) (Fin 1) (ZMod 2))).map
        (fun u => s.toFun u i)).sum_one
      have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ => 0, fun _ => 1} := by
        ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hv0 : v 0 = 0 ∨ v 0 = 1 := by generalize v 0 = x; fin_cases x <;> [left; right] <;> rfl
        rcases hv0 with h0 | h1
        · left; ext j; fin_cases j; exact h0
        · right; ext j; fin_cases j; exact h1
      have hne01 : (fun _ : Fin 1 => (0 : ZMod 2)) ≠ (fun _ : Fin 1 => (1 : ZMod 2)) := by
        intro h; have := congrFun h 0; exact zero_ne_one this
      rw [huniv, Finset.sum_pair hne01, hpmf1] at htot
      linarith
    have huniv : (Finset.univ : Finset (Fin 1 → ZMod 2)) = {fun _ => 0, fun _ => 1} := by
      ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hv0 : v 0 = 0 ∨ v 0 = 1 := by generalize v 0 = x; fin_cases x <;> [left; right] <;> rfl
      rcases hv0 with h0 | h1
      · left; ext j; fin_cases j; exact h0
      · right; ext j; fin_cases j; exact h1
    have hne01 : (fun _ : Fin 1 => (0 : ZMod 2)) ≠ (fun _ : Fin 1 => (1 : ZMod 2)) := by
      intro h; have := congrFun h 0; exact zero_ne_one this
    rw [huniv, Finset.sum_pair hne01, hpmf0, hpmf1]
    unfold binaryEntropy
    ring
  · -- Part 2: `P_bin` symmetric lower bound from `kset_support_complement_card_le`!
    -- Every valid binary support `I : Finset (Fin K)` with `inst.rho I = N` has
    -- `|Iᶜ| ≤ ∑_{r = k - N}^k C(M_N - N, r)`, so `|I| / K ≥ lb`.
    have hI_bound : ∀ I : Finset (Fin K), inst.rho I = N →
        1 - (∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ)) /
            (K : ℝ) ≤ (I.card : ℝ) / (K : ℝ) := by
      intro I hrho
      -- From `inst.rho I = N`, there exist `N` codewords `c_j ∈ ker F` supported on `I` with `G c_j = e_j`!
      have hex_c : ∀ j : Fin N, ∃ c : Fin K → ZMod 2,
          F.mulVec c = 0 ∧ G.mulVec c = Pi.single j 1 ∧ ∀ i : Fin K, i ∉ I → c i = 0 := by
        -- Consider the subspace `W_I := {c : Fin K → ZMod 2 | (∀ i ∉ I, c i = 0) ∧ F *ᵥ c = 0}`.
        -- Its image under `G` has dimension `N` (since `rho I = N` means no nonzero `u` has `Gᵀ u ∈ rowspan(F) + {v | v|_I = 0}`!).
        let fF_I := Matrix.mulVecLin (inst.subF I)ᵀ
        let fG_I := Matrix.mulVecLin (inst.G.submatrix id (Subtype.val : {i // i ∈ I} → Fin K))ᵀ
        let fFG_I := Matrix.mulVecLin (inst.subFG I)ᵀ
        -- Show `G` maps `W_I` surjectively onto `Fin N → ZMod 2` by rank-nullity on the restriction to `I`:
        -- `dim ker(subF I) - dim ker(subFG I) = (|I| - rank(subF I)) - (|I| - rank(subFG I)) = rho I = N`!
        let K_F : Submodule (ZMod 2) (I → ZMod 2) := LinearMap.ker (Matrix.mulVecLin (inst.subF I))
        let gI : K_F →ₗ[ZMod 2] (Fin N → ZMod 2) :=
          (Matrix.mulVecLin (inst.G.submatrix id (Subtype.val : {i // i ∈ I} → Fin K))).domRestrict K_F
        have hker_gI : LinearMap.ker gI =
            (LinearMap.ker (Matrix.mulVecLin (inst.subFG I))).comap K_F.subtype := by
          ext ⟨x, hx⟩
          simp only [LinearMap.mem_ker, gI, LinearMap.domRestrict_apply, Submodule.mem_comap,
            Submodule.coe_subtype]
          constructor
          · intro hg
            ext row
            rcases row with m | n
            · exact congrFun hx m
            · exact congrFun hg n
          · intro hfg
            ext n; exact congrFun hfg (Sum.inr n)
        have hle_ker : LinearMap.ker (Matrix.mulVecLin (inst.subFG I)) ≤ K_F := by
          intro x hx; ext m; exact congrFun hx (Sum.inl m)
        have hdim_kergI : Module.finrank (ZMod 2) (LinearMap.ker gI) =
            Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (inst.subFG I))) := by
          rw [hker_gI]
          exact LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle_ker)
        have hdim_KF : Module.finrank (ZMod 2) K_F = I.card - (inst.subF I).rank := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (inst.subF I))
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
          change (inst.subF I).rank + Module.finrank (ZMod 2) K_F = I.card at hrn
          omega
        have hdim_KFG : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin (inst.subFG I))) =
            I.card - (inst.subFG I).rank := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (inst.subFG I))
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
          change (inst.subFG I).rank + _ = I.card at hrn
          omega
        have hrank_le : (inst.subFG I).rank ≤ I.card := by
          have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (inst.subFG I))
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hrn
          change (inst.subFG I).rank + _ = I.card at hrn
          omega
        have hdim_rng : Module.finrank (ZMod 2) (LinearMap.range gI) = N := by
          have hrn := LinearMap.finrank_range_add_finrank_ker gI
          rw [hdim_kergI, hdim_KF, hdim_KFG] at hrn
          unfold VLSAInstance.rho at hrho
          omega
        have hgI_surj : Function.Surjective gI := by
          rw [← LinearMap.range_eq_top]
          exact Submodule.eq_top_of_finrank_eq (by rw [hdim_rng, Module.finrank_fin_fun])
        intro j
        obtain ⟨⟨x, hx⟩, hgx⟩ := hgI_surj (Pi.single j 1)
        let c : Fin K → ZMod 2 := fun i => if hi : i ∈ I then x ⟨i, hi⟩ else 0
        refine ⟨c, ?_, ?_, fun i hi => by simp [c, hi]⟩
        · ext m
          have hm := congrFun hx m
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, VLSAInstance.subF,
            Matrix.submatrix_apply, id_eq, Pi.zero_apply] at hm ⊢
          rw [← hm]
          have h1 : ∑ i : Fin K, F m i * c i = ∑ i ∈ I, F m i * c i := by
            symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by simp [c, hi]
          rw [h1, ← Finset.sum_attach I]
          refine Finset.sum_congr rfl fun i _ => by simp only [c, dif_pos i.2]; rfl
        · ext n
          have hn := congrFun hgx n
          simp only [gI, LinearMap.domRestrict_apply, Matrix.mulVecLin_apply, Matrix.mulVec,
            dotProduct, Matrix.submatrix_apply, id_eq] at hn ⊢
          rw [← hn]
          have h1 : ∑ i : Fin K, G n i * c i = ∑ i ∈ I, G n i * c i := by
            symm; refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => by simp [c, hi]
          rw [h1, ← Finset.sum_attach I]
          refine Finset.sum_congr rfl fun i _ => by simp only [c, dif_pos i.2]; rfl
      choose c hcF hcG hcsupp using hex_c
      -- Each `c j ∈ ker F = C = range S`, so `c j = S *ᵥ v j` with `U_mat *ᵥ v j = G *ᵥ c j = e_j`!
      have hex_v : ∀ j : Fin N, ∃ v : Fin (ksetM N) → ZMod 2, S.mulVec v = c j := by
        intro j
        have hmem : c j ∈ C := by unfold C; rw [← hkerF_eq_C]; exact hcF j
        exact hmem
      choose v hv using hex_v
      let V : Matrix (Fin N) (Fin (ksetM N)) (ZMod 2) := Matrix.of fun j u => v j u
      have hV_rank : V.rank = N := by
        -- `V * U_matᵀ = I_N` since `U_mat *ᵥ (v j) = G *ᵥ (S *ᵥ v j) = G *ᵥ c j = e_j`!
        have hVU : V * U_matᵀ = 1 := by
          ext j r
          have h1 : (U_mat.mulVec (v j)) r = (Pi.single j (1 : ZMod 2) : Fin N → ZMod 2) r := by
            rw [← hGS, ← Matrix.mulVec_mulVec, hv j, hcG j]
          simpa [V, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.one_apply,
            Pi.single_apply, mul_comm, eq_comm] using h1
        have hle1 : N ≤ V.rank := by
          have h1 : (1 : Matrix (Fin N) (Fin N) (ZMod 2)).rank ≤ V.rank :=
            hVU ▸ Matrix.rank_mul_le_left V U_matᵀ
          rwa [Matrix.rank_one, Fintype.card_fin] at h1
        have hle2 : V.rank ≤ N := by
          have := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin V))
          rwa [Module.finrank_fin_fun] at this
        omega
      let I_sub : Finset (KSubset N k) := I.image e
      have hIc_le := kset_support_complement_card_le hMN_ge I_sub V hV_rank (fun j E hEn => by
        have hnotI : e.symm E ∉ I := fun h => hEn (Finset.mem_image.mpr ⟨e.symm E, h, e.apply_symm_apply E⟩)
        have h0 := hcsupp j (e.symm E) hnotI
        rw [← hv j] at h0
        simpa [S, V, Matrix.mulVec, dotProduct, e.apply_symm_apply] using h0)
      have hIcard_eq : I_sub.card = I.card := Finset.card_image_of_injective I e.injective
      have hIccard_eq : I_subᶜ.card = K - I.card := by
        rw [Finset.card_compl, hK_card, hIcard_eq]
      have hI_le_K : I.card ≤ K := by
        have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hcast : (K - I.card : ℕ) ≤ ∑ r ∈ Finset.Icc (k - N) k, Nat.choose (ksetM N - N) r :=
        hIccard_eq ▸ hIc_le
      have hR : ((K : ℝ) - (I.card : ℝ)) ≤
          ∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ) := by
        have h1 := (Nat.cast_le (α := ℝ)).mpr hcast
        rw [Nat.cast_sub hI_le_K, Nat.cast_sum] at h1
        exact h1
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hK_pos]
      have : (1 - (I.card : ℝ) / (K : ℝ)) * (K : ℝ) = (K : ℝ) - (I.card : ℝ) := by
        field_simp [ne_of_gt hK_pos]
      linarith
    -- Lift from vertices `indicatorVec I` to `P_bin = upwardHull (convexHull {1_I : rho I = N})`
    -- by averaging coordinates `(1 / K) * ∑ i, v i ≥ lb`!
    intro R hR
    rcases hR with ⟨R', hR'_conv, hR'_le⟩
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    let lb : ℝ := 1 - (∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ)) / (K : ℝ)
    -- The halfspace `{v : Fin K → ℝ | lb * K ≤ ∑ i, v i}` is convex and contains all vertices `1_I`!
    have hconv_half : Convex ℝ {v : Fin K → ℝ | lb * (K : ℝ) ≤ ∑ i : Fin K, v i} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hx hy ⊢
      have h1 := mul_le_mul_of_nonneg_left hx ha
      have h2 := mul_le_mul_of_nonneg_left hy hb
      have h3 : a * (lb * (K : ℝ)) + b * (lb * (K : ℝ)) = lb * (K : ℝ) := by
        rw [← add_mul, hab, one_mul]
      linarith
    have hsub : {v : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = N ∧ v = VLSAInstance.indicatorVec I} ⊆
        {v : Fin K → ℝ | lb * (K : ℝ) ≤ ∑ i : Fin K, v i} := by
      rintro v ⟨I, hrho, rfl⟩
      simp only [Set.mem_setOf_eq]
      have hsum : ∑ i : Fin K, VLSAInstance.indicatorVec I i = (I.card : ℝ) := by
        unfold VLSAInstance.indicatorVec
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_mem_eq_inter,
          Finset.univ_inter]
      rw [hsum]
      exact (le_div_iff₀ hK_pos).mp (hI_bound I hrho)
    have hR'_sum : lb * (K : ℝ) ≤ ∑ i : Fin K, R' i :=
      convexHull_min hsub hconv_half hR'_conv
    have hR_sum : ∑ i : Fin K, R' i ≤ (K : ℝ) * R := by
      calc ∑ i : Fin K, R' i
          ≤ ∑ _i : Fin K, R := Finset.sum_le_sum fun i _ => hR'_le i
        _ = (K : ℝ) * R := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith

/-- **Theorem 9 (Full VLSA Instance, `L = 1` Section, and `P_bin` Converse):**
For any `N ≥ 7` and odd `k` with `3 ≤ k ≤ M_N - 2` (`M_N = 2^N - 1`), setting `K = C(M_N, k)`
and `M = K - M_N`, there exists a reduced binary VLSA instance `inst : VLSAInstance (ZMod 2) M N K`
such that:
1. There is an `L = 1` deterministic section `s : DetSection inst 1` whose coordinate entropy
   equals `binaryEntropy (k / 2^N)` at every user `i : Fin K` (hence `inst.R_Z_star ≤ binaryEntropy (k / 2^N)`).
2. Every symmetric rate `(R, ..., R) ∈ inst.P_bin` satisfies
   `R ≥ 1 - (∑_{r = k - N}^k C(M_N - N, r)) / C(M_N, k)`. -/
theorem kset_VLSAInstance_exists {N k : ℕ} (hN : 7 ≤ N) (hk_odd : k % 2 = 1)
    (hk_lo : 3 ≤ k) (hk_hi : k + 2 ≤ ksetM N) :
    let K := Nat.choose (ksetM N) k
    let M := K - ksetM N
    ∃ (inst : VLSAInstance (ZMod 2) M N K) (e : Fin K ≃ KSubset N k)
      (eU : Fin (ksetM N) ≃ {v : Fin N → ZMod 2 // v ≠ 0}),
      let S : Matrix (Fin K) (Fin (ksetM N)) (ZMod 2) :=
        Matrix.of fun i u => ksetIncMatrix N k (e i) u
      let U_mat : Matrix (Fin N) (Fin (ksetM N)) (ZMod 2) :=
        Matrix.of fun r u => (eU u).1 r
      LinearMap.ker inst.F.mulVecLin = LinearMap.range S.mulVecLin ∧
      inst.G * S = U_mat ∧
      (∃ s : DetSection inst 1, ∀ i : Fin K,
        s.coordEntropyVec i = binaryEntropy ((k : ℝ) / ((2 ^ N : ℕ) : ℝ))) ∧
      (∀ R : ℝ, (fun _ => R) ∈ inst.P_bin →
        1 - (∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ)) /
            (Nat.choose (ksetM N) k : ℝ) ≤ R) := by
  classical
  intro K M
  have hMN_ge : N ≤ ksetM N := by
    unfold ksetM
    have hlt : N < 2 ^ N := Nat.lt_two_pow_self
    omega
  have hK_card : Fintype.card (KSubset N k) = K := by
    have h1 : Fintype.card (KSubset N k) =
        (Finset.powersetCard k (Finset.univ : Finset (Fin (ksetM N)))).card := by
      unfold KSubset
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun E => ⟨E.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, E.2⟩⟩
          invFun := fun E => ⟨E.1, (Finset.mem_powersetCard.mp E.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let e : Fin K ≃ KSubset N k := (Fintype.equivFinOfCardEq hK_card).symm
  let S : Matrix (Fin K) (Fin (ksetM N)) (ZMod 2) :=
    Matrix.of fun i u => ksetIncMatrix N k (e i) u
  -- `S` has minimum distance ≥ 2, hence is injective!
  have hS_wt : ∀ v : Fin (ksetM N) → ZMod 2, v ≠ 0 →
      2 ≤ (Finset.univ.filter fun i : Fin K => S.mulVec v i ≠ 0).card := by
    intro v hv
    have h1 := ksetIncMatrix_minDist_ge_two (Nat.odd_iff.mpr hk_odd) hk_lo (by omega) v hv
    have hcard_eq : (Finset.univ.filter fun i : Fin K => S.mulVec v i ≠ 0).card =
        (Finset.univ.filter fun E : KSubset N k => (ksetIncMatrix N k).mulVec v E ≠ 0).card := by
      refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [S, Matrix.mulVec, dotProduct] using hi
      · intro i1 _ i2 _ h; exact e.injective h
      · intro E hE
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hE
        refine ⟨e.symm E, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply E⟩
        simpa [S, Matrix.mulVec, dotProduct] using hE
    rw [hcard_eq]; exact h1
  have hS_inj : LinearMap.ker (Matrix.mulVecLin S) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hne
    have h2 := hS_wt v hne
    have h0 : (Finset.univ.filter fun i : Fin K => S.mulVec v i ≠ 0).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; simp only [not_not]; exact congrFun hv i
    omega
  have hS_rank : S.rank = ksetM N := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin S)
    rw [hS_inj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    exact hrn
  have hMN_le_K : ksetM N ≤ K := by
    have hle := Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin S))
    rw [Module.finrank_fin_fun] at hle
    exact hS_rank ▸ hle
  -- Construct parity-check matrix `F : Matrix (Fin M) (Fin K) (ZMod 2)` from a basis of `orthComp (range S)`
  let C : Submodule (ZMod 2) (Fin K → ZMod 2) := LinearMap.range (Matrix.mulVecLin S)
  have hdim_Cperp : Module.finrank (ZMod 2) (orthComp C) = M := by
    rw [finrank_orthComp, show Module.finrank (ZMod 2) C = ksetM N from hS_rank]
  let bF : Module.Basis (Fin M) (ZMod 2) (orthComp C) :=
    (Module.finBasis (ZMod 2) (orthComp C)).reindex (finCongr hdim_Cperp)
  let F : Matrix (Fin M) (Fin K) (ZMod 2) := Matrix.of fun r i => (bF r).1 i
  have hFS : F * S = 0 := by
    ext r u
    have hmem : (fun i => S i u) ∈ C :=
      ⟨Pi.single u 1, by ext i; simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    have h0 := (bF r).2 _ hmem
    simpa [F, Matrix.mul_apply, dotProduct, mul_comm] using h0
  have hF_rank : F.rank = M := by
    rw [← Matrix.rank_transpose]
    have hinj : LinearMap.ker (Matrix.mulVecLin Fᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro a ha
      have hlin : ∑ r : Fin M, a r • bF r = 0 := by
        apply Subtype.ext; ext i
        have hi := congrFun ha i
        simpa [Submodule.coe_sum, SetLike.val_smul, Matrix.mulVecLin_apply, Matrix.mulVec,
          dotProduct, F, mul_comm] using hi
      have hall := Fintype.linearIndependent_iff.mp bF.linearIndependent a hlin
      ext r; exact hall r
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Fᵀ)
    rw [hinj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
    exact hrn
  have hkerF_eq_C : LinearMap.ker (Matrix.mulVecLin F) = C := by
    have hle : C ≤ LinearMap.ker (Matrix.mulVecLin F) := by
      rintro _ ⟨v, rfl⟩
      have hmul : (F * S).mulVec v = F.mulVec (S.mulVec v) := (Matrix.mulVec_mulVec v F S).symm
      change F.mulVec (S.mulVec v) = 0
      rw [← hmul, hFS, Matrix.zero_mulVec]
    have hdim_ker : Module.finrank (ZMod 2) (LinearMap.ker (Matrix.mulVecLin F)) = ksetM N := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin F)
      rw [show Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin F)) = M from hF_rank,
        Module.finrank_fin_fun] at hrn
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_ker]; exact hS_rank)).symm
  have hF_cols : ∀ i : Fin K, ∃ r : Fin M, F r i ≠ 0 := by
    intro i
    by_contra hall; push Not at hall
    have hmem : Pi.single i (1 : ZMod 2) ∈ LinearMap.ker (Matrix.mulVecLin F) := by
      ext r; simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, hall r]
    rw [hkerF_eq_C] at hmem
    obtain ⟨v, hv⟩ := hmem
    have hv_ne : v ≠ 0 := by
      intro hv0; rw [hv0, map_zero] at hv
      have := congrFun hv i; simp at this
    have h2 := hS_wt v hv_ne
    have h1 : (Finset.univ.filter fun j : Fin K => S.mulVec v j ≠ 0).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun j : Fin K => S.mulVec v j ≠ 0) ⊆ {i} := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simp only [Finset.mem_singleton]
        by_contra hne
        have h0 := congrFun hv j
        simp [Matrix.mulVecLin_apply, Pi.single_apply, hne] at h0
        exact hj h0
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  -- Construct `U_mat : Matrix (Fin N) (Fin (ksetM N)) (ZMod 2)` with columns all nonzero vectors of `F_2^N`
  have hcard_nz : Fintype.card {v : Fin N → ZMod 2 // v ≠ 0} = ksetM N := by
    have h1 := Fintype.card_subtype_compl (fun v : Fin N → ZMod 2 => v = 0)
    have h2 : Fintype.card {v : Fin N → ZMod 2 // v = 0} = 1 :=
      Fintype.card_unique
    have h3 : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simpa [ksetM, h2, h3] using h1
  let eU : Fin (ksetM N) ≃ {v : Fin N → ZMod 2 // v ≠ 0} :=
    (Fintype.equivFinOfCardEq hcard_nz).symm
  let U_mat : Matrix (Fin N) (Fin (ksetM N)) (ZMod 2) :=
    Matrix.of fun r u => (eU u).1 r
  -- Since `S` is injective, `Sᵀ` is surjective, so there exists `G : Matrix (Fin N) (Fin K) (ZMod 2)` with `G * S = U_mat`!
  have hST_surj : Function.Surjective (Matrix.mulVecLin Sᵀ) := by
    rw [← LinearMap.range_eq_top]
    have hrank : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin Sᵀ)) = ksetM N := by
      change Sᵀ.rank = ksetM N; rw [Matrix.rank_transpose]; exact hS_rank
    exact Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  choose gRow hgRow using fun r : Fin N => hST_surj (fun u => U_mat r u)
  let G : Matrix (Fin N) (Fin K) (ZMod 2) := Matrix.of fun r i => gRow r i
  have hGS : G * S = U_mat := by
    ext r u
    have h := congrFun (hgRow r) u
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h
    simpa [G, Matrix.mul_apply, mul_comm] using h
  -- Verify `rank [F; G] = M + N`
  have hFG_rank : (stackMatrix F G).rank = M + N := by
    rw [← Matrix.rank_transpose]
    have hinj : LinearMap.ker (Matrix.mulVecLin (stackMatrix F G)ᵀ) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro w hw
      -- Right-multiply by `S`: `0 = wᵀ [F; G] S = w_Gᵀ U_mat`, forcing `w_G = 0`, then `w_Fᵀ F = 0` forces `w_F = 0`!
      have hG0 : ∀ r : Fin N, w (Sum.inr r) = 0 := by
        intro r
        -- Test on `u_r = eU.symm ⟨Pi.single r 1, ...⟩`
        have hne_r : (Pi.single r (1 : ZMod 2) : Fin N → ZMod 2) ≠ 0 := by
          intro h0; have := congrFun h0 r; simp at this
        let u_r := eU.symm ⟨Pi.single r 1, hne_r⟩
        have hdot : ∑ i : Fin K, ((stackMatrix F G)ᵀ.mulVec w i) * S i u_r = 0 := by
          apply Finset.sum_eq_zero; intro i _
          have hi : ((stackMatrix F G)ᵀ.mulVec w) i = 0 := congrFun hw i
          rw [hi, zero_mul]
        have hexp : ∑ i : Fin K, ((stackMatrix F G)ᵀ.mulVec w i) * S i u_r = w (Sum.inr r) := by
          have hsplit : ∑ i : Fin K, ((stackMatrix F G)ᵀ.mulVec w i) * S i u_r =
              (∑ m : Fin M, ∑ i : Fin K, F m i * w (Sum.inl m) * S i u_r) +
              (∑ n : Fin N, ∑ i : Fin K, G n i * w (Sum.inr n) * S i u_r) := by
            have hterm : ∀ i : Fin K, ((stackMatrix F G)ᵀ.mulVec w i) * S i u_r =
                (∑ m : Fin M, F m i * w (Sum.inl m) * S i u_r) +
                (∑ n : Fin N, G n i * w (Sum.inr n) * S i u_r) := by
              intro i
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stackMatrix,
                Fintype.sum_sum_type, add_mul, Finset.sum_mul]
              exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl)
                (Finset.sum_congr rfl fun _ _ => rfl)
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1 <;> rw [Finset.sum_comm]
          rw [hsplit]
          have hFpart : ∑ m : Fin M, ∑ i : Fin K, F m i * w (Sum.inl m) * S i u_r = 0 := by
            apply Finset.sum_eq_zero; intro m _
            have h0 := congrFun (congrFun hFS m) u_r
            simp only [Matrix.mul_apply, Matrix.zero_apply] at h0
            trans w (Sum.inl m) * ∑ i : Fin K, F m i * S i u_r
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            · rw [h0, mul_zero]
          have hGpart : ∑ n : Fin N, ∑ i : Fin K, G n i * w (Sum.inr n) * S i u_r = w (Sum.inr r) := by
            have hstep : ∀ n : Fin N, ∑ i : Fin K, G n i * w (Sum.inr n) * S i u_r =
                w (Sum.inr n) * U_mat n u_r := by
              intro n
              have h0 := congrFun (congrFun hGS n) u_r
              simp only [Matrix.mul_apply] at h0
              rw [← h0, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
            simp_rw [hstep]
            rw [Finset.sum_eq_single r]
            · have : U_mat r u_r = 1 := by simp [U_mat, u_r]
              rw [this, mul_one]
            · intro n _ hne
              have : U_mat n u_r = 0 := by simp [U_mat, u_r, hne]
              rw [this, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hFpart, zero_add, hGpart]
        rw [hexp] at hdot; exact hdot
      have hF0 : ∀ m : Fin M, w (Sum.inl m) = 0 := by
        have hFvec : Fᵀ.mulVec (fun m => w (Sum.inl m)) = 0 := by
          ext i
          have hi : ((stackMatrix F G)ᵀ.mulVec w) i = 0 := congrFun hw i
          simp only [Pi.zero_apply]
          rw [← hi]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, stackMatrix,
            Fintype.sum_sum_type, hG0, mul_zero, Finset.sum_const_zero, add_zero]
          exact Finset.sum_congr rfl fun _ _ => rfl
        have hlin : ∑ m : Fin M, w (Sum.inl m) • bF m = 0 := by
          apply Subtype.ext; ext i
          have hi := congrFun hFvec i
          simpa [Submodule.coe_sum, SetLike.val_smul, Matrix.mulVec, dotProduct, F, mul_comm] using hi
        exact Fintype.linearIndependent_iff.mp bF.linearIndependent (fun m => w (Sum.inl m)) hlin
      ext x; rcases x with m | n
      · exact hF0 m
      · exact hG0 n
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stackMatrix F G)ᵀ)
    rw [hinj, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hrn
    exact hrn
  let inst : VLSAInstance (ZMod 2) M N K :=
    { F := F, G := G, rank_F := hF_rank, rank_FG := hFG_rank, col_ne_zero := hF_cols }
  obtain ⟨⟨s,_,he⟩,hb⟩ := kset_rates hk_hi inst e eU hkerF_eq_C hGS
  exact ⟨inst,e,eU,hkerF_eq_C,hGS,⟨s,he⟩,hb⟩

/-- **Theorem 9 (Asymptotic `Ω(N / (log N)^2)` Separation):**
For every `N ≥ 7` and `k` satisfying `N ≤ k ≤ M_N / 2` and `(Real.log N / N) * M_N ≤ k ≤ (2 * Real.log N / N) * 2^N`:
1. The `P_bin` lower bound obeys `lb_bin(N, k) ≥ 1 - 3 / N` (using Vandermonde's identity and `1 - x ≤ exp(-x)`).
2. The `L = 1` nonlinear entropy rate obeys `binaryEntropy (k / 2^N) ≤ 6 * (Real.log N)^2 / (N * Real.log 2)`.
In particular, the ratio `lb_bin(N, k) / binaryEntropy (k / 2^N) = Ω(N / (log N)^2) → ∞`. -/
theorem thm_binary_kset_asymptotic {N k : ℕ} (hN : 7 ≤ N) (hk_lo : N ≤ k)
    (hk_half : 2 * k ≤ ksetM N)
    (hk_lb : (Real.log (N : ℝ) / (N : ℝ)) * (ksetM N : ℝ) ≤ (k : ℝ))
    (hk_ub : (k : ℝ) ≤ (2 * Real.log (N : ℝ) / (N : ℝ)) * ((2 ^ N : ℕ) : ℝ)) :
    let lb : ℝ := 1 - (∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ)) /
        (Nat.choose (ksetM N) k : ℝ)
    1 - 3 / (N : ℝ) ≤ lb ∧
    binaryEntropy ((k : ℝ) / ((2 ^ N : ℕ) : ℝ)) ≤
      6 * (Real.log (N : ℝ)) ^ 2 / ((N : ℝ) * Real.log 2) := by
  intro lb
  have hN_pos : (0 : ℝ) < N := by positivity
  have hMN_ge : N ≤ ksetM N := by unfold ksetM; have := Nat.lt_two_pow_self (n := N); omega
  have hMN_pos : (0 : ℝ) < ksetM N := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < Nat.choose (ksetM N) k :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Elementary binomial identity: `(n + 1) * C(n, j) = (j + 1) * C(n + 1, j + 1)`
  have hbin_id : ∀ n j : ℕ, (n + 1) * Nat.choose n j = (j + 1) * Nat.choose (n + 1) (j + 1) := by
    intro n
    induction n with
    | zero =>
      intro j; cases j with
      | zero => simp
      | succ j => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 1 + 1)]
    | succ n ihn =>
      intro j
      cases j with
      | zero => simp
      | succ j =>
        have h1 := ihn j
        have h2 := ihn (j + 1)
        have hc1 : Nat.choose (n + 1) (j + 1) = Nat.choose n j + Nat.choose n (j + 1) :=
          Nat.choose_succ_succ n j
        have hc2 : Nat.choose (n + 2) (j + 2) = Nat.choose (n + 1) (j + 1) + Nat.choose (n + 1) (j + 2) :=
          Nat.choose_succ_succ (n + 1) (j + 1)
        change (n + 2) * Nat.choose (n + 1) (j + 1) = (j + 2) * Nat.choose (n + 2) (j + 2)
        rw [hc2]
        nlinarith
  -- Part 1: `lb ≥ 1 - 3 / N` via Vandermonde `C(M_N, k) = ∑_{j=0}^N C(N, j) C(M_N - N, k - j)`
  have hpart1 : 1 - 3 / (N : ℝ) ≤ lb := by
    have hvand : Nat.choose (ksetM N) k =
        ∑ j ∈ Finset.range (N + 1), Nat.choose N j * Nat.choose (ksetM N - N) (k - j) := by
      have h1 := Nat.add_choose_eq N (ksetM N - N) k
      rw [Nat.add_sub_of_le hMN_ge] at h1
      rw [h1, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose N i * Nat.choose (ksetM N - N) j)]
      -- Truncate range `(k + 1)` to `(N + 1)` since `N ≤ k` and `C(N, j) = 0` for `j > N`
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 => ?_
      simp only [Finset.mem_range] at hj1 hj2
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    -- Reindex `∑_{r ∈ Icc (k-N) k} C(M_N - N, r) = ∑_{j ∈ range (N+1)} C(M_N - N, k - j)`
    have hnum_eq : ∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ) =
        ∑ j ∈ Finset.range (N + 1), (Nat.choose (ksetM N - N) (k - j) : ℝ) := by
      refine Finset.sum_bij (fun r _ => k - r) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
      · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨k - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro r hr; simp only [Finset.mem_Icc] at hr; congr 2; omega
    -- Bound `C(M_N - N, k) / C(M_N, k) ≤ 1 / N` via `(M_N - N)! / (M_N - N - k)! / (M_N! / (M_N - k)!) ≤ (1 - k/M_N)^N ≤ exp(-N k / M_N) ≤ 1/N`
    have hterm0 : (Nat.choose (ksetM N - N) k : ℝ) / (Nat.choose (ksetM N) k : ℝ) ≤ 1 / (N : ℝ) := by
      -- Prove by induction on `m ≤ N` that `C(M_N - m, k) / C(M_N, k) ≤ (1 - k / M_N)^m`!
      have hind : ∀ m : ℕ, m ≤ N →
          (Nat.choose (ksetM N - m) k : ℝ) / (Nat.choose (ksetM N) k : ℝ) ≤
            (1 - (k : ℝ) / (ksetM N : ℝ)) ^ m := by
        intro m
        induction m with
        | zero => intro _; simp [div_self (ne_of_gt hchoose_pos)]
        | succ m ihm =>
          intro hm
          have hstep : (Nat.choose (ksetM N - (m + 1)) k : ℝ) * ((ksetM N - m : ℕ) : ℝ) =
              (Nat.choose (ksetM N - m) k : ℝ) * ((ksetM N - m - k : ℕ) : ℝ) := by
            have hnat : Nat.choose (ksetM N - (m + 1)) k * (ksetM N - m) =
                Nat.choose (ksetM N - m) k * (ksetM N - m - k) := by
              have h1 : ksetM N - m = (ksetM N - (m + 1)) + 1 := by omega
              have h2 := Nat.choose_succ_right_eq (ksetM N - (m + 1)) k
              -- Actually use `(n + 1) * C(n, k) = (n + 1 - k) * C(n + 1, k)`!
              have h3 : (ksetM N - (m + 1) + 1) * Nat.choose (ksetM N - (m + 1)) k =
                  (ksetM N - (m + 1) + 1 - k) * Nat.choose (ksetM N - (m + 1) + 1) k := by
                have hle : k ≤ ksetM N - (m + 1) := by omega
                have hsym1 := Nat.choose_symm hle
                have hsym2 := Nat.choose_symm (show k ≤ ksetM N - (m + 1) + 1 by omega)
                rw [← hsym1, ← hsym2]
                have hsub : ksetM N - (m + 1) + 1 - k = (ksetM N - (m + 1) - k) + 1 := by omega
                rw [hsub]
                exact hbin_id (ksetM N - (m + 1)) (ksetM N - (m + 1) - k)
              rw [← h1] at h3
              linarith
            exact_mod_cast hnat
          have hden_pos : (0 : ℝ) < ((ksetM N - m : ℕ) : ℝ) := by
            have : 0 < ksetM N - m := by omega
            exact Nat.cast_pos.mpr this
          have hratio : ((ksetM N - m - k : ℕ) : ℝ) / ((ksetM N - m : ℕ) : ℝ) ≤
              1 - (k : ℝ) / (ksetM N : ℝ) := by
            have hle1 : k + m ≤ ksetM N := by omega
            rw [div_le_iff₀ hden_pos]
            have hcast1 : ((ksetM N - m - k : ℕ) : ℝ) = (ksetM N : ℝ) - (m : ℝ) - (k : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have hcast2 : ((ksetM N - m : ℕ) : ℝ) = (ksetM N : ℝ) - (m : ℝ) := by
              rw [Nat.cast_sub (by omega)]
            rw [hcast1, hcast2]
            have hkm : (k : ℝ) * (m : ℝ) / (ksetM N : ℝ) ≥ 0 := by positivity
            have : (1 - (k : ℝ) / (ksetM N : ℝ)) * ((ksetM N : ℝ) - (m : ℝ)) =
                (ksetM N : ℝ) - (m : ℝ) - (k : ℝ) + (k : ℝ) * (m : ℝ) / (ksetM N : ℝ) := by
              field_simp [ne_of_gt hMN_pos]; ring
            linarith
          have h1 : (Nat.choose (ksetM N - (m + 1)) k : ℝ) / (Nat.choose (ksetM N) k : ℝ) =
              ((Nat.choose (ksetM N - m) k : ℝ) / (Nat.choose (ksetM N) k : ℝ)) *
              (((ksetM N - m - k : ℕ) : ℝ) / ((ksetM N - m : ℕ) : ℝ)) := by
            field_simp [ne_of_gt hchoose_pos, ne_of_gt hden_pos]
            linarith [hstep]
          rw [h1, pow_succ]
          apply mul_le_mul (ihm (by omega)) hratio (by positivity)
          exact pow_nonneg (by rw [sub_nonneg, div_le_one hMN_pos]; exact_mod_cast (by omega : k ≤ ksetM N)) m
      have h0 := hind N le_rfl
      have hexp : 1 - (k : ℝ) / (ksetM N : ℝ) ≤ Real.exp (-(k : ℝ) / (ksetM N : ℝ)) := by
        have h1 := Real.add_one_le_exp (-(k : ℝ) / (ksetM N : ℝ))
        have h2 : -(k : ℝ) / (ksetM N : ℝ) + 1 = 1 - (k : ℝ) / (ksetM N : ℝ) := by ring
        linarith
      have hpow_exp : (1 - (k : ℝ) / (ksetM N : ℝ)) ^ N ≤ Real.exp (-((N : ℝ) * (k : ℝ) / (ksetM N : ℝ))) := by
        calc (1 - (k : ℝ) / (ksetM N : ℝ)) ^ N
            ≤ (Real.exp (-(k : ℝ) / (ksetM N : ℝ))) ^ N :=
              pow_le_pow_left₀ (by rw [sub_nonneg, div_le_one hMN_pos]; exact_mod_cast (by omega : k ≤ ksetM N)) hexp N
          _ = Real.exp ((N : ℝ) * (-(k : ℝ) / (ksetM N : ℝ))) := (Real.exp_nat_mul _ N).symm
          _ = Real.exp (-((N : ℝ) * (k : ℝ) / (ksetM N : ℝ))) := by congr 1; ring
      have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) * (k : ℝ) / (ksetM N : ℝ) := by
        rw [le_div_iff₀ hMN_pos]
        have h1 := mul_le_mul_of_nonneg_left hk_lb (le_of_lt hN_pos)
        have h2 : (N : ℝ) * (Real.log (N : ℝ) / (N : ℝ) * (ksetM N : ℝ)) = Real.log (N : ℝ) * (ksetM N : ℝ) := by
          field_simp [ne_of_gt hN_pos]
        linarith
      have hexp_inv : Real.exp (-((N : ℝ) * (k : ℝ) / (ksetM N : ℝ))) ≤ 1 / (N : ℝ) := by
        calc Real.exp (-((N : ℝ) * (k : ℝ) / (ksetM N : ℝ)))
            ≤ Real.exp (-Real.log (N : ℝ)) := Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log (N : ℝ)))⁻¹ := Real.exp_neg _
          _ = 1 / (N : ℝ) := by rw [Real.exp_log hN_pos, one_div]
      exact h0.trans (hpow_exp.trans hexp_inv)
    -- Bound `C(M_N - N, k - N) / C(M_N, k) ≤ (1/2)^N ≤ 1 / N`!
    have htermN : (Nat.choose (ksetM N - N) (k - N) : ℝ) / (Nat.choose (ksetM N) k : ℝ) ≤ 1 / (N : ℝ) := by
      have hind : ∀ m : ℕ, m ≤ N →
          (Nat.choose (ksetM N - m) (k - m) : ℝ) / (Nat.choose (ksetM N) k : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
        intro m
        induction m with
        | zero => intro _; simp [div_self (ne_of_gt hchoose_pos)]
        | succ m ihm =>
          intro hm
          have hstep : (Nat.choose (ksetM N - (m + 1)) (k - (m + 1)) : ℝ) * ((ksetM N - m : ℕ) : ℝ) =
              (Nat.choose (ksetM N - m) (k - m) : ℝ) * ((k - m : ℕ) : ℝ) := by
            have hnat : Nat.choose (ksetM N - (m + 1)) (k - (m + 1)) * (ksetM N - m) =
                Nat.choose (ksetM N - m) (k - m) * (k - m) := by
              have h1 : ksetM N - m = (ksetM N - (m + 1)) + 1 := by omega
              have h2 : k - m = (k - (m + 1)) + 1 := by omega
              rw [h1, h2]
              have := hbin_id (ksetM N - (m + 1)) (k - (m + 1))
              linarith
            exact_mod_cast hnat
          have hden_pos : (0 : ℝ) < ((ksetM N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hratio : ((k - m : ℕ) : ℝ) / ((ksetM N - m : ℕ) : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
            have hnat : (k - m) * 2 ≤ ksetM N - m := by omega
            have : (((k - m) * 2 : ℕ) : ℝ) ≤ ((ksetM N - m : ℕ) : ℝ) := Nat.cast_le.mpr hnat
            push_cast at this; linarith
          have h1 : (Nat.choose (ksetM N - (m + 1)) (k - (m + 1)) : ℝ) / (Nat.choose (ksetM N) k : ℝ) =
              ((Nat.choose (ksetM N - m) (k - m) : ℝ) / (Nat.choose (ksetM N) k : ℝ)) *
              (((k - m : ℕ) : ℝ) / ((ksetM N - m : ℕ) : ℝ)) := by
            field_simp [ne_of_gt hchoose_pos, ne_of_gt hden_pos]
            linarith [hstep]
          rw [h1, pow_succ]
          exact mul_le_mul (ihm (by omega)) hratio (by positivity) (by positivity)
      have h0 := hind N le_rfl
      have h2N : (1 / 2 : ℝ) ^ N ≤ 1 / (N : ℝ) := by
        rw [one_div_pow, one_div_le_one_div (by positivity) hN_pos]
        exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := N))
      linarith
    -- For `1 ≤ j ≤ N - 1`, `N ≤ Nat.choose N j`, so `C(M_N - N, k - j) ≤ (1 / N) * C(N, j) * C(M_N - N, k - j)`!
    have hchoose_ge : ∀ n j : ℕ, 1 ≤ j → j + 1 ≤ n → n ≤ Nat.choose n j := by
      intro n
      induction n with
      | zero => intro j _ h; omega
      | succ n ihn =>
        intro j hj1 hj2
        cases j with
        | zero => omega
        | succ j =>
          by_cases hj0 : j = 0
          · subst hj0; simp
          by_cases hjn : j + 1 = n
          · rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, hjn, Nat.choose_self]
            have h1 : n ≤ Nat.choose n j := by
              have : j = n - 1 := by omega
              rw [this, ← Nat.choose_symm (by omega : n - 1 ≤ n)]
              have : n - (n - 1) = 1 := by omega
              rw [this]; simp
            omega
          · rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
            have h1 := ihn j (by omega) (by omega)
            have h2 := ihn (j + 1) (by omega) (by omega)
            omega
    have hmid : ∀ j : ℕ, 1 ≤ j → j ≤ N - 1 →
        (Nat.choose (ksetM N - N) (k - j) : ℝ) ≤
          (1 / (N : ℝ)) * ((Nat.choose N j : ℝ) * (Nat.choose (ksetM N - N) (k - j) : ℝ)) := by
      intro j hj1 hj2
      have hN_le : N ≤ Nat.choose N j := hchoose_ge N j hj1 (by omega)
      have hNR : (1 : ℝ) ≤ (1 / (N : ℝ)) * (Nat.choose N j : ℝ) := by
        rw [one_div, inv_mul_eq_div, one_le_div hN_pos]
        exact_mod_cast hN_le
      have hnn : (0 : ℝ) ≤ Nat.choose (ksetM N - N) (k - j) := by positivity
      nlinarith
    -- Sum over `j ∈ range (N + 1)` cleanly via pointwise bound
    have htot : (∑ j ∈ Finset.range (N + 1), (Nat.choose (ksetM N - N) (k - j) : ℝ)) ≤
        (Nat.choose (ksetM N - N) k : ℝ) + (Nat.choose (ksetM N - N) (k - N) : ℝ) +
        (1 / (N : ℝ)) * (Nat.choose (ksetM N) k : ℝ) := by
      have hvandR : (Nat.choose (ksetM N) k : ℝ) =
          ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * (Nat.choose (ksetM N - N) (k - j) : ℝ) := by
        exact_mod_cast hvand
      rw [hvandR, Finset.mul_sum]
      have hpt : ∀ j ∈ Finset.range (N + 1),
          (Nat.choose (ksetM N - N) (k - j) : ℝ) ≤
            (if j = 0 then (Nat.choose (ksetM N - N) k : ℝ) else 0) +
            (if j = N then (Nat.choose (ksetM N - N) (k - N) : ℝ) else 0) +
            (1 / (N : ℝ)) * ((Nat.choose N j : ℝ) * (Nat.choose (ksetM N - N) (k - j) : ℝ)) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        by_cases hj0 : j = 0
        · rw [hj0]
          have hnn : 0 ≤ (1 / (N : ℝ)) * ((Nat.choose N 0 : ℝ) * (Nat.choose (ksetM N - N) k : ℝ)) := by positivity
          have hnn2 : 0 ≤ (if (0 : ℕ) = N then (Nat.choose (ksetM N - N) (k - N) : ℝ) else 0) := by split_ifs <;> positivity
          simp only [↓reduceIte, Nat.sub_zero]; linarith
        · by_cases hjN : j = N
          · rw [hjN]
            have hnn : 0 ≤ (1 / (N : ℝ)) * ((Nat.choose N N : ℝ) * (Nat.choose (ksetM N - N) (k - N) : ℝ)) := by positivity
            have hne : N ≠ 0 := by omega
            simp only [hne, ↓reduceIte, zero_add]; linarith
          · simp only [hj0, hjN, ↓reduceIte, zero_add]
            exact hmid j (by omega) (by omega)
      calc ∑ j ∈ Finset.range (N + 1), (Nat.choose (ksetM N - N) (k - j) : ℝ)
          ≤ ∑ j ∈ Finset.range (N + 1),
              ((if j = 0 then (Nat.choose (ksetM N - N) k : ℝ) else 0) +
               (if j = N then (Nat.choose (ksetM N - N) (k - N) : ℝ) else 0) +
               (1 / (N : ℝ)) * ((Nat.choose N j : ℝ) * (Nat.choose (ksetM N - N) (k - j) : ℝ))) :=
            Finset.sum_le_sum hpt
        _ = (∑ j ∈ Finset.range (N + 1), if j = 0 then (Nat.choose (ksetM N - N) k : ℝ) else 0) +
            (∑ j ∈ Finset.range (N + 1), if j = N then (Nat.choose (ksetM N - N) (k - N) : ℝ) else 0) +
            (∑ j ∈ Finset.range (N + 1), (1 / (N : ℝ)) * ((Nat.choose N j : ℝ) * (Nat.choose (ksetM N - N) (k - j) : ℝ))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = (Nat.choose (ksetM N - N) k : ℝ) + (Nat.choose (ksetM N - N) (k - N) : ℝ) +
            (∑ j ∈ Finset.range (N + 1), (1 / (N : ℝ)) * ((Nat.choose N j : ℝ) * (Nat.choose (ksetM N - N) (k - j) : ℝ))) := by
            rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
              Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
    change 1 - 3 / (N : ℝ) ≤ 1 - (∑ r ∈ Finset.Icc (k - N) k, (Nat.choose (ksetM N - N) r : ℝ)) / (Nat.choose (ksetM N) k : ℝ)
    rw [hnum_eq]
    have hdiv := (div_le_iff₀ hchoose_pos).mpr (by
      have h0' := (div_le_iff₀ hchoose_pos).mp hterm0
      have hN' := (div_le_iff₀ hchoose_pos).mp htermN
      have h3eq : (3 / (N : ℝ)) * (Nat.choose (ksetM N) k : ℝ) =
          (1 / (N : ℝ)) * (Nat.choose (ksetM N) k : ℝ) +
          (1 / (N : ℝ)) * (Nat.choose (ksetM N) k : ℝ) +
          (1 / (N : ℝ)) * (Nat.choose (ksetM N) k : ℝ) := by ring
      linarith : (∑ j ∈ Finset.range (N + 1), (Nat.choose (ksetM N - N) (k - j) : ℝ)) ≤
        (3 / (N : ℝ)) * (Nat.choose (ksetM N) k : ℝ))
    linarith
  -- Part 2: `binaryEntropy p ≤ 6 * (log N)^2 / (N * log 2)` for `p = k / 2^N ≤ 2 log N / N`
  have hpart2 : binaryEntropy ((k : ℝ) / ((2 ^ N : ℕ) : ℝ)) ≤
      6 * (Real.log (N : ℝ)) ^ 2 / ((N : ℝ) * Real.log 2) := by
    set p : ℝ := (k : ℝ) / ((2 ^ N : ℕ) : ℝ)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hp_pos : 0 < p := by positivity
    have hp_lt_one : p < 1 := by
      rw [div_lt_one (by positivity)]
      have : k < 2 ^ N := by unfold ksetM at hk_half; omega
      exact_mod_cast this
    -- For `0 < p < 1`, `binaryEntropy p = (-p * log p - (1 - p) * log (1 - p)) / log 2 ≤ p * (1 - log p) / log 2`
    -- since `-(1 - p) * log (1 - p) ≤ (1 - p) * (1 / (1 - p) - 1) = p` (using `log x ≤ x - 1` at `x = 1 / (1 - p)`!).
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1mp_pos : 0 < 1 - p := by linarith
    have hbe_le : binaryEntropy p ≤ p * (1 - Real.log p) / Real.log 2 := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (not_le.mpr hp_pos), if_neg (not_le.mpr h1mp_pos)]
      have hlog_1mp : -(1 - p) * Real.log (1 - p) ≤ p := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mp_pos)
        rw [Real.log_inv] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt h1mp_pos)
        have h3 : (1 - p) * ((1 - p)⁻¹ - 1) = p := by field_simp [ne_of_gt h1mp_pos]; ring
        linarith
      have hrew : -p * (Real.log p / Real.log 2) + -(1 - p) * (Real.log (1 - p) / Real.log 2) =
          (-p * Real.log p + -(1 - p) * Real.log (1 - p)) / Real.log 2 := by ring
      rw [hrew]
      apply div_le_div_of_nonneg_right _ (le_of_lt hlog2_pos)
      linarith
    -- Now `p ≤ 2 * log N / N` and `p ≥ 1 / N^2`, so `1 - log p ≤ 1 + 2 * log N ≤ 3 * log N`!
    have hp_ub : p ≤ 2 * Real.log (N : ℝ) / (N : ℝ) := by
      rwa [div_le_iff₀ (by positivity : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ))]
    have hlogN_ge_one : 1 ≤ Real.log (N : ℝ) := by
      have hexp4 : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [Real.exp_neg] at h1
          have hpos := Real.exp_pos (1 / 2 : ℝ)
          have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
          rw [inv_mul_cancel₀ (ne_of_gt hpos)] at h3
          linarith
        have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h3 : Real.exp 1 ≤ (N : ℝ) := by
        have h7 : (7 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        linarith
      have := Real.log_le_log (Real.exp_pos 1) h3
      rwa [Real.log_exp] at this
    have hp_lb : 1 / ((N : ℝ) ^ 2) ≤ p := by
      have hMN_half : ((2 ^ N : ℕ) : ℝ) / 2 ≤ (ksetM N : ℝ) := by
        have h2N : 2 ≤ 2 ^ N := by
          have : 2 ^ 1 ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        unfold ksetM
        rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ N), Nat.cast_one]
        have : (2 : ℝ) ≤ ((2 ^ N : ℕ) : ℝ) := Nat.cast_le.mpr h2N
        linarith
      have h1 : (Real.log (N : ℝ) / (N : ℝ)) * (((2 ^ N : ℕ) : ℝ) / 2) ≤ (k : ℝ) := by
        calc (Real.log (N : ℝ) / (N : ℝ)) * (((2 ^ N : ℕ) : ℝ) / 2)
            ≤ (Real.log (N : ℝ) / (N : ℝ)) * (ksetM N : ℝ) :=
              mul_le_mul_of_nonneg_left hMN_half (by positivity)
          _ ≤ (k : ℝ) := hk_lb
      have h2 : Real.log (N : ℝ) / (2 * (N : ℝ)) ≤ p := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ))]
        linarith [show Real.log (N : ℝ) / (2 * (N : ℝ)) * ((2 ^ N : ℕ) : ℝ) =
          Real.log (N : ℝ) / (N : ℝ) * (((2 ^ N : ℕ) : ℝ) / 2) by ring]
      have h3 : 1 / ((N : ℝ) ^ 2) ≤ Real.log (N : ℝ) / (2 * (N : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h7 : (7 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        nlinarith
      linarith
    have h1mlogp : 1 - Real.log p ≤ 3 * Real.log (N : ℝ) := by
      have hlogp_ge : -2 * Real.log (N : ℝ) ≤ Real.log p := by
        have h1 := Real.log_le_log (by positivity) hp_lb
        rw [Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub, Real.log_pow] at h1
        push_cast at h1; linarith
      linarith
    have hprod : p * (1 - Real.log p) ≤ 6 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by
      calc p * (1 - Real.log p)
          ≤ (2 * Real.log (N : ℝ) / (N : ℝ)) * (3 * Real.log (N : ℝ)) :=
            mul_le_mul hp_ub h1mlogp (by
              have : Real.log p ≤ 0 := Real.log_nonpos (le_of_lt hp_pos) (le_of_lt hp_lt_one)
              linarith) (by positivity)
        _ = 6 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by ring
    calc binaryEntropy p
        ≤ p * (1 - Real.log p) / Real.log 2 := hbe_le
      _ ≤ (6 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) / Real.log 2 :=
          div_le_div_of_nonneg_right hprod (le_of_lt hlog2_pos)
      _ = 6 * (Real.log (N : ℝ)) ^ 2 / ((N : ℝ) * Real.log 2) := by ring
  exact ⟨hpart1, hpart2⟩

end BinaryKSet

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
