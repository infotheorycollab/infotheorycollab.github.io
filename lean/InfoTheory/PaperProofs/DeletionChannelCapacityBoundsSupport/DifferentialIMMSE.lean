import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact
import InfoTheory.PaperProofs.DeletionChannelCapacityBoundsSupport.FragmentationHelpers

/-!
# Theorem 5, Part 1: Deletion I-MMSE Identity and Differentiability of `J_n(p)`

Formalizes Part 1 of Theorem 5 (`thm:differential`):
1. Bernstein decomposition `I_P(X^n; Y(p)) = ∑_{k=0}^n C(n,k) p^k (1-p)^{n-k} I_k(P)`.
2. Exact single-deletion derivative:
   `d/dp I_P(X^n; Y(p)) = (1/p) 𝔼_{Y=Y(p)} [ ∑_{r=1}^{R(Y)} ℓ_r(Y) D_KL(π_P(·|Y) ‖ π_P(·|Y_{-r})) ]`.
3. Strict concavity of `P ↦ I_P(X^n; Y(p))`, unique maximizer `P_n^*(p)`, and
   Danskin's envelope theorem giving `J_n'(p) = (d/dp I_P(X^n; Y(p)))|_{P = P_n^*(p)}`.
-/

namespace InfoTheory.PaperProofs.DeletionChannelCapacityBounds

open scoped BigOperators
open Filter Topology
open InfoTheory InfoTheory.Bridge InfoTheory.Known

/-! ### Posterior `π_P(· | y)` and single-bit / single-run deletion -/

/-- Unnormalized subsequence mass `∑_x P(x) \binom{x}{y}` (independent of `p`). -/
noncomputable def subseqMass {n : ℕ} (P : ProbDist (Word n)) (y : DelOut n) : ℝ :=
  ∑ x : Word n, P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y.2) : ℝ)

lemma subseqMass_nonneg {n : ℕ} (P : ProbDist (Word n)) (y : DelOut n) :
    0 ≤ subseqMass P y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (Nat.cast_nonneg _)

/-- The `p`-independent posterior `π_P(x | y) = P(x) \binom{x}{y} / ∑_{x'} P(x') \binom{x'}{y}`
whenever `subseqMass P y > 0` (and `P` as a fallback when `subseqMass P y = 0`). -/
noncomputable def posteriorP {n : ℕ} (P : ProbDist (Word n)) (y : DelOut n) :
    ProbDist (Word n) :=
  if h : 0 < subseqMass P y then
    { pmf := fun x => P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y.2) : ℝ) / subseqMass P y
      nonneg := fun x => div_nonneg (mul_nonneg (P.nonneg x) (Nat.cast_nonneg _)) h.le
      sum_one := by rw [← Finset.sum_div]; exact div_self h.ne' }
  else P

/-- Delete position `idx` from `y : DelOut n`. -/
def deletePos {n : ℕ} (y : DelOut n) (idx : Fin y.1.1) : DelOut n :=
  let l := (List.ofFn y.2).eraseIdx idx.1
  have hlen : l.length = y.1.1 - 1 := by
    simp [l, List.length_eraseIdx, idx.2]
  ⟨⟨y.1.1 - 1, by have := y.1.2; omega⟩, fun j => l.get ⟨j.1, by rw [hlen]; exact j.2⟩⟩

lemma ofFn_deletePos {n : ℕ} (y : DelOut n) (idx : Fin y.1.1) :
    List.ofFn (deletePos y idx).2 = (List.ofFn y.2).eraseIdx idx.1 := by
  unfold deletePos
  dsimp only
  apply List.ext_getElem
  · simp [List.length_eraseIdx, idx.2]
  · intro i h1 h2
    simp

/-- Delete one bit from the `rIdx`-th maximal constant run of `y : DelOut n`. -/
def deleteRun {n : ℕ} (y : DelOut n) (rIdx : ℕ) : DelOut n :=
  let rs := runs (List.ofFn y.2)
  let l := (rs.zipIdx.flatMap fun ⟨(b, ℓ), j⟩ =>
    List.replicate (if j = rIdx then ℓ - 1 else ℓ) b)
  if h : l.length ≤ n then
    ⟨⟨l.length, Nat.lt_succ_of_le h⟩, fun k => l.get k⟩
  else
    ⟨⟨0, Nat.zero_lt_succ n⟩, Fin.elim0⟩

/-- Erasing any position inside a constant run produces the same list as decrementing that run's length. -/
lemma eraseIdx_flatMap_replicate (rs : List (Bool × ℕ)) (rIdx : ℕ) (off : ℕ)
    (hr : rIdx < rs.length) (hoff : off < (rs[rIdx]'hr).2) :
    let pos := ((rs.take rIdx).map Prod.snd).sum + off
    (rs.flatMap (fun p => List.replicate p.2 p.1)).eraseIdx pos =
    rs.zipIdx.flatMap (fun ⟨(b, ℓ), j⟩ => List.replicate (if j = rIdx then ℓ - 1 else ℓ) b) := by
  induction rs generalizing rIdx off with
  | nil => simp at hr
  | cons hd tl ih =>
    rcases hd with ⟨b, ℓ⟩
    cases rIdx with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.flatMap_cons,
        List.zipIdx_cons, List.getElem_cons_zero] at hoff ⊢
      rw [List.eraseIdx_append_of_lt_length (by simpa using hoff)]
      have herase : (List.replicate ℓ b).eraseIdx off = List.replicate (ℓ - 1) b := by
        apply List.ext_getElem
        · simp [List.length_eraseIdx, hoff]
        · intro i h1 h2
          rw [List.getElem_eraseIdx]
          split_ifs <;> simp
      rw [herase]
      congr 1
      -- On tl, zipIdx starting at 1 never equals 0
      have hzip : ∀ (k : ℕ) (l : List (Bool × ℕ)), 0 < k →
          (l.zipIdx k).flatMap (fun ⟨(b', ℓ'), j⟩ => List.replicate (if j = 0 then ℓ' - 1 else ℓ') b') =
          l.flatMap (fun p => List.replicate p.2 p.1) := by
        intro k l hk
        induction l generalizing k with
        | nil => simp
        | cons x xs ihx =>
          rcases x with ⟨b', ℓ'⟩
          simp only [List.zipIdx_cons, List.flatMap_cons, Nat.ne_of_gt hk, ↓reduceIte]
          congr 1
          exact ihx (k + 1) (by omega)
      exact (hzip 1 tl (by omega)).symm
    | succ rIdx' =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hr
      simp only [List.getElem_cons_succ] at hoff
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons,
        List.zipIdx_cons, Nat.succ_ne_zero, ↓reduceIte]
      have hge : (List.replicate ℓ b).length ≤ ℓ + ((tl.take rIdx').map Prod.snd).sum + off := by
        simp [Nat.add_assoc]
      rw [List.eraseIdx_append_of_length_le hge]
      have hsub : ℓ + ((tl.take rIdx').map Prod.snd).sum + off - (List.replicate ℓ b).length =
          ((tl.take rIdx').map Prod.snd).sum + off := by simp [Nat.add_assoc]
      rw [hsub, ih rIdx' off hr hoff]
      congr 1
      -- Shift zipIdx index by 1
      have hshift : ∀ (k : ℕ) (l : List (Bool × ℕ)),
          (l.zipIdx (k + 1)).flatMap (fun ⟨(b', ℓ'), j⟩ => List.replicate (if j = rIdx' + 1 then ℓ' - 1 else ℓ') b') =
          (l.zipIdx k).flatMap (fun ⟨(b', ℓ'), j⟩ => List.replicate (if j = rIdx' then ℓ' - 1 else ℓ') b') := by
        intro k l
        induction l generalizing k with
        | nil => simp
        | cons x xs ihx =>
          rcases x with ⟨b', ℓ'⟩
          simp only [List.zipIdx_cons, List.flatMap_cons, Nat.add_right_cancel_iff]
          congr 1
          exact ihx (k + 1)
      exact (hshift 0 tl).symm

/-- Grouping a sum over single-position deletions `deletePos y idx` by maximal constant runs `deleteRun y rIdx`. -/
theorem sum_deletePos_eq_sum_runs {n : ℕ} (y : DelOut n) (f : DelOut n → ℝ) :
    ∑ idx : Fin y.1.1, f (deletePos y idx) =
      ((runs (List.ofFn y.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ => (ℓ : ℝ) * f (deleteRun y rIdx))).sum := by
  set rs := runs (List.ofFn y.2)
  have hsum_len : (rs.map Prod.snd).sum = y.1.1 := by
    rw [runs_sum_length, List.length_ofFn]
  have hflat : rs.flatMap (fun p => List.replicate p.2 p.1) = List.ofFn y.2 :=
    runs_flatMap_replicate _
  -- Helper: deletePos at (prefixSum + off) equals deleteRun rIdx
  have hdel_eq : ∀ (rIdx : ℕ) (hr : rIdx < rs.length) (off : ℕ) (hoff : off < (rs[rIdx]'hr).2),
      let pos := ((rs.take rIdx).map Prod.snd).sum + off
      have hpos : pos < y.1.1 := by
        have hsplit : rs = rs.take rIdx ++ (rs[rIdx]'hr) :: rs.drop (rIdx + 1) := by
          have h1 := List.take_append_drop rIdx rs
          rw [List.drop_eq_getElem_cons hr] at h1; exact h1.symm
        have hsum2 : (rs.map Prod.snd).sum =
            ((rs.take rIdx).map Prod.snd).sum + (rs[rIdx]'hr).2 + ((rs.drop (rIdx + 1)).map Prod.snd).sum := by
          conv_lhs => rw [hsplit]
          rw [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        omega
      deletePos y ⟨pos, hpos⟩ = deleteRun y rIdx := by
    intro rIdx hr off hoff pos hpos
    have herase := eraseIdx_flatMap_replicate rs rIdx off hr hoff
    rw [hflat] at herase
    have hlen_le : (rs.zipIdx.flatMap fun ⟨(b, ℓ), j⟩ =>
        List.replicate (if j = rIdx then ℓ - 1 else ℓ) b).length ≤ n := by
      rw [← herase, List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact hpos), List.length_ofFn]
      have := y.1.2; omega
    have hrun_eq : deleteRun y rIdx =
        ⟨⟨_, Nat.lt_succ_of_le hlen_le⟩, fun k => (rs.zipIdx.flatMap fun ⟨(b, ℓ), j⟩ =>
          List.replicate (if j = rIdx then ℓ - 1 else ℓ) b).get k⟩ := by
      unfold deleteRun; dsimp only; exact dif_pos hlen_le
    have hlist : List.ofFn (deletePos y ⟨pos, hpos⟩).2 = List.ofFn (deleteRun y rIdx).2 := by
      rw [ofFn_deletePos, hrun_eq, List.ofFn_get, herase]
    cases h1 : deletePos y ⟨pos, hpos⟩ with
    | mk k1 f1 =>
      cases h2 : deleteRun y rIdx with
      | mk k2 f2 =>
        rw [h1, h2] at hlist
        have hk : k1 = k2 := Fin.ext (by have := congr_arg List.length hlist; simpa using this)
        subst hk; congr 1; funext j
        have := congr_arg (fun l : List Bool => l[j.1]?) hlist
        rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos j.2, dif_pos j.2] at this
        exact Option.some.inj this
  -- Rewrite LHS as sum over (rIdx, off)
  have hgen : ∀ (k : ℕ) (hk : k ≤ rs.length),
      (∑ idx ∈ (Finset.univ : Finset (Fin y.1.1)).filter
          (fun idx => idx.1 < ((rs.take k).map Prod.snd).sum), f (deletePos y idx)) =
      (((rs.take k).zipIdx).map (fun ⟨(_, ℓ), rIdx⟩ => (ℓ : ℝ) * f (deleteRun y rIdx))).sum := by
    intro k
    induction k with
    | zero =>
      intro _; simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.not_lt_zero,
        Finset.filter_false, Finset.sum_empty, List.zipIdx_nil]
    | succ k ih =>
      intro hk
      have hk' : k < rs.length := by omega
      have htake : rs.take (k + 1) = rs.take k ++ [rs[k]'hk'] := List.take_succ_eq_append_getElem hk'
      have hsum_take : ((rs.take (k + 1)).map Prod.snd).sum =
          ((rs.take k).map Prod.snd).sum + (rs[k]'hk').2 := by
        rw [htake, List.map_append, List.sum_append]; simp
      have hzip_take : (rs.take (k + 1)).zipIdx =
          (rs.take k).zipIdx ++ [(rs[k]'hk', k)] := by
        rw [htake, List.zipIdx_append]
        simp [List.length_take_of_le (by omega : k ≤ rs.length), List.zipIdx_cons, List.zipIdx_nil]
      rw [hzip_take, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ← ih (by omega)]
      set base := ((rs.take k).map Prod.snd).sum
      set len_k := (rs[k]'hk').2
      have hsplit_set :
          (Finset.univ : Finset (Fin y.1.1)).filter (fun idx => idx.1 < base + len_k) =
          (Finset.univ : Finset (Fin y.1.1)).filter (fun idx => idx.1 < base) ∪
          (Finset.univ : Finset (Fin y.1.1)).filter (fun idx => base ≤ idx.1 ∧ idx.1 < base + len_k) := by
        ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin y.1.1)).filter (fun idx => idx.1 < base))
          ((Finset.univ : Finset (Fin y.1.1)).filter (fun idx => base ≤ idx.1 ∧ idx.1 < base + len_k)) := by
        rw [Finset.disjoint_left]; intro idx h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      rw [hsum_take, hsplit_set, Finset.sum_union hdisj]
      congr 1
      have hbase_le : base + len_k ≤ y.1.1 := by
        rw [← hsum_len, ← hsum_take]
        have htd := List.take_append_drop (k + 1) rs
        conv_rhs => rw [← htd]
        rw [List.map_append, List.sum_append]; omega
      -- Sum over [base, base + len_k) equals len_k * f (deleteRun y k)
      have hconst : ∀ idx ∈ (Finset.univ : Finset (Fin y.1.1)).filter
          (fun idx => base ≤ idx.1 ∧ idx.1 < base + len_k),
          f (deletePos y idx) = f (deleteRun y k) := fun idx hidx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        have hoff : idx.1 - base < len_k := by omega
        have heq := hdel_eq k hk' (idx.1 - base) hoff
        have hidx_eq : idx = ⟨base + (idx.1 - base), by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hidx_eq]
        exact congr_arg f heq
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : ((Finset.univ : Finset (Fin y.1.1)).filter
          (fun idx => base ≤ idx.1 ∧ idx.1 < base + len_k)).card = len_k := by
        refine Finset.card_bij (fun (idx : Fin y.1.1) hidx =>
          (⟨idx.1 - base, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx; omega⟩ : Fin len_k))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ |>.trans (by simp)
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hv := congr_arg Fin.val h; dsimp at hv
          exact Fin.ext (by omega)
        · intro j _
          refine ⟨⟨base + j.1, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hcard]; rfl
  have hfull := hgen rs.length le_rfl
  rw [List.take_length, hsum_len] at hfull
  have hall : (Finset.univ : Finset (Fin y.1.1)).filter (fun idx => idx.1 < y.1.1) = Finset.univ := by
    ext idx; simp [idx.2]
  rw [hall] at hfull
  exact hfull

/-! ### Fixed-length deletion channel and Bernstein decomposition -/

/-- Uniform deletion of `n - k` bits: `W_{n,k}(y | x) = \binom{x}{y} / \binom{n}{k}`. -/
noncomputable def fixedLenChannel (n k : ℕ) (hk : k ≤ n) : DMC (Word n) (Fin k → Bool) where
  trans x y := (subseqCount (List.ofFn x) (List.ofFn y) : ℝ) / (Nat.choose n k : ℝ)
  nonneg x y := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  sum_one x := by
    have hpos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hk)
    rw [← Finset.sum_div, div_eq_iff hpos.ne', one_mul]
    -- ∑ y : Fin k → Bool, subseqCount (List.ofFn x) (List.ofFn y) = card {D : Fin n → Bool | weight D = k} = C(n, k)
    have hsum : ∑ y : Fin k → Bool, subseqCount (List.ofFn x) (List.ofFn y) =
        (Finset.univ.filter (fun D : Fin n → Bool =>
          (Finset.univ.filter (fun i : Fin n => D i = true)).card = k)).card := by
      simp_rw [subseqCount_eq_card_masks]
      have hbij : ∑ y : Fin k → Bool,
          (Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = List.ofFn y)).card =
          (Finset.univ.filter (fun D : Fin n → Bool =>
            (Finset.univ.filter (fun i : Fin n => D i = true)).card = k)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext D
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨y, hy⟩
            rw [← length_applyMask x D, hy, List.length_ofFn]
          · intro hcard
            have hlen : (applyMask x D).length = k := by rw [length_applyMask, hcard]
            refine ⟨fun i => (applyMask x D).get ⟨i.1, by omega⟩, ?_⟩
            apply List.ext_getElem
            · simp [hlen]
            · intro i h1 h2; simp
        · intro y₁ _ y₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro D h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          apply hne; funext i
          have := congr_arg (fun l : List Bool => l[i.1]?) (h1.symm.trans h2)
          rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos i.2, dif_pos i.2] at this
          exact Option.some.inj this
      exact hbij
    have hcard_choose : (Finset.univ.filter (fun D : Fin n → Bool =>
        (Finset.univ.filter (fun i : Fin n => D i = true)).card = k)).card = Nat.choose n k := by
      let e : (Fin n → Bool) ≃ Finset (Fin n) :=
        { toFun := fun D => Finset.univ.filter (fun i => D i = true)
          invFun := fun S i => decide (i ∈ S)
          left_inv := fun D => by funext i; cases h : D i <;> simp [h]
          right_inv := fun S => by ext i; simp }
      have h1 : (Finset.univ.filter (fun D : Fin n → Bool =>
          (Finset.univ.filter (fun i : Fin n => D i = true)).card = k)).card =
          (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij (fun D _ => e D) ?_ ?_ ?_
        · intro D hD
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hD).2⟩
        · intro D₁ _ D₂ _ h; exact e.injective h
        · intro S hS
          rw [Finset.mem_powersetCard] at hS
          refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
          have : e (e.symm S) = S := e.apply_symm_apply S
          exact (congr_arg Finset.card this).trans hS.2
      rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hsum.trans hcard_choose

/-- Fixed-length mutual information `I_k(P) = I(X^n; Y_[k])`. -/
noncomputable def fixedLenMI {n : ℕ} (P : ProbDist (Word n)) (k : ℕ) (hk : k ≤ n) : ℝ :=
  (fixedLenChannel n k hk).mutualInfo P

/-- **Bernstein decomposition** of finite-block mutual information:
`I_P(X^n; Y(p)) = ∑_{k=0}^n C(n,k) p^k (1-p)^{n-k} I_k(P)`. -/
theorem bernstein_decomp {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : ProbDist (Word n)) :
    deletionChannelMI (1 - p) n P =
      ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1) *
        fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) := by
  rw [← deletionDMC_mutualInfo_eq p hp0 hp1 n P]
  rw [mutualInfo_eq_entropy_output_sub]
  simp_rw [fixedLenMI, mutualInfo_eq_entropy_output_sub]
  -- Let w_k = C(n, k) p^k (1-p)^{n-k}
  let w : Fin (n + 1) → ℝ := fun k => (Nat.choose n k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1)
  have hw_nonneg : ∀ k : Fin (n + 1), 0 ≤ w k := fun k => by
    dsimp [w]; positivity
  -- On fiber k, output pmf = w k * ((fixedLenChannel n k).joint P).snd.pmf y
  have hout_pmf : ∀ (k : Fin (n + 1)) (y : Fin k.1 → Bool),
      ((deletionDMC p hp0 hp1 n).joint P).snd.pmf ⟨k, y⟩ =
      w k * ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint P).snd.pmf y := fun k y => by
    simp only [ProbDist.snd, DMC.joint, deletionDMC, fixedLenChannel, w]
    have hchoose : (0 : ℝ) < Nat.choose n k.1 := Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold deletionProb
    simp only [List.length_ofFn, sub_sub_cancel]
    have hlen_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    rw [if_pos hlen_le]
    field_simp [hchoose.ne']
  have htrans_pmf : ∀ (x : Word n) (k : Fin (n + 1)) (y : Fin k.1 → Bool),
      (deletionDMC p hp0 hp1 n).trans x ⟨k, y⟩ =
      w k * (fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).trans x y := fun x k y => by
    simp only [deletionDMC, fixedLenChannel, w]
    have hchoose : (0 : ℝ) < Nat.choose n k.1 := Nat.cast_pos.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp k.2))
    unfold deletionProb
    simp only [List.length_ofFn, sub_sub_cancel]
    have hlen_le : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    rw [if_pos hlen_le]
    field_simp [hchoose.ne']
  -- Expand H(Y) and H(Y | X) over fibers k : Fin (n + 1) using negPLogP_mul_eq
  have hH_Y : shannonEntropy ((deletionDMC p hp0 hp1 n).joint P).snd =
      (∑ k : Fin (n + 1), negPLogP (w k)) +
      ∑ k : Fin (n + 1), w k * shannonEntropy ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint P).snd := by
    unfold shannonEntropy
    rw [Fintype.sum_sigma]
    have hfib : ∀ k : Fin (n + 1),
        ∑ y : Fin k.1 → Bool, negPLogP (((deletionDMC p hp0 hp1 n).joint P).snd.pmf ⟨k, y⟩) =
        negPLogP (w k) + w k * ∑ y : Fin k.1 → Bool,
          negPLogP (((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint P).snd.pmf y) := fun k => by
      have ht : ∀ y : Fin k.1 → Bool,
          negPLogP (((deletionDMC p hp0 hp1 n).joint P).snd.pmf ⟨k, y⟩) =
          ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint P).snd.pmf y * negPLogP (w k) +
          w k * negPLogP (((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).joint P).snd.pmf y) := fun y => by
        rw [hout_pmf k y, negPLogP_mul_eq (hw_nonneg k) (((fixedLenChannel n k.1 _).joint P).snd.nonneg y)]
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul,
        ((fixedLenChannel n k.1 _).joint P).snd.sum_one, one_mul, ← Finset.mul_sum]
    simp_rw [hfib, Finset.sum_add_distrib]
  have hH_YX : ∀ x : Word n,
      ∑ y : DelOut n, negPLogP ((deletionDMC p hp0 hp1 n).trans x y) =
      (∑ k : Fin (n + 1), negPLogP (w k)) +
      ∑ k : Fin (n + 1), w k * ∑ y : Fin k.1 → Bool,
        negPLogP ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).trans x y) := fun x => by
    rw [Fintype.sum_sigma]
    have hfib : ∀ k : Fin (n + 1),
        ∑ y : Fin k.1 → Bool, negPLogP ((deletionDMC p hp0 hp1 n).trans x ⟨k, y⟩) =
        negPLogP (w k) + w k * ∑ y : Fin k.1 → Bool,
          negPLogP ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).trans x y) := fun k => by
      have ht : ∀ y : Fin k.1 → Bool,
          negPLogP ((deletionDMC p hp0 hp1 n).trans x ⟨k, y⟩) =
          (fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).trans x y * negPLogP (w k) +
          w k * negPLogP ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).trans x y) := fun y => by
        rw [htrans_pmf x k y, negPLogP_mul_eq (hw_nonneg k) ((fixedLenChannel n k.1 _).nonneg x y)]
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.sum_mul,
        (fixedLenChannel n k.1 _).sum_one x, one_mul, ← Finset.mul_sum]
    simp_rw [hfib, Finset.sum_add_distrib]
  rw [hH_Y]
  simp_rw [hH_YX, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
  -- Cancel ∑ k, negPLogP (w k) and swap the sums over x and k
  have hswap :
      ∑ x : Word n, P.pmf x * ∑ k : Fin (n + 1), w k * ∑ y : Fin k.1 → Bool,
        negPLogP ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).trans x y) =
      ∑ k : Fin (n + 1), w k * ∑ x : Word n, P.pmf x * ∑ y : Fin k.1 → Bool,
        negPLogP ((fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)).trans x y) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hswap]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-! ### Single-deletion coupling `I_k(P) - I_{k-1}(P)` -/

/-- Key combinatorial identity for single-bit deletion from length `k` to `k - 1`:
`∑_{y : Fin k → Bool} \binom{x}{y} · |{i : Fin k | y_{-i} = y'}| = (n - (k - 1)) · \binom{x}{y'}`. -/
lemma sum_subseqCount_deletePos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (x : Word n) (y' : Fin (k - 1) → Bool) :
    ∑ y : Fin k → Bool,
      subseqCount (List.ofFn x) (List.ofFn y) *
        (Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card =
      (n - (k - 1)) * subseqCount (List.ofFn x) (List.ofFn y') := by
  -- Bijection between {(D, idx) | |D| = k, (applyMask x D).eraseIdx idx = y'}
  -- and {(D', t) | applyMask x D' = y', D' t = false}
  let S_lhs := (Finset.univ : Finset ((Fin n → Bool) × Fin k)).filter fun p =>
    (Finset.univ.filter (fun i : Fin n => p.1 i = true)).card = k ∧
    (applyMask x p.1).eraseIdx p.2.1 = List.ofFn y'
  let S_rhs := (Finset.univ : Finset ((Fin n → Bool) × Fin n)).filter fun p =>
    applyMask x p.1 = List.ofFn y' ∧ p.1 p.2 = false
  -- First show LHS = S_lhs.card
  have hL : ∑ y : Fin k → Bool,
      subseqCount (List.ofFn x) (List.ofFn y) *
        (Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card =
      S_lhs.card := by
    simp_rw [subseqCount_eq_card_masks, ← Finset.card_product]
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨D, idx⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_filter, S_lhs]
      constructor
      · rintro ⟨y, hD, hidx⟩
        refine ⟨by rw [← length_applyMask x D, hD, List.length_ofFn], by rw [hD, hidx]⟩
      · rintro ⟨hcard, herase⟩
        have hlen : (applyMask x D).length = k := by rw [length_applyMask, hcard]
        refine ⟨fun j => (applyMask x D).get ⟨j.1, by omega⟩, ?_, ?_⟩
        · apply List.ext_getElem
          · simp [hlen]
          · intro j h1 h2; simp
        · have hof : List.ofFn (fun j : Fin k => (applyMask x D).get ⟨j.1, by omega⟩) = applyMask x D := by
            apply List.ext_getElem
            · simp [hlen]
            · intro j h1 h2; simp
          rw [hof, herase]
    · intro y₁ _ y₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro ⟨D, idx⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      apply hne; funext j
      have := congr_arg (fun l : List Bool => l[j.1]?) (h1.1.symm.trans h2.1)
      rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos j.2, dif_pos j.2] at this
      exact Option.some.inj this
  -- Next show RHS = S_rhs.card
  have hR : (n - (k - 1)) * subseqCount (List.ofFn x) (List.ofFn y') = S_rhs.card := by
    rw [subseqCount_eq_card_masks, mul_comm]
    have hfib : S_rhs.card = ∑ D ∈ Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = List.ofFn y'),
        (Finset.univ.filter (fun t : Fin n => D t = false)).card := by
      have hsub : S_rhs = (Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = List.ofFn y')).biUnion
          (fun D => (Finset.univ.filter (fun t : Fin n => D t = false)).map
            ⟨fun t => (D, t), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨D, t⟩
        simp only [S_rhs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨D, h1, t, h2, rfl⟩
        · rintro ⟨D', h1, t', h2, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨h1, h2⟩
      rw [hsub, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun D _ => Finset.card_map _
      · intro D₁ _ D₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro ⟨D, t⟩ h1 h2
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at h1 h2
        obtain ⟨_, _, h1'⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
    rw [hfib]
    have hconst : ∀ D ∈ Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = List.ofFn y'),
        (Finset.univ.filter (fun t : Fin n => D t = false)).card = n - (k - 1) := fun D hD => by
      have hmask := (Finset.mem_filter.mp hD).2
      have htrue : (Finset.univ.filter (fun t : Fin n => D t = true)).card = k - 1 := by
        rw [← length_applyMask x D, hmask, List.length_ofFn]
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun t => D t = true)
      have hfalse : Finset.univ.filter (fun t : Fin n => ¬D t = true) =
          Finset.univ.filter (fun t : Fin n => D t = false) := by
        ext t; cases D t <;> simp
      rw [hfalse, htrue, Finset.card_univ, Fintype.card_fin] at htot
      omega
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  -- Bijection S_lhs ≃ S_rhs: (D, idx) ↦ (D with idx-th surviving bit flipped to false, that position t)
  rw [hL, hR]
  have hfilt_len : ∀ D : Fin n → Bool,
      ((List.finRange n).filter (fun i => D i)).length =
      (Finset.univ.filter (fun i : Fin n => D i = true)).card := fun D => by
    have h := length_applyMask (fun _ : Fin n => false) D
    simpa [applyMask] using h
  -- Erasing the idx-th true bit of D corresponds to flipping that position t to false
  have hflip_erase : ∀ (D : Fin n → Bool) (idx : ℕ)
      (hidx : idx < ((List.finRange n).filter (fun i => D i)).length),
      let t := ((List.finRange n).filter (fun i => D i))[idx]'hidx
      ((List.finRange n).filter (fun i => if i = t then false else D i)) =
      ((List.finRange n).filter (fun i => D i)).eraseIdx idx := by
    intro D idx hidx t
    -- General lemma on any nodup list l
    have hgen : ∀ (l : List (Fin n)) (hl : l.Nodup) (j : ℕ)
        (hj : j < (l.filter (fun i => D i)).length),
        l.filter (fun i => if i = ((l.filter (fun i => D i))[j]'hj) then false else D i) =
          (l.filter (fun i => D i)).eraseIdx j := by
      intro l
      induction l with
      | nil => intro _ j hj; simp at hj
      | cons a rest ih =>
        intro hl j hj
        rw [List.nodup_cons] at hl
        cases hDa : D a
        · simp only [List.filter_cons, hDa, Bool.false_eq_true, ↓reduceIte] at hj ⊢
          have hau : a ≠ (rest.filter (fun i => D i))[j]'hj := by
            intro h
            have hmem : a ∈ rest.filter (fun i => D i) := h ▸ List.getElem_mem hj
            exact hl.1 (List.mem_filter.mp hmem).1
          simp only [hau, ↓reduceIte, hDa]
          exact ih hl.2 j hj
        · simp only [List.filter_cons, hDa, ↓reduceIte] at hj ⊢
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, ↓reduceIte, Bool.false_eq_true, List.eraseIdx_zero, List.tail_cons]
            refine List.filter_congr fun i hi => ?_
            have hia : i ≠ a := fun h => hl.1 (h ▸ hi)
            simp [hia]
          | succ j' =>
            have hj' : j' < (rest.filter (fun i => D i)).length := by simpa using hj
            have hu_mem : (rest.filter (fun i => D i))[j']'hj' ∈ rest.filter (fun i => D i) := List.getElem_mem hj'
            have hau : a ≠ (rest.filter (fun i => D i))[j']'hj' := fun h => hl.1 (h ▸ (List.mem_filter.mp hu_mem).1)
            simp only [List.getElem_cons_succ, hau, ↓reduceIte, hDa, List.eraseIdx_cons_succ]
            congr 1
            exact ih hl.2 j' hj'
    exact hgen (List.finRange n) (List.nodup_finRange n) idx hidx
  refine Finset.card_bij
    (fun (p : (Fin n → Bool) × Fin k) hp =>
      let hcard := (Finset.mem_filter.mp hp).2.1
      let hidx : p.2.1 < ((List.finRange n).filter (fun i => p.1 i)).length := by
        rw [hfilt_len]; omega
      let t := ((List.finRange n).filter (fun i => p.1 i))[p.2.1]'hidx
      (fun i => if i = t then false else p.1 i, t)) ?_ ?_ ?_
  · intro ⟨D, idx⟩ hp
    simp only [S_lhs, S_rhs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hidx : idx.1 < ((List.finRange n).filter (fun i => D i)).length := by
      rw [hfilt_len]; omega
    refine ⟨?_, by simp⟩
    unfold applyMask at hp ⊢
    rw [hflip_erase D idx.1 hidx, ← List.eraseIdx_map, hp.2]
  · intro ⟨D₁, idx₁⟩ hp₁ ⟨D₂, idx₂⟩ hp₂ heq
    simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    simp only [Prod.mk.injEq] at heq
    have hidx₁ : idx₁.1 < ((List.finRange n).filter (fun i => D₁ i)).length := by
      rw [hfilt_len]; omega
    have hidx₂ : idx₂.1 < ((List.finRange n).filter (fun i => D₂ i)).length := by
      rw [hfilt_len]; omega
    set t₁ := ((List.finRange n).filter (fun i => D₁ i))[idx₁.1]'hidx₁
    set t₂ := ((List.finRange n).filter (fun i => D₂ i))[idx₂.1]'hidx₂
    have ht : t₁ = t₂ := heq.2
    have hDt₁ : D₁ t₁ = true := (List.mem_filter.mp (List.getElem_mem hidx₁)).2
    have hDt₂ : D₂ t₂ = true := (List.mem_filter.mp (List.getElem_mem hidx₂)).2
    have hD : D₁ = D₂ := by
      funext i
      by_cases hi : i = t₁
      · subst hi; rw [hDt₁, ht, hDt₂]
      · have hi2 : i ≠ t₂ := ht ▸ hi
        have := congr_fun heq.1 i
        simpa [hi, hi2] using this
    subst hD
    have hnd : ((List.finRange n).filter (fun i => D₁ i)).Nodup := (List.nodup_finRange n).filter _
    have hidx_eq : idx₁.1 = idx₂.1 := (List.Nodup.getElem_inj_iff hnd).mp ht
    exact Prod.ext rfl (Fin.ext hidx_eq)
  · intro ⟨D', t⟩ hq
    simp only [S_rhs, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    let D : Fin n → Bool := fun i => if i = t then true else D' i
    have hcardD' : (Finset.univ.filter (fun i : Fin n => D' i = true)).card = k - 1 := by
      rw [← length_applyMask x D', hq.1, List.length_ofFn]
    have hcardD : (Finset.univ.filter (fun i : Fin n => D i = true)).card = k := by
      have hset : Finset.univ.filter (fun i : Fin n => D i = true) =
          insert t (Finset.univ.filter (fun i : Fin n => D' i = true)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, D]
        by_cases hi : i = t
        · subst hi; simp
        · simp [hi]
      have hnot : t ∉ Finset.univ.filter (fun i : Fin n => D' i = true) := by
        simp [hq.2]
      rw [hset, Finset.card_insert_of_notMem hnot, hcardD']; omega
    have ht_mem : t ∈ (List.finRange n).filter (fun i => D i) := by
      simp [D, List.mem_filter, List.mem_finRange]
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ht_mem
    have hj_lt : j < k := by rw [hfilt_len, hcardD] at hj; exact hj
    have hD'_eq : (fun i => if i = t then false else D i) = D' := by
      funext i; by_cases hi : i = t
      · subst hi; simp [hq.2]
      · simp [D, hi]
    refine ⟨(D, ⟨j, hj_lt⟩), ?_, ?_⟩
    · simp only [S_lhs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hcardD, ?_⟩
      unfold applyMask
      rw [List.eraseIdx_map, ← hflip_erase D j hj]
      have hget' : ((List.finRange n).filter (fun i => D i))[j]'hj = t := hget
      simp_rw [hget', hD'_eq]
      exact hq.1
    · simp only [Prod.mk.injEq]
      exact ⟨by simp_rw [hget]; exact hD'_eq, hget⟩

/-- Exact single-deletion mutual-information increment:
`I_k(P) - I_{k-1}(P) = (1/k) ∑_{y : Fin k → Bool} Q_k(y) ∑_{idx : Fin k} D_KL(π_P(·|y) ‖ π_P(·|y_{-idx}))`. -/
theorem fixedLenMI_sub_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (P : ProbDist (Word n)) :
    fixedLenMI P k hkn - fixedLenMI P (k - 1) (by omega) =
      (1 / (k : ℝ)) *
        ∑ y : Fin k → Bool,
          ((fixedLenChannel n k hkn).joint P).snd.pmf y *
            ∑ idx : Fin k,
              klDivergence
                (posteriorP P ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩)
                (posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hck_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hck1_pos : (0 : ℝ) < Nat.choose n (k - 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Binomial identity: k * C(n, k) = (n - (k - 1)) * C(n, k - 1)
  have hbin : (k : ℝ) * (Nat.choose n k : ℝ) = ((n - (k - 1) : ℕ) : ℝ) * (Nat.choose n (k - 1) : ℝ) := by
    have hnat : k * Nat.choose n k = (n - (k - 1)) * Nat.choose n (k - 1) := by
      have hk_eq : k - 1 + 1 = k := by omega
      have h2 := Nat.choose_succ_right_eq n (k - 1)
      rw [hk_eq] at h2
      linarith
    exact_mod_cast hnat
  -- Key marginal transition identity:
  -- (1/k) * ∑_y ∑_{idx : eraseIdx y idx = y'} W_k(y|x) = W_{k-1}(y'|x)
  have htrans_step : ∀ (x : Word n) (y' : Fin (k - 1) → Bool),
      (1 / (k : ℝ)) * ∑ y : Fin k → Bool,
        (fixedLenChannel n k hkn).trans x y *
          ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ) =
      (fixedLenChannel n (k - 1) (by omega)).trans x y' := by
    intro x y'
    simp only [fixedLenChannel]
    have hsum : ∑ y : Fin k → Bool,
        ((subseqCount (List.ofFn x) (List.ofFn y) : ℝ) / (Nat.choose n k : ℝ)) *
          ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ) =
        (((n - (k - 1) : ℕ) : ℝ) * (subseqCount (List.ofFn x) (List.ofFn y') : ℝ)) / (Nat.choose n k : ℝ) := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
      congr 1
      exact_mod_cast sum_subseqCount_deletePos hk1 hkn x y'
    rw [hsum]
    field_simp [hk_pos.ne', hck_pos.ne', hck1_pos.ne']
    nlinarith [hbin]
  -- Write I_k(P) = H(X) - H(X | Y_k) where H(X | Y_k) = ∑_y Q_k(y) H(π_y)
  have hcond_eq : ∀ (j : ℕ) (hj : j ≤ n),
      fixedLenMI P j hj = shannonEntropy P -
        ∑ y : Fin j → Bool, ((fixedLenChannel n j hj).joint P).snd.pmf y *
          shannonEntropy (posteriorP P ⟨⟨j, Nat.lt_succ_of_le hj⟩, y⟩) := fun j hj => by
    have hcj : (0 : ℝ) < Nat.choose n j := Nat.cast_pos.mpr (Nat.choose_pos hj)
    have hfac : ∀ (x : Word n) (y : Fin j → Bool),
        ((fixedLenChannel n j hj).joint P).pmf (x, y) =
        ((fixedLenChannel n j hj).joint P).snd.pmf y *
          (posteriorP P ⟨⟨j, Nat.lt_succ_of_le hj⟩, y⟩).pmf x := fun x y => by
      have hsnd : ((fixedLenChannel n j hj).joint P).snd.pmf y =
          subseqMass P ⟨⟨j, Nat.lt_succ_of_le hj⟩, y⟩ / (Nat.choose n j : ℝ) := by
        simp only [ProbDist.snd, DMC.joint, fixedLenChannel, subseqMass]
        simp_rw [mul_div_assoc', ← Finset.sum_div]
      rw [hsnd]
      by_cases hm : 0 < subseqMass P ⟨⟨j, Nat.lt_succ_of_le hj⟩, y⟩
      · simp only [posteriorP, hm, ↓reduceDIte, DMC.joint, fixedLenChannel]
        field_simp [hcj.ne', hm.ne']
      · have hm0 : subseqMass P ⟨⟨j, Nat.lt_succ_of_le hj⟩, y⟩ = 0 :=
          le_antisymm (not_lt.mp hm) (subseqMass_nonneg P _)
        have hterm0 : P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y) : ℝ) = 0 := by
          have hle := Finset.single_le_sum (f := fun x' : Word n => P.pmf x' * (subseqCount (List.ofFn x') (List.ofFn y) : ℝ))
            (fun x' _ => mul_nonneg (P.nonneg x') (Nat.cast_nonneg _)) (Finset.mem_univ x)
          have hge : 0 ≤ P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y) : ℝ) :=
            mul_nonneg (P.nonneg x) (Nat.cast_nonneg _)
          have : subseqMass P ⟨⟨j, Nat.lt_succ_of_le hj⟩, y⟩ =
              ∑ x' : Word n, P.pmf x' * (subseqCount (List.ofFn x') (List.ofFn y) : ℝ) := rfl
          linarith
        simp only [DMC.joint, fixedLenChannel, hm0, zero_div, zero_mul]
        rw [mul_div_assoc', hterm0, zero_div]
    have hce := condEntropy_eq_sum_cond ((fixedLenChannel n j hj).joint P)
      (fun y => posteriorP P ⟨⟨j, Nat.lt_succ_of_le hj⟩, y⟩) hfac
    unfold fixedLenMI DMC.mutualInfo mutualInfo
    unfold condEntropy at hce
    have hfst : ((fixedLenChannel n j hj).joint P).fst = P := by
      apply probDist_ext; intro x
      simp only [ProbDist.fst, DMC.joint, ← Finset.mul_sum, (fixedLenChannel n j hj).sum_one, mul_one]
    rw [hfst]
    linarith
  rw [hcond_eq k hkn, hcond_eq (k - 1) (by omega)]
  -- Now expand RHS KL divergence directly!
  -- For any y with Q_k(y) > 0 and idx : Fin k, supp(π_y) ⊆ supp(π_{y_{-idx}})!
  have hkl_expand : ∀ (y : Fin k → Bool) (idx : Fin k),
      ((fixedLenChannel n k hkn).joint P).snd.pmf y *
        klDivergence
          (posteriorP P ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩)
          (posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)) =
      -((fixedLenChannel n k hkn).joint P).snd.pmf y *
        shannonEntropy (posteriorP P ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩) -
      ∑ x : Word n, ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
        log2 ((posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)).pmf x) := by
    intro y idx
    set y_out : DelOut n := ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩
    set y_del : DelOut n := deletePos y_out idx
    have hsnd : ((fixedLenChannel n k hkn).joint P).snd.pmf y = subseqMass P y_out / (Nat.choose n k : ℝ) := by
      simp only [ProbDist.snd, DMC.joint, fixedLenChannel, subseqMass, y_out]
      simp_rw [mul_div_assoc', ← Finset.sum_div]
    by_cases hm : 0 < subseqMass P y_out
    · have hQ_pos : 0 < ((fixedLenChannel n k hkn).joint P).snd.pmf y := by rw [hsnd]; positivity
      have hfac_x : ∀ x : Word n,
          ((fixedLenChannel n k hkn).joint P).pmf (x, y) =
          ((fixedLenChannel n k hkn).joint P).snd.pmf y * (posteriorP P y_out).pmf x := fun x => by
        rw [hsnd]; simp only [posteriorP, hm, ↓reduceDIte, DMC.joint, fixedLenChannel]
        change P.pmf x * ((subseqCount (List.ofFn x) (List.ofFn y) : ℝ) / (Nat.choose n k : ℝ)) =
          (subseqMass P y_out / (Nat.choose n k : ℝ)) *
          (P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y) : ℝ) / subseqMass P y_out)
        field_simp [hck_pos.ne', hm.ne']
      -- Show subseqCount x y_del ≥ subseqCount x y_out > 0 whenever (posteriorP P y_out).pmf x > 0
      have hdel_pos : ∀ x : Word n, 0 < (posteriorP P y_out).pmf x →
          0 < (posteriorP P y_del).pmf x := by
        intro x hx
        simp only [posteriorP, hm, ↓reduceDIte] at hx
        have hP_pos : 0 < P.pmf x := by
          by_contra h; push_neg at h
          have h0 : P.pmf x = 0 := le_antisymm h (P.nonneg x)
          simp [h0] at hx
        have hcnt_pos : 0 < subseqCount (List.ofFn x) (List.ofFn y) := by
          by_contra h; push_neg at h
          have h0 : subseqCount (List.ofFn x) (List.ofFn y) = 0 := Nat.eq_zero_of_le_zero h
          simp [y_out, h0] at hx
        -- Since subseqCount x y > 0, there is a mask D with applyMask x D = y; erasing idx gives a mask for y_del!
        rw [subseqCount_eq_card_masks] at hcnt_pos
        obtain ⟨D, hD⟩ := Finset.card_pos.mp hcnt_pos
        have hDmask : applyMask x D = List.ofFn y := (Finset.mem_filter.mp hD).2
        have hcnt_del_pos : 0 < subseqCount (List.ofFn x) (List.ofFn y_del.2) := by
          rw [subseqCount_eq_card_masks, Finset.card_pos]
          -- Drop the idx-th true bit of D
          have hlen_f : ((List.finRange n).filter (fun i => D i)).length = k := by
            have := congr_arg List.length hDmask
            simpa [applyMask] using this
          have hidx_lt : idx.1 < ((List.finRange n).filter (fun i => D i)).length := by omega
          let t := ((List.finRange n).filter (fun i => D i))[idx.1]'hidx_lt
          let D' : Fin n → Bool := fun i => if i = t then false else D i
          refine ⟨D', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          -- Prove applyMask x D' = (applyMask x D).eraseIdx idx.1
          have hgen : ∀ (l : List (Fin n)) (hl : l.Nodup) (j : ℕ)
              (hj : j < (l.filter (fun i => D i)).length),
              l.filter (fun i => if i = ((l.filter (fun i => D i))[j]'hj) then false else D i) =
                (l.filter (fun i => D i)).eraseIdx j := by
            intro l
            induction l with
            | nil => intro _ j hj; simp at hj
            | cons a rest ih =>
              intro hl j hj
              rw [List.nodup_cons] at hl
              cases hDa : D a
              · simp only [List.filter_cons, hDa, Bool.false_eq_true, ↓reduceIte] at hj ⊢
                have hau : a ≠ (rest.filter (fun i => D i))[j]'hj :=
                  fun h => hl.1 (h ▸ (List.mem_filter.mp (List.getElem_mem hj)).1)
                simp only [hau, ↓reduceIte, hDa]; exact ih hl.2 j hj
              · simp only [List.filter_cons, hDa, ↓reduceIte] at hj ⊢
                cases j with
                | zero =>
                  simp only [List.getElem_cons_zero, ↓reduceIte, Bool.false_eq_true, List.eraseIdx_zero, List.tail_cons]
                  refine List.filter_congr fun i hi => ?_
                  have hia : i ≠ a := fun h => hl.1 (h ▸ hi)
                  simp [hia]
                | succ j' =>
                  have hj' : j' < (rest.filter (fun i => D i)).length := by simpa using hj
                  have hau : a ≠ (rest.filter (fun i => D i))[j']'hj' :=
                    fun h => hl.1 (h ▸ (List.mem_filter.mp (List.getElem_mem hj')).1)
                  simp only [List.getElem_cons_succ, hau, ↓reduceIte, hDa, List.eraseIdx_cons_succ]
                  congr 1; exact ih hl.2 j' hj'
          have hfe := hgen (List.finRange n) (List.nodup_finRange n) idx.1 hidx_lt
          unfold applyMask
          rw [hfe, ← List.eraseIdx_map]
          change (applyMask x D).eraseIdx idx.1 = List.ofFn y_del.2
          rw [hDmask, ofFn_deletePos]
        have hm_del : 0 < subseqMass P y_del := by
          calc 0 < P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y_del.2) : ℝ) :=
                mul_pos hP_pos (Nat.cast_pos.mpr hcnt_del_pos)
            _ ≤ subseqMass P y_del := Finset.single_le_sum
                (fun x' _ => mul_nonneg (P.nonneg x') (Nat.cast_nonneg _)) (Finset.mem_univ x)
        simp only [posteriorP, hm_del, ↓reduceDIte]
        exact div_pos (mul_pos hP_pos (Nat.cast_pos.mpr hcnt_del_pos)) hm_del
      -- Expand klDivergence
      unfold klDivergence shannonEntropy
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hfac_x x]
      by_cases hx0 : (posteriorP P y_out).pmf x = 0
      · rw [hx0]
        simp only [le_refl, ↓reduceIte, negPLogP, mul_zero, zero_mul, sub_zero, neg_zero]
      · have hx_pos : 0 < (posteriorP P y_out).pmf x :=
          lt_of_le_of_ne ((posteriorP P y_out).nonneg x) (Ne.symm hx0)
        have hq_pos : 0 < (posteriorP P y_del).pmf x := hdel_pos x hx_pos
        rw [if_neg (not_le.mpr hx_pos)]
        unfold negPLogP log2
        rw [if_neg (not_le.mpr hx_pos), Real.log_div hx_pos.ne' hq_pos.ne']
        ring
    · have hm0 : subseqMass P y_out = 0 := le_antisymm (not_lt.mp hm) (subseqMass_nonneg P _)
      have hQ0 : ((fixedLenChannel n k hkn).joint P).snd.pmf y = 0 := by rw [hsnd, hm0, zero_div]
      have hJ0 : ∀ x : Word n, ((fixedLenChannel n k hkn).joint P).pmf (x, y) = 0 := fun x => by
        have hle : ((fixedLenChannel n k hkn).joint P).pmf (x, y) ≤ ((fixedLenChannel n k hkn).joint P).snd.pmf y :=
          Finset.single_le_sum (fun x' _ => ((fixedLenChannel n k hkn).joint P).nonneg (x', y)) (Finset.mem_univ x)
        linarith [((fixedLenChannel n k hkn).joint P).nonneg (x, y)]
      simp [hQ0, hJ0]
  -- Sum hkl_expand over y and idx
  have hrhs_split :
      (1 / (k : ℝ)) * ∑ y : Fin k → Bool,
        ((fixedLenChannel n k hkn).joint P).snd.pmf y *
          ∑ idx : Fin k, klDivergence
            (posteriorP P ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩)
            (posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)) =
      -(∑ y : Fin k → Bool, ((fixedLenChannel n k hkn).joint P).snd.pmf y *
          shannonEntropy (posteriorP P ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩)) -
      (1 / (k : ℝ)) * ∑ y : Fin k → Bool, ∑ idx : Fin k, ∑ x : Word n,
        ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
          log2 ((posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)).pmf x) := by
    have hinner : ∀ y : Fin k → Bool,
        ((fixedLenChannel n k hkn).joint P).snd.pmf y *
          ∑ idx : Fin k, klDivergence
            (posteriorP P ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩)
            (posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)) =
        (k : ℝ) * (-((fixedLenChannel n k hkn).joint P).snd.pmf y *
          shannonEntropy (posteriorP P ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩)) -
        ∑ idx : Fin k, ∑ x : Word n,
          ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
            log2 ((posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)).pmf x) := fun y => by
      rw [Finset.mul_sum]
      simp_rw [hkl_expand y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_sub_distrib, mul_sub]
    congr 1
    rw [← Finset.mul_sum, ← mul_assoc, one_div_mul_cancel hk_pos.ne', one_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrhs_split]
  -- Evaluate the cross-entropy sum by grouping over y' = deletePos y idx
  have hcross :
      -(1 / (k : ℝ)) * ∑ y : Fin k → Bool, ∑ idx : Fin k, ∑ x : Word n,
        ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
          log2 ((posteriorP P (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx)).pmf x) =
      ∑ y' : Fin (k - 1) → Bool, ((fixedLenChannel n (k - 1) (by omega)).joint P).snd.pmf y' *
        shannonEntropy (posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩) := by
    -- For each (y, idx), deletePos ⟨k, y⟩ idx = ⟨k - 1, y'⟩ where List.ofFn y' = (List.ofFn y).eraseIdx idx
    let delFn (y : Fin k → Bool) (idx : Fin k) : Fin (k - 1) → Bool :=
      (deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx).2
    have hdel_out : ∀ y idx,
        deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx =
        ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, delFn y idx⟩ := fun _ _ => rfl
    simp_rw [hdel_out]
    -- Group sum over (y, idx) by y' = delFn y idx
    have hgroup :
        ∑ y : Fin k → Bool, ∑ idx : Fin k, ∑ x : Word n,
          ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
            log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, delFn y idx⟩).pmf x) =
        ∑ y' : Fin (k - 1) → Bool, ∑ x : Word n,
          (∑ y : Fin k → Bool, ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
            ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ)) *
          log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x) := by
      -- Insert ∑ y', if delFn y idx = y' then ... else 0
      calc _ = ∑ y : Fin k → Bool, ∑ idx : Fin k, ∑ y' : Fin (k - 1) → Bool, ∑ x : Word n,
                if delFn y idx = y' then
                  ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                    log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)
                else 0 := by
              refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun idx _ => ?_
              rw [Finset.sum_eq_single (delFn y idx)]
              · simp
              · intro y' _ hy'; apply Finset.sum_eq_zero; intro x _; simp [Ne.symm hy']
              · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ y' : Fin (k - 1) → Bool, ∑ x : Word n, ∑ y : Fin k → Bool, ∑ idx : Fin k,
                if delFn y idx = y' then
                  ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                    log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)
                else 0 := by
              -- Commute sums: (y, idx, y', x) → (y', x, y, idx)
              trans (∑ y' : Fin (k - 1) → Bool, ∑ y : Fin k → Bool, ∑ idx : Fin k, ∑ x : Word n,
                if delFn y idx = y' then
                  ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                    log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)
                else 0)
              · calc _ = ∑ y : Fin k → Bool, ∑ y' : Fin (k - 1) → Bool, ∑ idx : Fin k, ∑ x : Word n,
                      if delFn y idx = y' then
                        ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                          log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)
                      else 0 := Finset.sum_congr rfl fun y _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
              · refine Finset.sum_congr rfl fun y' _ => ?_
                calc _ = ∑ y : Fin k → Bool, ∑ x : Word n, ∑ idx : Fin k,
                      if delFn y idx = y' then
                        ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                          log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)
                      else 0 := Finset.sum_congr rfl fun y _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              have hiff : ∀ idx : Fin k, delFn y idx = y' ↔ (List.ofFn y).eraseIdx idx.1 = List.ofFn y' := by
                intro idx
                have hof_del : List.ofFn (delFn y idx) = (List.ofFn y).eraseIdx idx.1 :=
                  ofFn_deletePos ⟨⟨k, Nat.lt_succ_of_le hkn⟩, y⟩ idx
                constructor
                · intro h; rw [← h, hof_del]
                · intro h; funext j
                  have hof : List.ofFn (delFn y idx) = List.ofFn y' := hof_del.trans h
                  have := congr_arg (fun l : List Bool => l[j.1]?) hof
                  rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos j.2, dif_pos j.2] at this
                  exact Option.some.inj this
              have hfilt : (∑ idx : Fin k, if delFn y idx = y' then
                  ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                    log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)
                  else 0) =
                ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ) *
                  (((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                    log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)) := by
                trans (∑ idx ∈ Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y'),
                  (((fixedLenChannel n k hkn).joint P).pmf (x, y) *
                    log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)))
                · rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl fun idx _ => by
                    by_cases h : delFn y idx = y'
                    · rw [if_pos h, if_pos ((hiff idx).mp h)]
                    · rw [if_neg h, if_neg (fun h' => h ((hiff idx).mpr h'))]
                · rw [Finset.sum_const, nsmul_eq_mul]
              rw [hfilt]; ring
    rw [hgroup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    -- Use htrans_step to turn the inner sum over y into ((fixedLenChannel n (k - 1)).joint P).pmf (x, y')
    have hcoeff : ∀ x : Word n,
        (1 / (k : ℝ)) * (∑ y : Fin k → Bool, ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
          ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ)) =
        ((fixedLenChannel n (k - 1) (by omega)).joint P).pmf (x, y') := fun x => by
      simp only [DMC.joint]
      calc (1 / (k : ℝ)) * ∑ y : Fin k → Bool, P.pmf x * (fixedLenChannel n k hkn).trans x y *
              ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ)
          = P.pmf x * ((1 / (k : ℝ)) * ∑ y : Fin k → Bool, (fixedLenChannel n k hkn).trans x y *
              ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
        _ = P.pmf x * (fixedLenChannel n (k - 1) (by omega)).trans x y' := by rw [htrans_step x y']
    -- Factor ((fixedLenChannel n (k - 1)).joint P).pmf (x, y') = Q_{k-1}(y') * (posteriorP P y').pmf x
    unfold shannonEntropy
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : -(1 / (k : ℝ)) * ((∑ y : Fin k → Bool, ((fixedLenChannel n k hkn).joint P).pmf (x, y) *
        ((Finset.univ.filter (fun idx : Fin k => (List.ofFn y).eraseIdx idx.1 = List.ofFn y')).card : ℝ)) *
        log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x)) =
      -((fixedLenChannel n (k - 1) (by omega)).joint P).pmf (x, y') *
        log2 ((posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x) := by
      rw [← hcoeff x]; ring
    rw [h1]
    have hfac : ((fixedLenChannel n (k - 1) (by omega)).joint P).pmf (x, y') =
        ((fixedLenChannel n (k - 1) (by omega)).joint P).snd.pmf y' *
          (posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x := by
      have hsnd : ((fixedLenChannel n (k - 1) (by omega)).joint P).snd.pmf y' =
          subseqMass P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩ / (Nat.choose n (k - 1) : ℝ) := by
        simp only [ProbDist.snd, DMC.joint, fixedLenChannel, subseqMass]
        simp_rw [mul_div_assoc', ← Finset.sum_div]
      rw [hsnd]
      by_cases hm : 0 < subseqMass P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩
      · simp only [posteriorP, hm, ↓reduceDIte, DMC.joint, fixedLenChannel]
        field_simp [hck1_pos.ne', hm.ne']
      · have hm0 : subseqMass P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩ = 0 :=
          le_antisymm (not_lt.mp hm) (subseqMass_nonneg P _)
        have hterm0 : P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y') : ℝ) = 0 := by
          have hle := Finset.single_le_sum
            (f := fun x' : Word n => P.pmf x' * (subseqCount (List.ofFn x') (List.ofFn y') : ℝ))
            (fun x' _ => mul_nonneg (P.nonneg x') (Nat.cast_nonneg _)) (Finset.mem_univ x)
          have hge : 0 ≤ P.pmf x * (subseqCount (List.ofFn x) (List.ofFn y') : ℝ) :=
            mul_nonneg (P.nonneg x) (Nat.cast_nonneg _)
          have : subseqMass P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩ =
              ∑ x' : Word n, P.pmf x' * (subseqCount (List.ofFn x') (List.ofFn y') : ℝ) := rfl
          linarith
        simp only [DMC.joint, fixedLenChannel, hm0, zero_div, zero_mul]
        rw [mul_div_assoc', hterm0, zero_div]
    rw [hfac]
    by_cases hp0 : (posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x = 0
    · simp [hp0, negPLogP]
    · have hp_pos : 0 < (posteriorP P ⟨⟨k - 1, Nat.lt_succ_of_le (by omega)⟩, y'⟩).pmf x :=
        lt_of_le_of_ne ((posteriorP P _).nonneg x) (Ne.symm hp0)
      simp only [negPLogP, not_le.mpr hp_pos, ↓reduceIte]; ring
  linarith

/-- **Theorem 5, Part 1a (`thm:differential`, Deletion I-MMSE Identity):**
For any `n ≥ 1`, any input distribution `P` on `{0, 1}^n`, and any `p ∈ (0, 1)`,
`d/dp I_P(X^n; Y(p)) = (1/p) 𝔼_{Y=Y(p)} [ ∑_{r=1}^{R(Y)} ℓ_r(Y) D_KL(π_P(·|Y) ‖ π_P(·|Y_{-r})) ]`. -/
theorem thm_differential_immse {n : ℕ} (hn : 1 ≤ n) (P : ProbDist (Word n))
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun q => deletionChannelMI (1 - q) n P)
      ((1 / p) * ∑ y : DelOut n, ((deletionDMC p hp0.le hp1.le n).joint P).snd.pmf y *
        ((runs (List.ofFn y.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
          (ℓ : ℝ) * klDivergence (posteriorP P y) (posteriorP P (deleteRun y rIdx)))).sum) p := by
  -- Use Bernstein decomposition on a neighborhood (0, 1) of p
  have heq : (fun q => deletionChannelMI (1 - q) n P) =ᶠ[𝓝 p]
      (fun q => ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1) *
        fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2)) := by
    filter_upwards [Ioo_mem_nhds hp0 hp1] with q hq
    exact bernstein_decomp hq.1.le hq.2.le P
  refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
  -- Differentiate each Bernstein term
  have hterm : ∀ k : Fin (n + 1),
      HasDerivAt (fun q : ℝ => (Nat.choose n k.1 : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1) *
        fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2))
        ((Nat.choose n k.1 : ℝ) *
          ((k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) -
           ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1)) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2)) p := fun k => by
    have h1 : HasDerivAt (fun q : ℝ => q ^ k.1) ((k.1 : ℝ) * p ^ (k.1 - 1)) p :=
      hasDerivAt_pow k.1 p
    have h2 : HasDerivAt (fun q : ℝ => (1 - q) ^ (n - k.1))
        (-(((n - k.1 : ℕ) : ℝ) * (1 - p) ^ (n - k.1 - 1))) p := by
      have hc := (hasDerivAt_pow (n - k.1) (1 - p)).comp p ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
      exact hc.congr_deriv (by ring)
    have h3 := (h1.const_mul (Nat.choose n k.1 : ℝ)).mul h2
    have h4 := h3.mul_const (fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2))
    convert h4 using 1
    ring
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (n + 1)))) (fun k _ => hterm k)
  convert hsum using 1
  -- Show the Bernstein derivative equals (1/p) * ∑_{k=1}^n C(n,k) p^k (1-p)^{n-k} * k * (I_k - I_{k-1})
  -- and then match with the run-grouped KL sum!
  have hderiv_alg :
      ∑ k : Fin (n + 1),
        (Nat.choose n k.1 : ℝ) *
          ((k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) -
           ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1)) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) =
      (1 / p) * ∑ k : Fin n,
        (Nat.choose n (k.1 + 1) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (n - (k.1 + 1)) *
          ((k.1 + 1 : ℕ) : ℝ) *
          (fixedLenMI P (k.1 + 1) (by omega) - fixedLenMI P k.1 (by omega)) := by
    -- Split into + and - sums, reindex using (k+1) C(n, k+1) = (n - k) C(n, k)
    have hsplit : ∀ k : Fin (n + 1),
        (Nat.choose n k.1 : ℝ) *
          ((k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) -
           ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1)) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) =
        (Nat.choose n k.1 : ℝ) * (k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) -
        (Nat.choose n k.1 : ℝ) * ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) := fun k => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hpos_sum :
        ∑ k : Fin (n + 1),
          (Nat.choose n k.1 : ℝ) * (k.1 : ℝ) * p ^ (k.1 - 1) * (1 - p) ^ (n - k.1) *
            fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) =
        ∑ k : Fin n,
          (Nat.choose n (k.1 + 1) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - (k.1 + 1)) *
            fixedLenMI P (k.1 + 1) (by omega) := by
      rw [Fin.sum_univ_succ]; simp
    have hneg_sum :
        ∑ k : Fin (n + 1),
          (Nat.choose n k.1 : ℝ) * ((n - k.1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - k.1 - 1) *
            fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) =
        ∑ k : Fin n,
          (Nat.choose n (k.1 + 1) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) * p ^ k.1 * (1 - p) ^ (n - (k.1 + 1)) *
            fixedLenMI P k.1 (by omega) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc, Nat.sub_self, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hbin : (Nat.choose n (k.1 + 1) : ℝ) * ((k.1 + 1 : ℕ) : ℝ) =
          (Nat.choose n k.1 : ℝ) * ((n - k.1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq n k.1
      have hexp : n - k.1 - 1 = n - (k.1 + 1) := by omega
      rw [hexp, hbin]
    rw [hpos_sum, hneg_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; field_simp [hp0.ne']
  rw [hderiv_alg]
  congr 1
  -- Rewrite RHS sum over DelOut n by fibers k : Fin (n + 1); k = 0 contributes 0
  rw [Fintype.sum_sigma, Fin.sum_univ_succ]
  have hzero_fib : ∑ y : Fin (0 : Fin (n + 1)).1 → Bool,
      ((deletionDMC p hp0.le hp1.le n).joint P).snd.pmf ⟨0, y⟩ *
        ((runs (List.ofFn y)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
          (ℓ : ℝ) * klDivergence (posteriorP P ⟨0, y⟩) (posteriorP P (deleteRun ⟨0, y⟩ rIdx)))).sum = 0 := by
    apply Finset.sum_eq_zero; intro y _
    have hof : List.ofFn y = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; rfl)
    rw [hof]
    simp [runs]
  rw [hzero_fib, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_pos : (0 : ℝ) < (k.1 + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsub_mi := fixedLenMI_sub_eq (by omega : 1 ≤ k.1 + 1) (by omega : k.1 + 1 ≤ n) P
  simp only [Nat.add_sub_cancel] at hsub_mi
  rw [hsub_mi]
  have hcancel :
      (Nat.choose n (k.1 + 1) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (n - (k.1 + 1)) *
        ((k.1 + 1 : ℕ) : ℝ) *
        ((1 / ((k.1 + 1 : ℕ) : ℝ)) *
          ∑ y : Fin (k.1 + 1) → Bool,
            ((fixedLenChannel n (k.1 + 1) (by omega)).joint P).snd.pmf y *
              ∑ idx : Fin (k.1 + 1),
                klDivergence (posteriorP P ⟨k.succ, y⟩) (posteriorP P (deletePos ⟨k.succ, y⟩ idx))) =
      ∑ y : Fin (k.1 + 1) → Bool,
        ((deletionDMC p hp0.le hp1.le n).joint P).snd.pmf ⟨k.succ, y⟩ *
          ∑ idx : Fin (k.1 + 1),
            klDivergence (posteriorP P ⟨k.succ, y⟩) (posteriorP P (deletePos ⟨k.succ, y⟩ idx)) := by
    have hmul : (Nat.choose n (k.1 + 1) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (n - (k.1 + 1)) *
        ((k.1 + 1 : ℕ) : ℝ) * (1 / ((k.1 + 1 : ℕ) : ℝ)) =
        (Nat.choose n (k.1 + 1) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (n - (k.1 + 1)) := by
      field_simp [hk_pos.ne']
    rw [← mul_assoc, hmul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_assoc]
    congr 1
    simp only [ProbDist.snd, DMC.joint, deletionDMC, fixedLenChannel]
    have hchoose : (0 : ℝ) < Nat.choose n (k.1 + 1) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold deletionProb
    simp only [List.length_ofFn, sub_sub_cancel]
    rw [if_pos (by exact Nat.le_of_lt_succ k.succ.2 : k.succ.1 ≤ n)]
    change (Nat.choose n (k.1 + 1) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (n - (k.1 + 1)) *
        (P.pmf x * ((subseqCount (List.ofFn x) (List.ofFn y) : ℝ) / (Nat.choose n (k.1 + 1) : ℝ))) =
      P.pmf x * ((subseqCount (List.ofFn x) (List.ofFn y) : ℝ) * p ^ (k.1 + 1) * (1 - p) ^ (n - (k.1 + 1)))
    field_simp [hchoose.ne']
  refine (Finset.sum_congr rfl fun y _ => ?_).trans hcancel.symm
  congr 1
  exact (sum_deletePos_eq_sum_runs ⟨k.succ, y⟩ (fun y' => klDivergence (posteriorP P ⟨k.succ, y⟩) (posteriorP P y'))).symm

/-! ### Strict concavity, unique maximizer, and Danskin's envelope theorem for `J_n(p)` -/

/-- Convex combination of two `ProbDist`s. -/
noncomputable def mixDist {α : Type*} [Fintype α] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (P₁ P₂ : ProbDist α) : ProbDist α where
  pmf a := t * P₁.pmf a + (1 - t) * P₂.pmf a
  nonneg a := add_nonneg (mul_nonneg ht0 (P₁.nonneg a)) (mul_nonneg (by linarith) (P₂.nonneg a))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P₁.sum_one, P₂.sum_one]; ring

/-- Strict concavity of Shannon entropy: for `P₁ ≠ P₂` and `t ∈ (0, 1)`,
`H(t P₁ + (1 - t) P₂) > t H(P₁) + (1 - t) H(P₂)`. -/
theorem shannonEntropy_strictConcave {α : Type*} [Fintype α]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {P₁ P₂ : ProbDist α} (hne : P₁ ≠ P₂) :
    t * shannonEntropy P₁ + (1 - t) * shannonEntropy P₂ <
      shannonEntropy (mixDist t ht0.le ht1.le P₁ P₂) := by
  let M := mixDist t ht0.le ht1.le P₁ P₂
  -- Identity: H(M) - t H(P₁) - (1-t) H(P₂) = t D_KL(P₁ ‖ M) + (1-t) D_KL(P₂ ‖ M)
  have hid : shannonEntropy M - (t * shannonEntropy P₁ + (1 - t) * shannonEntropy P₂) =
      t * klDivergence P₁ M + (1 - t) * klDivergence P₂ M := by
    unfold shannonEntropy klDivergence
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hM : M.pmf a = t * P₁.pmf a + (1 - t) * P₂.pmf a := rfl
    by_cases h1 : P₁.pmf a = 0 <;> by_cases h2 : P₂.pmf a = 0
    · simp [hM, h1, h2, negPLogP]
    · have h2p : 0 < P₂.pmf a := lt_of_le_of_ne (P₂.nonneg a) (Ne.symm h2)
      have hMp : 0 < M.pmf a := by rw [hM, h1]; nlinarith
      rw [hM, h1, mul_zero, zero_add] at hMp ⊢
      simp only [h1, negPLogP, le_refl, ↓reduceIte, not_le.mpr h2p, not_le.mpr hMp, log2,
        Real.log_div h2p.ne' hMp.ne']
      ring
    · have h1p : 0 < P₁.pmf a := lt_of_le_of_ne (P₁.nonneg a) (Ne.symm h1)
      have hMp : 0 < M.pmf a := by rw [hM, h2]; nlinarith
      rw [hM, h2, mul_zero, add_zero] at hMp ⊢
      simp only [h2, negPLogP, le_refl, ↓reduceIte, not_le.mpr h1p, not_le.mpr hMp, log2,
        Real.log_div h1p.ne' hMp.ne']
      ring
    · have h1p : 0 < P₁.pmf a := lt_of_le_of_ne (P₁.nonneg a) (Ne.symm h1)
      have h2p : 0 < P₂.pmf a := lt_of_le_of_ne (P₂.nonneg a) (Ne.symm h2)
      have hMp : 0 < M.pmf a := by rw [hM]; nlinarith
      simp only [negPLogP, not_le.mpr h1p, not_le.mpr h2p, not_le.mpr hMp, ↓reduceIte, log2,
        Real.log_div h1p.ne' hMp.ne', Real.log_div h2p.ne' hMp.ne']
      rw [hM]; ring
  have h1_ac : ∀ a, M.pmf a = 0 → P₁.pmf a = 0 := fun a h => by
    have hM : t * P₁.pmf a + (1 - t) * P₂.pmf a = 0 := h
    have := P₁.nonneg a; have := P₂.nonneg a; nlinarith
  have h2_ac : ∀ a, M.pmf a = 0 → P₂.pmf a = 0 := fun a h => by
    have hM : t * P₁.pmf a + (1 - t) * P₂.pmf a = 0 := h
    have := P₁.nonneg a; have := P₂.nonneg a; nlinarith
  have hkl1 : 0 ≤ klDivergence P₁ M := klDivergence_nonneg P₁ M h1_ac
  have hkl2 : 0 ≤ klDivergence P₂ M := klDivergence_nonneg P₂ M h2_ac
  have hne1 : P₁ ≠ M := by
    intro h; apply hne; apply probDist_ext; intro a
    have ha := congr_arg (fun d => d.pmf a) h
    have hM : M.pmf a = t * P₁.pmf a + (1 - t) * P₂.pmf a := rfl
    rw [hM] at ha; nlinarith
  have hkl1_pos : 0 < klDivergence P₁ M := by
    refine lt_of_le_of_ne hkl1 fun h => hne1 ?_
    exact (klDivergence_eq_zero_iff P₁ M h1_ac).mp h.symm
  nlinarith

/-- Strict concavity of `P ↦ I_P(X^n; Y(p))` for `p ∈ (0, 1)`. -/
theorem deletionChannelMI_strictConcave {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {P₁ P₂ : ProbDist (Word n)} (hne : P₁ ≠ P₂) :
    t * deletionChannelMI (1 - p) n P₁ + (1 - t) * deletionChannelMI (1 - p) n P₂ <
      deletionChannelMI (1 - p) n (mixDist t ht0.le ht1.le P₁ P₂) := by
  let W := deletionDMC p hp0.le hp1.le n
  have hmi : ∀ P, deletionChannelMI (1 - p) n P =
      shannonEntropy (W.joint P).snd - ∑ x, P.pmf x * ∑ y, negPLogP (W.trans x y) := fun P => by
    rw [← deletionDMC_mutualInfo_eq p hp0.le hp1.le n P]
    exact mutualInfo_eq_entropy_output_sub W P
  rw [hmi, hmi, hmi]
  -- Output distribution of mixDist is mixDist of output distributions
  have hout_mix : (W.joint (mixDist t ht0.le ht1.le P₁ P₂)).snd =
      mixDist t ht0.le ht1.le (W.joint P₁).snd (W.joint P₂).snd := by
    apply probDist_ext; intro y
    simp only [ProbDist.snd, DMC.joint, mixDist]
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  -- Output distributions are distinct because on full-length outputs |y| = n, Q_P(⟨n, x⟩) = p^n P(x)!
  have hout_ne : (W.joint P₁).snd ≠ (W.joint P₂).snd := by
    intro h; apply hne; apply probDist_ext; intro x
    have hy := congr_arg (fun d => d.pmf ⟨⟨n, Nat.lt_succ_self n⟩, x⟩) h
    have hfull : ∀ P : ProbDist (Word n),
        (W.joint P).snd.pmf ⟨⟨n, Nat.lt_succ_self n⟩, x⟩ = p ^ n * P.pmf x := fun P => by
      simp only [ProbDist.snd, DMC.joint, W, deletionDMC]
      rw [Finset.sum_eq_single x]
      · unfold deletionProb
        simp only [List.length_ofFn, le_refl, ↓reduceIte, sub_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        have hcnt : subseqCount (List.ofFn x) (List.ofFn x) = 1 := by
          rw [subseqCount_eq_card_masks]
          have hfilt : Finset.univ.filter (fun D : Fin n → Bool => applyMask x D = List.ofFn x) = {fun _ => true} := by
            ext D; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hD
              have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
                rw [← length_applyMask x D, hD, List.length_ofFn]
              have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
                (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
              funext i
              have hi : i ∈ Finset.univ.filter (fun i : Fin n => D i = true) := by rw [hall]; exact Finset.mem_univ i
              exact (Finset.mem_filter.mp hi).2
            · rintro rfl; unfold applyMask; simp [List.ofFn_eq_map]
          rw [hfilt, Finset.card_singleton]
        rw [hcnt]; norm_num; ring
      · intro x' _ hx'
        unfold deletionProb
        simp only [List.length_ofFn, le_refl, ↓reduceIte]
        have hcnt0 : subseqCount (List.ofFn x') (List.ofFn x) = 0 := by
          rw [subseqCount_eq_card_masks, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro D hD
          have hmask := (Finset.mem_filter.mp hD).2
          have hcard : (Finset.univ.filter (fun i : Fin n => D i = true)).card = n := by
            rw [← length_applyMask x' D, hmask, List.length_ofFn]
          have hall := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            (show (Finset.univ : Finset (Fin n)).card ≤ _ by rw [hcard, Finset.card_univ, Fintype.card_fin])
          have hDtrue : D = fun _ => true := by
            funext i
            have hi : i ∈ Finset.univ.filter (fun i : Fin n => D i = true) := by rw [hall]; exact Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
          subst hDtrue
          have heq : List.ofFn x' = List.ofFn x := by simpa [applyMask, List.ofFn_eq_map] using hmask
          apply hx'; funext i
          have := congr_arg (fun l : List Bool => l[i.1]?) heq
          rw [List.getElem?_ofFn, List.getElem?_ofFn, dif_pos i.2, dif_pos i.2] at this
          exact Option.some.inj this
        simp [hcnt0]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [hfull P₁, hfull P₂] at hy
    exact mul_left_cancel₀ (pow_pos hp0 n).ne' hy
  have hsc := shannonEntropy_strictConcave ht0 ht1 hout_ne
  rw [← hout_mix] at hsc
  have hlin : ∑ x, (mixDist t ht0.le ht1.le P₁ P₂).pmf x * ∑ y, negPLogP (W.trans x y) =
      t * (∑ x, P₁.pmf x * ∑ y, negPLogP (W.trans x y)) +
      (1 - t) * (∑ x, P₂.pmf x * ∑ y, negPLogP (W.trans x y)) := by
    simp only [mixDist, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  linarith

/-- Continuity of `negPLogP` on `ℝ`. -/
lemma continuous_negPLogP : Continuous negPLogP := by
  have h1 : Continuous (fun x : ℝ => -(x * Real.log x / Real.log 2)) :=
    ((Real.continuous_mul_log).div_const (Real.log 2)).neg
  have h2 : Continuous (fun x : ℝ => -(max x 0 * Real.log (max x 0) / Real.log 2)) :=
    h1.comp (continuous_id.max continuous_const)
  refine h2.congr fun x => ?_
  unfold negPLogP log2
  by_cases hx : x ≤ 0
  · simp [hx, max_eq_right hx]
  · have hxp : 0 < x := not_le.mp hx
    simp [hx, max_eq_left hxp.le]; ring

lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun a => ∑ b ∈ s, f b a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    have h1 : (fun a => ∑ x ∈ insert b s, f x a) = fun a => f b a + ∑ x ∈ s, f x a := by
      funext a; exact Finset.sum_insert hb
    rw [h1]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma continuousOn_sum_finset {α β : Type*} [TopologicalSpace α] {t : Set α} (s : Finset β)
    (f : β → α → ℝ) (hf : ∀ b ∈ s, ContinuousOn (f b) t) :
    ContinuousOn (fun a => ∑ b ∈ s, f b a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert b s hb ih =>
    have h1 : (fun a => ∑ x ∈ insert b s, f x a) = fun a => f b a + ∑ x ∈ s, f x a := by
      funext a; exact Finset.sum_insert hb
    rw [h1]
    exact (hf b (Finset.mem_insert_self b s)).add (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- The probability simplex `simplex n ⊆ (Word n → ℝ)` is compact. -/
def simplexSet (n : ℕ) : Set (Word n → ℝ) :=
  { f | (∀ x, 0 ≤ f x) ∧ ∑ x : Word n, f x = 1 }

lemma isCompact_simplexSet (n : ℕ) : IsCompact (simplexSet n) := by
  have hsub : simplexSet n ⊆ Set.pi Set.univ (fun _ : Word n => Set.Icc (0 : ℝ) 1) := by
    intro f ⟨h0, h1⟩ x _
    refine ⟨h0 x, ?_⟩
    have hle := Finset.single_le_sum (fun y _ => h0 y) (Finset.mem_univ x)
    linarith
  have hclosed : IsClosed (simplexSet n) := by
    have h1 : IsClosed { f : Word n → ℝ | ∀ x, 0 ≤ f x } := by
      have heq : { f : Word n → ℝ | ∀ x, 0 ≤ f x } = ⋂ x : Word n, { f | 0 ≤ f x } := by
        ext f; simp
      rw [heq]; exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)
    have h2 : IsClosed { f : Word n → ℝ | ∑ x : Word n, f x = 1 } :=
      isClosed_eq (continuous_sum_finset _ _ fun x _ => continuous_apply x) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Construct a `ProbDist` from a point in `simplexSet n`. -/
def toProbDist {n : ℕ} (f : Word n → ℝ) (hf : f ∈ simplexSet n) : ProbDist (Word n) where
  pmf := f
  nonneg := hf.1
  sum_one := hf.2

open Classical in
/-- Joint continuity of `(f, p) ↦ I_f(X^n; Y(p))` on `simplexSet n × [0, 1]` (via `deletionDMC`). -/
lemma continuousOn_MI_joint (n : ℕ) :
    ContinuousOn (fun q : (Word n → ℝ) × ℝ =>
      if h : q.1 ∈ simplexSet n ∧ q.2 ∈ Set.Icc (0 : ℝ) 1 then
        deletionChannelMI (1 - q.2) n (toProbDist q.1 h.1)
      else 0) (simplexSet n ×ˢ Set.Icc (0 : ℝ) 1) := by
  -- Express as explicit continuous function of (f, p)
  let Φ : (Word n → ℝ) × ℝ → ℝ := fun ⟨f, p⟩ =>
    (∑ y : DelOut n, negPLogP (∑ x : Word n, f x * deletionProb (1 - p) (List.ofFn x) (List.ofFn y.2))) -
    ∑ x : Word n, f x * ∑ y : DelOut n, negPLogP (deletionProb (1 - p) (List.ofFn x) (List.ofFn y.2))
  have hΦ_cont : Continuous Φ := by
    have hdel : ∀ (x : Word n) (y : DelOut n),
        Continuous (fun p : ℝ => deletionProb (1 - p) (List.ofFn x) (List.ofFn y.2)) := fun x y => by
      unfold deletionProb
      by_cases h : (List.ofFn y.2).length ≤ (List.ofFn x).length
      · simp only [h, ↓reduceIte, sub_sub_cancel]
        exact (continuous_const.mul (continuous_id.pow _)).mul ((continuous_const.sub continuous_id).pow _)
      · simp only [h, ↓reduceIte]; exact continuous_const
    have h1 : Continuous (fun q : (Word n → ℝ) × ℝ =>
        ∑ y : DelOut n, negPLogP (∑ x : Word n, q.1 x * deletionProb (1 - q.2) (List.ofFn x) (List.ofFn y.2))) :=
      continuous_sum_finset _ _ fun y _ => continuous_negPLogP.comp
        (continuous_sum_finset _ _ fun x _ =>
          ((continuous_apply x).comp continuous_fst).mul ((hdel x y).comp continuous_snd))
    have h2 : Continuous (fun q : (Word n → ℝ) × ℝ =>
        ∑ x : Word n, q.1 x * ∑ y : DelOut n, negPLogP (deletionProb (1 - q.2) (List.ofFn x) (List.ofFn y.2))) :=
      continuous_sum_finset _ _ fun x _ =>
        ((continuous_apply x).comp continuous_fst).mul
          (continuous_sum_finset _ _ fun y _ => continuous_negPLogP.comp ((hdel x y).comp continuous_snd))
    exact h1.sub h2
  refine hΦ_cont.continuousOn.congr fun ⟨f, p⟩ hfp => ?_
  dsimp only
  rw [dif_pos ⟨hfp.1, hfp.2⟩]
  rw [← deletionDMC_mutualInfo_eq p hfp.2.1 hfp.2.2 n (toProbDist f hfp.1)]
  rw [mutualInfo_eq_entropy_output_sub]
  rfl

/-- Existence and uniqueness of the capacity-achieving input distribution `P_n^*(p)` for `p ∈ (0, 1)`. -/
theorem existsUnique_maximizer_J {n : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃! P : ProbDist (Word n), deletionChannelMI (1 - p) n P = J n p := by
  classical
  have hne : (simplexSet n).Nonempty :=
    ⟨fun x => if x = fun _ => false then 1 else 0,
     fun x => by by_cases hx : x = fun _ => false <;> simp [hx], by simp⟩
  let g : (Word n → ℝ) → ℝ := fun f =>
    if h : f ∈ simplexSet n then deletionChannelMI (1 - p) n (toProbDist f h) else 0
  have hg_cont : ContinuousOn g (simplexSet n) := by
    have hcomp := (continuousOn_MI_joint n).comp
      (Continuous.continuousOn (continuous_id.prodMk continuous_const : Continuous fun f : Word n → ℝ => (f, p)))
      (fun f hf => ⟨hf, hp0.le, hp1.le⟩)
    refine hcomp.congr fun f hf => ?_
    simp [g, hf, hp0.le, hp1.le]
  obtain ⟨fstar, hfstar, hmax⟩ := (isCompact_simplexSet n).exists_isMaxOn hne hg_cont
  let Pstar := toProbDist fstar hfstar
  have hPstar_eq : deletionChannelMI (1 - p) n Pstar = J n p := by
    apply le_antisymm
    · exact deletionChannelMI_le_J hp0.le hp1.le n Pstar
    · unfold J binaryDeletionMaxMI
      refine csSup_le ⟨_, ⟨Pstar, rfl⟩⟩ ?_
      rintro _ ⟨P, rfl⟩
      have hPmem : P.pmf ∈ simplexSet n := ⟨P.nonneg, P.sum_one⟩
      have hle := hmax hPmem
      simpa [g, hPmem, hfstar, Pstar, toProbDist] using hle
  refine ⟨Pstar, hPstar_eq, fun Q hQ => ?_⟩
  by_contra hneQ
  have hsc := deletionChannelMI_strictConcave hp0 hp1 (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hneQ
  have hle : deletionChannelMI (1 - p) n (mixDist (1 / 2) (by norm_num) (by norm_num) Q Pstar) ≤ J n p :=
    deletionChannelMI_le_J hp0.le hp1.le n _
  linarith

/-- Maximizing input laws converge to the unique maximizing law at any interior
survival probability. The selections may be given by any maximizing family. -/
theorem maximizer_J_pmf_continuity {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (Pstar : ProbDist (Word n)) (hPstar : deletionChannelMI (1 - p) n Pstar = J n p)
    (Pmax : ∀ q : ℝ, 0 < q → q < 1 → ProbDist (Word n))
    (hPmax_spec : ∀ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
      deletionChannelMI (1 - q) n (Pmax q hq0 hq1) = J n q) :
    ∀ ε > 0, ∃ δ > 0, ∀ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
      |q - p| < δ → dist (Pmax q hq0 hq1).pmf Pstar.pmf < ε := by
  classical
  intro ε hε
  by_contra hnot
  push_neg at hnot
  -- Extract sequence q_k → p with dist (Pmax q_k).pmf Pstar.pmf ≥ ε
  have hseq : ∀ k : ℕ, ∃ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
      |q - p| < 1 / ((k : ℝ) + 1) ∧ ε ≤ dist (Pmax q hq0 hq1).pmf Pstar.pmf := fun k => by
    obtain ⟨q, hq0, hq1, hlt, hge⟩ := hnot (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨q, hq0, hq1, hlt, hge⟩
  choose qseq hq0s hq1s hq_dist hP_dist using hseq
  let fseq : ℕ → Word n → ℝ := fun k => (Pmax (qseq k) (hq0s k) (hq1s k)).pmf
  have hf_mem : ∀ k, fseq k ∈ simplexSet n := fun k =>
    ⟨(Pmax (qseq k) (hq0s k) (hq1s k)).nonneg, (Pmax (qseq k) (hq0s k) (hq1s k)).sum_one⟩
  obtain ⟨f₀, hf₀, φ, hφ_mono, hφ_lim⟩ := (isCompact_simplexSet n).tendsto_subseq hf_mem
  have hq_lim : Tendsto (qseq ∘ φ) atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hle : N ≤ φ k := le_trans hk (hφ_mono.id_le k)
    have h1 : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hle 1)
    exact (hq_dist (φ k)).trans_le (h1.trans hN.le)
  -- Pass to limit in I_{fseq (φ k)}(qseq (φ k)) ≥ I_{Pstar}(qseq (φ k))
  have hpair_lim : Tendsto (fun k => (fseq (φ k), qseq (φ k))) atTop (𝓝 (f₀, p)) :=
    hφ_lim.prodMk_nhds hq_lim
  have hMI_L : Tendsto (fun k => deletionChannelMI (1 - qseq (φ k)) n (Pmax (qseq (φ k)) (hq0s (φ k)) (hq1s (φ k))))
      atTop (𝓝 (deletionChannelMI (1 - p) n (toProbDist f₀ hf₀))) := by
    have hmem0 : (f₀, p) ∈ simplexSet n ×ˢ Set.Icc (0 : ℝ) 1 := ⟨hf₀, hp0.le, hp1.le⟩
    have hc := (continuousOn_MI_joint n).continuousWithinAt hmem0
    have hlim := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_lim
      (Eventually.of_forall fun k => ⟨hf_mem (φ k), (hq0s (φ k)).le, (hq1s (φ k)).le⟩))
    rw [dif_pos ⟨hf₀, hp0.le, hp1.le⟩] at hlim
    refine hlim.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply]
    rw [dif_pos ⟨hf_mem (φ k), (hq0s (φ k)).le, (hq1s (φ k)).le⟩]
    rfl
  have hMI_R : Tendsto (fun k => deletionChannelMI (1 - qseq (φ k)) n Pstar)
      atTop (𝓝 (deletionChannelMI (1 - p) n Pstar)) := by
    have hmemP : (Pstar.pmf, p) ∈ simplexSet n ×ˢ Set.Icc (0 : ℝ) 1 := ⟨⟨Pstar.nonneg, Pstar.sum_one⟩, hp0.le, hp1.le⟩
    have hc := (continuousOn_MI_joint n).continuousWithinAt hmemP
    have hlim := hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds hq_lim)
      (Eventually.of_forall fun k => ⟨⟨Pstar.nonneg, Pstar.sum_one⟩, (hq0s (φ k)).le, (hq1s (φ k)).le⟩))
    rw [dif_pos ⟨⟨Pstar.nonneg, Pstar.sum_one⟩, hp0.le, hp1.le⟩] at hlim
    refine hlim.congr' (Eventually.of_forall fun k => ?_)
    simp only [Function.comp_apply]
    rw [dif_pos ⟨⟨Pstar.nonneg, Pstar.sum_one⟩, (hq0s (φ k)).le, (hq1s (φ k)).le⟩]
    rfl
  have hge_lim : deletionChannelMI (1 - p) n Pstar ≤ deletionChannelMI (1 - p) n (toProbDist f₀ hf₀) := by
    refine le_of_tendsto_of_tendsto hMI_R hMI_L (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [hPmax_spec (qseq (φ k)) (hq0s (φ k)) (hq1s (φ k))]
    exact deletionChannelMI_le_J (hq0s (φ k)).le (hq1s (φ k)).le n Pstar
  have hf₀_max : deletionChannelMI (1 - p) n (toProbDist f₀ hf₀) = J n p :=
    le_antisymm (deletionChannelMI_le_J hp0.le hp1.le n _) (hPstar ▸ hge_lim)
  have hf₀_eq : toProbDist f₀ hf₀ = Pstar :=
    (existsUnique_maximizer_J hp0 hp1).unique hf₀_max hPstar
  have hdist0 : dist f₀ Pstar.pmf = 0 := by rw [← hf₀_eq]; exact dist_self _
  have hdist_lim : Tendsto (fun k => dist (fseq (φ k)) Pstar.pmf) atTop (𝓝 0) := by
    rw [← hdist0]; exact hφ_lim.dist tendsto_const_nhds
  have hge_eps : ε ≤ 0 := ge_of_tendsto hdist_lim (Eventually.of_forall fun k => hP_dist (φ k))
  linarith

/-- **Theorem 5, Part 1b (`thm:differential`, Danskin's Envelope Theorem for `J_n(p)`):**
For every `n ≥ 1` and `p ∈ (0, 1)`, `J_n` is differentiable at `p`, and its derivative equals
the Deletion I-MMSE formula evaluated at the unique maximizer `P_n^*(p)`. -/
theorem thm_differential_J_deriv {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (Pstar : ProbDist (Word n)) (hPstar : deletionChannelMI (1 - p) n Pstar = J n p) :
    HasDerivAt (fun q => J n q)
      ((1 / p) * ∑ y : DelOut n, ((deletionDMC p hp0.le hp1.le n).joint Pstar).snd.pmf y *
        ((runs (List.ofFn y.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
          (ℓ : ℝ) * klDivergence (posteriorP Pstar y) (posteriorP Pstar (deleteRun y rIdx)))).sum) p := by
  classical
  -- Define the Bernstein derivative function D(f, q) on simplexSet n × ℝ (continuous!)
  let Dfn : (Word n → ℝ) × ℝ → ℝ := fun ⟨f, q⟩ =>
    if h : f ∈ simplexSet n then
      ∑ k : Fin (n + 1),
        (Nat.choose n k.1 : ℝ) *
          ((k.1 : ℝ) * q ^ (k.1 - 1) * (1 - q) ^ (n - k.1) -
           ((n - k.1 : ℕ) : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1 - 1)) *
          fixedLenMI (toProbDist f h) k.1 (Nat.lt_succ_iff.mp k.2)
    else 0
  have hD_cont : ContinuousOn Dfn (simplexSet n ×ˢ Set.univ) := by
    -- Each fixedLenMI is continuous on simplexSet n
    have hfl_cont : ∀ (k : Fin (n + 1)),
        ContinuousOn (fun f : Word n → ℝ =>
          if h : f ∈ simplexSet n then fixedLenMI (toProbDist f h) k.1 (Nat.lt_succ_iff.mp k.2) else 0)
          (simplexSet n) := fun k => by
      let Wk := fixedLenChannel n k.1 (Nat.lt_succ_iff.mp k.2)
      let Ψ : (Word n → ℝ) → ℝ := fun f =>
        (∑ y : Fin k.1 → Bool, negPLogP (∑ x : Word n, f x * Wk.trans x y)) -
        ∑ x : Word n, f x * ∑ y : Fin k.1 → Bool, negPLogP (Wk.trans x y)
      have hΨ : Continuous Ψ :=
        (continuous_sum_finset _ _ fun y _ => continuous_negPLogP.comp
          (continuous_sum_finset _ _ fun x _ => (continuous_apply x).mul continuous_const)).sub
          (continuous_sum_finset _ _ fun x _ => (continuous_apply x).mul continuous_const)
      refine hΨ.continuousOn.congr fun f hf => ?_
      rw [dif_pos hf]; unfold fixedLenMI; rw [mutualInfo_eq_entropy_output_sub]; rfl
    let D' : (Word n → ℝ) × ℝ → ℝ := fun q =>
      ∑ k : Fin (n + 1),
        (Nat.choose n k.1 : ℝ) *
          ((k.1 : ℝ) * q.2 ^ (k.1 - 1) * (1 - q.2) ^ (n - k.1) -
           ((n - k.1 : ℕ) : ℝ) * q.2 ^ k.1 * (1 - q.2) ^ (n - k.1 - 1)) *
          (if h : q.1 ∈ simplexSet n then fixedLenMI (toProbDist q.1 h) k.1 (Nat.lt_succ_iff.mp k.2) else 0)
    have hD'_cont : ContinuousOn D' (simplexSet n ×ˢ Set.univ) :=
      continuousOn_sum_finset _ _ fun k _ =>
        ((Continuous.continuousOn (by
          exact continuous_const.mul
            (((continuous_const.mul (continuous_snd.pow _)).mul ((continuous_const.sub continuous_snd).pow _)).sub
             ((continuous_const.mul (continuous_snd.pow _)).mul ((continuous_const.sub continuous_snd).pow _))))).mul
          ((hfl_cont k).comp continuousOn_fst (fun x hx => hx.1)))
    refine hD'_cont.congr fun ⟨f, q⟩ hfq => ?_
    simp [Dfn, D', hfq.1]
  -- Derivative of q ↦ I_P(q) equals Dfn (P.pmf, q)
  have hhasDeriv_P : ∀ (P : ProbDist (Word n)) (q : ℝ), 0 < q → q < 1 →
      HasDerivAt (fun r => deletionChannelMI (1 - r) n P) (Dfn (P.pmf, q)) q := fun P q hq0 hq1 => by
    have heq : (fun r => deletionChannelMI (1 - r) n P) =ᶠ[𝓝 q]
        (fun r => ∑ k : Fin (n + 1), (Nat.choose n k.1 : ℝ) * r ^ k.1 * (1 - r) ^ (n - k.1) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2)) := by
      filter_upwards [Ioo_mem_nhds hq0 hq1] with r hr
      exact bernstein_decomp hr.1.le hr.2.le P
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq
    have hterm : ∀ k : Fin (n + 1),
        HasDerivAt (fun r : ℝ => (Nat.choose n k.1 : ℝ) * r ^ k.1 * (1 - r) ^ (n - k.1) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2))
          ((Nat.choose n k.1 : ℝ) *
            ((k.1 : ℝ) * q ^ (k.1 - 1) * (1 - q) ^ (n - k.1) -
             ((n - k.1 : ℕ) : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1 - 1)) *
            fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2)) q := fun k => by
      have h1 := hasDerivAt_pow k.1 q
      have h2 : HasDerivAt (fun r : ℝ => (1 - r) ^ (n - k.1))
          (-(((n - k.1 : ℕ) : ℝ) * (1 - q) ^ (n - k.1 - 1))) q := by
        have hc := (hasDerivAt_pow (n - k.1) (1 - q)).comp q
          ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id q))
        exact hc.congr_deriv (by ring)
      convert ((h1.const_mul (Nat.choose n k.1 : ℝ)).mul h2).mul_const
        (fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2)) using 1; ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ => hterm k)
    have hPmem : P.pmf ∈ simplexSet n := ⟨P.nonneg, P.sum_one⟩
    have hD_eq : Dfn (P.pmf, q) = ∑ k : Fin (n + 1),
        (Nat.choose n k.1 : ℝ) *
          ((k.1 : ℝ) * q ^ (k.1 - 1) * (1 - q) ^ (n - k.1) -
           ((n - k.1 : ℕ) : ℝ) * q ^ k.1 * (1 - q) ^ (n - k.1 - 1)) *
          fixedLenMI P k.1 (Nat.lt_succ_iff.mp k.2) := by
      simp [Dfn, hPmem]; rfl
    rw [hD_eq]; exact hsum
  -- Match target derivative with Dfn (Pstar.pmf, p)
  have htarget_eq : Dfn (Pstar.pmf, p) =
      (1 / p) * ∑ y : DelOut n, ((deletionDMC p hp0.le hp1.le n).joint Pstar).snd.pmf y *
        ((runs (List.ofFn y.2)).zipIdx.map (fun ⟨(_, ℓ), rIdx⟩ =>
          (ℓ : ℝ) * klDivergence (posteriorP Pstar y) (posteriorP Pstar (deleteRun y rIdx)))).sum :=
    (hhasDeriv_P Pstar p hp0 hp1).unique (thm_differential_immse hn Pstar hp0 hp1)
  rw [← htarget_eq]
  -- Choose maximizer P_q for every q ∈ (0, 1)
  let Pmax : ∀ q : ℝ, 0 < q → q < 1 → ProbDist (Word n) := fun q hq0 hq1 =>
    Classical.choose (existsUnique_maximizer_J (n := n) hq0 hq1).exists
  have hPmax_spec : ∀ (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1),
      deletionChannelMI (1 - q) n (Pmax q hq0 hq1) = J n q := fun q hq0 hq1 =>
    Classical.choose_spec (existsUnique_maximizer_J (n := n) hq0 hq1).exists
  have hmax_cont := maximizer_J_pmf_continuity hp0 hp1 Pstar hPstar Pmax hPmax_spec
  -- Now prove HasDerivAt (J n) (Dfn (Pstar.pmf, p)) p directly via ε-δ slope sandwich!
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- By continuity of Dfn at (Pstar.pmf, p), find η > 0
  have hD_at : ContinuousWithinAt Dfn (simplexSet n ×ˢ Set.univ) (Pstar.pmf, p) :=
    hD_cont.continuousWithinAt ⟨⟨Pstar.nonneg, Pstar.sum_one⟩, Set.mem_univ p⟩
  rw [Metric.continuousWithinAt_iff] at hD_at
  obtain ⟨η, hη, hD_close⟩ := hD_at ε hε
  obtain ⟨δ₁, hδ₁, hP_close⟩ := hmax_cont η hη
  let δ := min (min δ₁ η) (min p (1 - p))
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hη) (lt_min hp0 (by linarith))
  have hmem : Set.Ioo (-δ) δ \ {0} ∈ 𝓝[≠] (0 : ℝ) := by
    rw [Metric.mem_nhdsWithin_iff]
    refine ⟨δ, hδ, fun t ⟨ht, hne⟩ => ⟨?_, hne⟩⟩
    have hlt : dist t 0 < δ := Metric.mem_ball.mp ht
    rw [Real.dist_eq, sub_zero, abs_lt] at hlt
    exact hlt
  filter_upwards [hmem] with t ⟨⟨ht1, ht2⟩, ht0⟩
  have htp0 : 0 < p + t := by have := min_le_right (min δ₁ η) (min p (1 - p)); have := min_le_left p (1 - p); linarith
  have htp1 : p + t < 1 := by have := min_le_right (min δ₁ η) (min p (1 - p)); have := min_le_right p (1 - p); linarith
  have htabs : |t| < δ := abs_lt.mpr ⟨ht1, ht2⟩
  have htabs_η : |t| < η := htabs.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have htabs_δ₁ : |t| < δ₁ := htabs.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  -- Apply MVT to Pstar and to P_t = Pmax (p + t) between p and p + t!
  let Pt := Pmax (p + t) htp0 htp1
  have hPt_dist : dist Pt.pmf Pstar.pmf < η := hP_close (p + t) htp0 htp1 (by simpa using htabs_δ₁)
  -- For both Pstar and Pt, |I_P(p+t) - I_P(p) - t * Dfn(Pstar, p)| < ε * |t|
  have hmvt_bound : ∀ (P : ProbDist (Word n)), dist P.pmf Pstar.pmf < η →
      |((deletionChannelMI (1 - (p + t)) n P - deletionChannelMI (1 - p) n P) / t) -
        Dfn (Pstar.pmf, p)| < ε := fun P hPdist => by
    -- By MVT, ∃ ξ between p and p + t with (I_P(p+t) - I_P(p)) / t = Dfn (P.pmf, ξ)
    have hξ : ∃ ξ : ℝ, |ξ - p| < η ∧
        (deletionChannelMI (1 - (p + t)) n P - deletionChannelMI (1 - p) n P) / t = Dfn (P.pmf, ξ) := by
      rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
      · have hd : ∀ x ∈ Set.Icc (p + t) p,
            HasDerivAt (fun r => deletionChannelMI (1 - r) n P) (Dfn (P.pmf, x)) x := fun x hx =>
          hhasDeriv_P P x (by linarith [hx.1]) (by linarith [hx.2])
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r => deletionChannelMI (1 - r) n P)
          (fun x => Dfn (P.pmf, x)) (by linarith : p + t < p)
          (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
          (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_lt]; constructor <;> linarith [hξ_mem.1, hξ_mem.2, abs_lt.mp htabs_η]
        · have h1 : (deletionChannelMI (1 - p) n P - deletionChannelMI (1 - (p + t)) n P) / (p - (p + t)) =
              (deletionChannelMI (1 - (p + t)) n P - deletionChannelMI (1 - p) n P) / t := by
            field_simp [ht0]; ring
          linarith
      · have hd : ∀ x ∈ Set.Icc p (p + t),
            HasDerivAt (fun r => deletionChannelMI (1 - r) n P) (Dfn (P.pmf, x)) x := fun x hx =>
          hhasDeriv_P P x (by linarith [hx.1]) (by linarith [hx.2])
        obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun r => deletionChannelMI (1 - r) n P)
          (fun x => Dfn (P.pmf, x)) (by linarith : p < p + t)
          (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
          (fun x hx => hd x ⟨hx.1.le, hx.2.le⟩)
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_lt]; constructor <;> linarith [hξ_mem.1, hξ_mem.2, abs_lt.mp htabs_η]
        · have h1 : p + t - p = t := by ring
          rw [h1] at hξ_eq; exact hξ_eq.symm
    obtain ⟨ξ, hξ_lt, hξ_eq⟩ := hξ
    rw [hξ_eq]
    have hdist_pair : dist (P.pmf, ξ) (Pstar.pmf, p) < η := by
      rw [Prod.dist_eq]
      exact max_lt hPdist (by rwa [Real.dist_eq])
    exact hD_close ⟨⟨P.nonneg, P.sum_one⟩, Set.mem_univ ξ⟩ hdist_pair
  have hB1 := hmvt_bound Pstar (by rw [dist_self]; exact hη)
  have hB2 := hmvt_bound Pt hPt_dist
  -- Sandwich (J n (p + t) - J n p) / t between the Pstar and Pt slopes!
  have hJ_ge : deletionChannelMI (1 - (p + t)) n Pstar - deletionChannelMI (1 - p) n Pstar ≤
      J n (p + t) - J n p := by
    rw [hPstar]; linarith [deletionChannelMI_le_J htp0.le htp1.le n Pstar]
  have hJ_le : J n (p + t) - J n p ≤
      deletionChannelMI (1 - (p + t)) n Pt - deletionChannelMI (1 - p) n Pt := by
    rw [← hPmax_spec (p + t) htp0 htp1]
    linarith [deletionChannelMI_le_J hp0.le hp1.le n Pt]
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div]
  rcases lt_or_gt_of_ne ht0 with ht_neg | ht_pos
  · have hinv : t⁻¹ ≤ 0 := inv_nonpos.mpr ht_neg.le
    have h1 : (deletionChannelMI (1 - (p + t)) n Pt - deletionChannelMI (1 - p) n Pt) / t ≤
        (J n (p + t) - J n p) / t := by
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right hJ_le hinv
    have h2 : (J n (p + t) - J n p) / t ≤
        (deletionChannelMI (1 - (p + t)) n Pstar - deletionChannelMI (1 - p) n Pstar) / t := by
      simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right hJ_ge hinv
    rw [abs_lt] at hB1 hB2 ⊢
    constructor <;> linarith
  · have h1 := div_le_div_of_nonneg_right hJ_ge ht_pos.le
    have h2 := div_le_div_of_nonneg_right hJ_le ht_pos.le
    rw [abs_lt] at hB1 hB2 ⊢
    constructor <;> linarith

end InfoTheory.PaperProofs.DeletionChannelCapacityBounds
