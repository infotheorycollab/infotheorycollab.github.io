import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EntropyContinuity
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.BetaFromHCG
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbedPrim
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColPrim
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset Metric Filter Topology

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Render UpperCut
namespace EntropicConverse

/-! ### Base-$k$ encoding and marginal entropy approximation -/

def digitAt (k i j : ℕ) : ℕ := (j / k ^ i) % k

def projMask (m k mask j : ℕ) : ℕ :=
  ((List.range m).filter (fun i => mask.testBit i)).foldl
    (fun acc i => acc + digitAt k i j * k ^ i) 0

def fiberCount (m k mask N : ℕ) (l : List ℕ) (y : ℕ) : ℕ :=
  (((List.range N).filter (fun j => decide (projMask m k mask j = y))).map
    (fun j => l.getD j 0)).sum

def entNum (m k D q mask : ℕ) (l : List ℕ) : ℕ :=
  let N := k ^ m
  let ys := ((List.range N).map (projMask m k mask)).dedup
  (ys.map (fun y =>
    let c := fiberCount m k mask N l y
    if c = 0 then 0 else c * approxLog2 D c q)).sum

lemma foldl_add_term (f : ℕ → ℕ) (xs : List ℕ) (init : ℕ) :
    xs.foldl (fun acc i => acc + f i) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

lemma sum_digits_unique {m k : ℕ} (hk : 0 < k) {f g : ℕ → ℕ}
    (hf : ∀ i < m, f i < k) (hg : ∀ i < m, g i < k)
    (heq : ∑ i ∈ Finset.range m, f i * k ^ i = ∑ i ∈ Finset.range m, g i * k ^ i) :
    ∀ i < m, f i = g i := by
  induction m generalizing f g with
  | zero => intro i hi; omega
  | succ m ih =>
    have hsplit (h : ℕ → ℕ) :
        ∑ i ∈ Finset.range (m + 1), h i * k ^ i =
          h 0 + k * ∑ i ∈ Finset.range m, h (i + 1) * k ^ i := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]; ring
    rw [hsplit f, hsplit g] at heq
    have h0 : f 0 = g 0 := by
      have hmod := congrArg (· % k) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (Nat.succ_pos m)), Nat.mod_eq_of_lt (hg 0 (Nat.succ_pos m))] at hmod
      exact hmod
    have hrest : ∑ i ∈ Finset.range m, f (i + 1) * k ^ i =
        ∑ i ∈ Finset.range m, g (i + 1) * k ^ i := by
      have h1 : k * ∑ i ∈ Finset.range m, f (i + 1) * k ^ i =
          k * ∑ i ∈ Finset.range m, g (i + 1) * k ^ i := by omega
      exact Nat.eq_of_mul_eq_mul_left hk h1
    intro i hi
    cases i with
    | zero => exact h0
    | succ i =>
      exact ih (fun j hj => hf (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => hg (j + 1) (Nat.succ_lt_succ hj)) hrest i (Nat.lt_of_succ_lt_succ hi)

lemma digitAt_base {m k : ℕ} (hk : 0 < k) (x : Fin m → Fin k) :
    let j := ∑ i : Fin m, (x i).val * k ^ i.val
    j < k ^ m ∧ ∀ i : Fin m, digitAt k i.val j = (x i).val := by
  induction m with
  | zero =>
    refine ⟨by simp, fun i => Fin.elim0 i⟩
  | succ m ih =>
    let x' : Fin m → Fin k := fun i => x i.succ
    obtain ⟨hj', hd'⟩ := ih x'
    let j' := ∑ i : Fin m, (x' i).val * k ^ i.val
    have hj_eq : ∑ i : Fin (m + 1), (x i).val * k ^ i.val = (x 0).val + k * j' := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, mul_one, j', x', Fin.val_succ, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]; ring
    rw [hj_eq]
    refine ⟨?_, ?_⟩
    · have h1 : (x 0).val + 1 ≤ k := (x 0).isLt
      have h2 : j' + 1 ≤ k ^ m := hj'
      calc (x 0).val + k * j' < k + k * j' := by omega
        _ = k * (j' + 1) := by ring
        _ ≤ k * k ^ m := Nat.mul_le_mul_left k h2
        _ = k ^ (m + 1) := by rw [pow_succ']
    · intro i
      refine Fin.cases ?_ ?_ i
      · simp only [digitAt, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (x 0).isLt]
      · intro r
        simp only [digitAt, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (x 0).isLt, zero_add]
        exact hd' r

def tupleEquiv {m k : ℕ} (hk : 0 < k) : Fin (k ^ m) ≃ (Fin m → Fin k) where
  toFun j i := ⟨digitAt k i.val j.val, Nat.mod_lt _ hk⟩
  invFun x := ⟨∑ i : Fin m, (x i).val * k ^ i.val, (digitAt_base hk x).1⟩
  left_inv j := by
    apply Fin.ext
    have hbase : ∀ (m : ℕ) (j : ℕ), j < k ^ m →
        ∑ i : Fin m, digitAt k i.val j * k ^ i.val = j := by
      intro m
      induction m with
      | zero => intro j hj; simp at hj ⊢; omega
      | succ m ih =>
        intro j hj
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, mul_one, digitAt, Nat.div_one, Fin.val_succ, pow_succ']
        have hlt : j / k < k ^ m := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
        have hsum : ∑ i : Fin m, ((j / (k * k ^ i.val)) % k) * (k * k ^ i.val) =
            k * ∑ i : Fin m, digitAt k i.val (j / k) * k ^ i.val := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Nat.div_div_eq_div_mul]; simp only [digitAt]; ring
        rw [hsum, ih (j / k) hlt]
        exact (Nat.mod_add_div j k)
    exact hbase m j.val j.isLt
  right_inv x := by
    funext i
    apply Fin.ext
    exact (digitAt_base hk x).2 i

lemma projMask_eq_iff {m k : ℕ} (hk : 0 < k) (S : Finset (Fin m)) (j1 j2 : Fin (k ^ m)) :
    projMask m k (CertGadget.bits S) j1.val = projMask m k (CertGadget.bits S) j2.val ↔
      (fun i : S => tupleEquiv hk j1 i.1) = (fun i : S => tupleEquiv hk j2 i.1) := by
  have hval (j : Fin (k ^ m)) :
      projMask m k (CertGadget.bits S) j.val =
        ∑ i ∈ Finset.range m, (if (CertGadget.bits S).testBit i then digitAt k i j.val else 0) * k ^ i := by
    unfold projMask
    rw [foldl_add_term, zero_add]
    let l := (List.range m).filter (fun i => (CertGadget.bits S).testBit i)
    have hnodup : l.Nodup := List.nodup_range.filter _
    rw [← List.sum_toFinset _ hnodup]
    have hfin : l.toFinset = (Finset.range m).filter (fun i => (CertGadget.bits S).testBit i) := by
      ext i; simp [l]
    rw [hfin, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [hval j1, hval j2]
  constructor
  · intro heq
    have hall := sum_digits_unique hk
      (fun i _ => by split_ifs; exact Nat.mod_lt _ hk; exact hk)
      (fun i _ => by split_ifs; exact Nat.mod_lt _ hk; exact hk) heq
    funext ⟨i, hi⟩
    apply Fin.ext
    have hb : (CertGadget.bits S).testBit i.val = true := (CertGadget.mem_bits S i).mpr hi
    have hi' := hall i.val i.isLt
    simp only [hb, ↓reduceIte] at hi'
    exact hi'
  · intro heq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < m := Finset.mem_range.mp hi
    by_cases hb : (CertGadget.bits S).testBit i = true
    · have hmem : ⟨i, hi'⟩ ∈ S := (CertGadget.mem_bits S ⟨i, hi'⟩).mp hb
      have hdig : digitAt k i j1.val = digitAt k i j2.val :=
        congrArg Fin.val (congrFun heq ⟨⟨i, hi'⟩, hmem⟩)
      simp [hb, hdig]
    · simp [hb]

/-- Rational distribution on `Fin m → Fin k` represented by a grid list `l ∈ grid (k^m) D`. -/
def listDist {m k D : ℕ} (hk : 0 < k) (hD : 0 < D) (l : List ℕ)
    (hl : l ∈ grid (k ^ m) D) : ProbDist (Fin m → Fin k) where
  pmf x := (l.getD ((tupleEquiv hk).symm x).val 0 : ℝ) / (D : ℝ)
  nonneg x := by positivity
  sum_one := by
    have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    rw [← sum_div, Equiv.sum_comp (tupleEquiv hk).symm (fun j => (l.getD j.val 0 : ℝ)), ← Nat.cast_sum]
    obtain ⟨hlen, hsum⟩ := (mem_grid_iff _ _ _).mp hl
    have hsum' : ∑ j : Fin (k ^ m), l.getD j.val 0 = l.sum := by
      have h1 : l = List.ofFn (fun j : Fin (k ^ m) => l.getD j.val 0) := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp [List.getD, List.getElem?_eq_getElem hi1]
      conv_rhs => rw [h1, List.sum_ofFn]
    rw [hsum', hsum, div_self hD'.ne']

lemma entNum_approx {m k D q : ℕ} (hk : 0 < k) (hD : 0 < D) (hq : 0 < q)
    (S : Finset (Fin m)) (l : List ℕ) (hl : l ∈ grid (k ^ m) D) :
    |(entNum m k D q (CertGadget.bits S) l : ℝ) / ((D * q : ℕ) : ℝ) -
      jointEntVec (listDist hk hD l hl) S| ≤ 1 / (q : ℝ) := by
  let N := k ^ m
  let f : Fin N → ℕ := fun j => projMask m k (CertGadget.bits S) j.val
  let g : Fin N → (S → Fin k) := fun j i => tupleEquiv hk j i.1
  let P0 : ProbDist (Fin N) := {
    pmf := fun j => (l.getD j.val 0 : ℝ) / (D : ℝ)
    nonneg := fun _ => by positivity
    sum_one := by
      have h := (listDist hk hD l hl).sum_one
      exact (Equiv.sum_comp (tupleEquiv hk).symm (fun j => (l.getD j.val 0 : ℝ) / (D : ℝ))).symm.trans h
  }
  -- First show jointEntVec (listDist ...) S = shannonEntropy (P0.map g)
  have hmap_eq : (listDist hk hD l hl).map (fun x (i : S) => x i.1) = P0.map g := by
    have hpmf : ((listDist hk hD l hl).map (fun x (i : S) => x i.1)).pmf = (P0.map g).pmf := by
      funext y
      simp only [ProbDist.map, listDist, P0]
      rw [← Equiv.sum_comp (tupleEquiv hk)]
      apply Finset.sum_congr rfl
      intro j _
      simp [g]
    cases h1 : (listDist hk hD l hl).map (fun x (i : S) => x i.1)
    cases h2 : P0.map g
    rw [h1, h2] at hpmf
    simp only at hpmf
    subst hpmf
    rfl
  -- Now compare shannonEntropy (P0.map g) with the sum over ys = (List.range N).map f |>.dedup
  let ys := ((List.range N).map (projMask m k (CertGadget.bits S))).dedup
  have hys_nodup : ys.Nodup := List.nodup_dedup _
  have hys_fin : ys.toFinset = univ.image f := by
    ext y
    simp only [ys, List.mem_toFinset, List.mem_dedup, List.mem_map, List.mem_range, mem_image,
      mem_univ, true_and, f]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨j.val, j.isLt, rfl⟩
  -- For each y ∈ ys.toFinset, fiberCount equals ∑ j with f j = y, l.getD j 0
  have hfc (y : ℕ) : fiberCount m k (CertGadget.bits S) N l y =
      ∑ j ∈ univ.filter (fun j : Fin N => f j = y), l.getD j.val 0 := by
    unfold fiberCount
    let fl := (List.range N).filter (fun j => decide (projMask m k (CertGadget.bits S) j = y))
    have hfl_nodup : fl.Nodup := List.nodup_range.filter _
    rw [← List.sum_toFinset _ hfl_nodup]
    refine Finset.sum_bij (fun j hj => ⟨j, (List.mem_range.mp (List.mem_filter.mp
        (List.mem_toFinset.mp hj)).1)⟩) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [fl, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hj
      simp [f, hj.2]
    · intro j1 _ j2 _ h; exact congrArg Fin.val h
    · intro j hj
      simp only [mem_filter, mem_univ, true_and, f] at hj
      refine ⟨j.val, ?_, rfl⟩
      simp [fl, j.isLt, hj]
    · intro j _; rfl
  -- Express jointEntVec as sum over y ∈ ys.toFinset
  have hent_eq : jointEntVec (listDist hk hD l hl) S =
      ∑ y ∈ ys.toFinset, negPLogP ((fiberCount m k (CertGadget.bits S) N l y : ℝ) / (D : ℝ)) := by
    unfold jointEntVec
    rw [hmap_eq]
    -- shannonEntropy (P0.map g) = sum over z ∈ univ.image g of negPLogP ((P0.map g).pmf z)
    have hsupp : shannonEntropy (P0.map g) = ∑ z ∈ univ.image g, negPLogP ((P0.map g).pmf z) := by
      unfold shannonEntropy
      symm
      apply Finset.sum_subset (subset_univ _)
      intro z _ hz
      have h0 : (P0.map g).pmf z = 0 := by
        simp only [ProbDist.map]
        apply Finset.sum_eq_zero
        intro j _
        rw [if_neg]
        intro h; exact hz (mem_image.mpr ⟨j, mem_univ j, h⟩)
      rw [h0]; simp [negPLogP]
    rw [hsupp, hys_fin]
    -- Bijection between univ.image g and univ.image f induced by projMask_eq_iff
    refine Finset.sum_nbij'
      (fun z => if h : ∃ j : Fin N, g j = z then f h.choose else 0)
      (fun y => if h : ∃ j : Fin N, f j = y then g h.choose else fun _ => ⟨0, hk⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      have hex : ∃ j' : Fin N, g j' = g j := ⟨j, rfl⟩
      rw [dif_pos hex]
      exact mem_image_of_mem f (mem_univ _)
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have hex : ∃ j' : Fin N, f j' = f j := ⟨j, rfl⟩
      rw [dif_pos hex]
      exact mem_image_of_mem g (mem_univ _)
    · intro z hz
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      have hex1 : ∃ j' : Fin N, g j' = g j := ⟨j, rfl⟩
      rw [dif_pos hex1]
      have hex2 : ∃ j' : Fin N, f j' = f hex1.choose := ⟨hex1.choose, rfl⟩
      rw [dif_pos hex2]
      have heq := (projMask_eq_iff hk S hex2.choose hex1.choose).mp hex2.choose_spec
      exact heq.trans hex1.choose_spec
    · intro y hy
      obtain ⟨j, _, rfl⟩ := mem_image.mp hy
      have hex1 : ∃ j' : Fin N, f j' = f j := ⟨j, rfl⟩
      rw [dif_pos hex1]
      have hex2 : ∃ j' : Fin N, g j' = g hex1.choose := ⟨hex1.choose, rfl⟩
      rw [dif_pos hex2]
      have heq := (projMask_eq_iff hk S hex2.choose hex1.choose).mpr hex2.choose_spec
      exact heq.trans hex1.choose_spec
    · intro z hz
      obtain ⟨j, _, rfl⟩ := mem_image.mp hz
      have hex : ∃ j' : Fin N, g j' = g j := ⟨j, rfl⟩
      rw [dif_pos hex, hfc]
      congr 1
      simp only [ProbDist.map, P0]
      rw [Finset.sum_filter, Nat.cast_sum, sum_div]
      apply Finset.sum_congr rfl
      intro j' _
      by_cases h1 : g j' = g j <;> by_cases h2 : f j' = f hex.choose
      · simp [h1, h2]
      · exact absurd ((projMask_eq_iff hk S j' hex.choose).mpr (h1.trans hex.choose_spec.symm)) h2
      · exact absurd (((projMask_eq_iff hk S j' hex.choose).mp h2).trans hex.choose_spec) h1
      · simp [h1, h2]
  -- Now compare term by term over ys.toFinset!
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hnum_eq : (entNum m k D q (CertGadget.bits S) l : ℝ) / ((D * q : ℕ) : ℝ) =
      ∑ y ∈ ys.toFinset,
        let c := fiberCount m k (CertGadget.bits S) N l y
        if c = 0 then (0 : ℝ) else ((c : ℝ) / D) * ((approxLog2 D c q : ℝ) / q) := by
    unfold entNum
    rw [← List.sum_toFinset _ hys_nodup, Nat.cast_sum, sum_div]
    apply Finset.sum_congr rfl
    intro y _
    dsimp only
    split_ifs
    · simp
    · change ((fiberCount m k (CertGadget.bits S) N l y *
          approxLog2 D (fiberCount m k (CertGadget.bits S) N l y) q : ℕ) : ℝ) / ((D * q : ℕ) : ℝ) = _
      push_cast; field_simp
  rw [hnum_eq, hent_eq, ← sum_sub_distrib]
  have hsum_fc : ∑ y ∈ ys.toFinset, fiberCount m k (CertGadget.bits S) N l y = D := by
    simp_rw [hfc]
    rw [hys_fin, sum_fiberwise_of_maps_to (g := f) (t := univ.image f) (fun j _ => mem_image_of_mem f (mem_univ j))]
    obtain ⟨hlen, hsum⟩ := (mem_grid_iff _ _ _).mp hl
    have h1 : l = List.ofFn (fun j : Fin N => l.getD j.val 0) := by
      apply List.ext_getElem (by simp [hlen, N])
      intro i hi1 hi2
      simp [List.getD, List.getElem?_eq_getElem hi1]
    conv_rhs => rw [← hsum, h1, List.sum_ofFn]
  have hle_D : ∀ y ∈ ys.toFinset, fiberCount m k (CertGadget.bits S) N l y ≤ D := fun y hy => by
    rw [← hsum_fc]; exact single_le_sum (fun _ _ => Nat.zero_le _) hy
  calc |∑ y ∈ ys.toFinset, ((if fiberCount m k (CertGadget.bits S) N l y = 0 then (0 : ℝ)
          else (fiberCount m k (CertGadget.bits S) N l y : ℝ) / D *
            ((approxLog2 D (fiberCount m k (CertGadget.bits S) N l y) q : ℝ) / q)) -
          negPLogP ((fiberCount m k (CertGadget.bits S) N l y : ℝ) / D))|
      ≤ ∑ y ∈ ys.toFinset, |(if fiberCount m k (CertGadget.bits S) N l y = 0 then (0 : ℝ)
          else (fiberCount m k (CertGadget.bits S) N l y : ℝ) / D *
            ((approxLog2 D (fiberCount m k (CertGadget.bits S) N l y) q : ℝ) / q)) -
          negPLogP ((fiberCount m k (CertGadget.bits S) N l y : ℝ) / D)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ ys.toFinset, ((fiberCount m k (CertGadget.bits S) N l y : ℝ) / D) * (1 / q) := by
        apply sum_le_sum
        intro y hy
        set c := fiberCount m k (CertGadget.bits S) N l y
        rcases Nat.eq_zero_or_pos c with hc | hc
        · simp [hc, negPLogP]
        · rw [if_neg hc.ne']
          have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr hc
          have hnp : negPLogP ((c : ℝ) / D) = ((c : ℝ) / D) * log2 ((D : ℝ) / c) := by
            unfold negPLogP log2
            rw [if_neg (not_le.mpr (div_pos hc' hD')), Real.log_div hc'.ne' hD'.ne',
              Real.log_div hD'.ne' hc'.ne']
            ring
          rw [hnp, ← mul_sub, abs_mul, abs_of_pos (div_pos hc' hD')]
          exact mul_le_mul_of_nonneg_left (approxLog2_err hc (hle_D y hy) hq) (div_nonneg hc'.le hD'.le)
    _ = ((∑ y ∈ ys.toFinset, (fiberCount m k (CertGadget.bits S) N l y : ℝ)) / D) * (1 / q) := by
        rw [← sum_mul, ← sum_div]
    _ = 1 / q := by
        rw [← Nat.cast_sum, hsum_fc, div_self hD'.ne', one_mul]

/-! ### Primrec for `entNum` -/

lemma prim_projMask : Primrec (fun z : ((ℕ × ℕ) × ℕ) × ℕ => projMask z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  unfold projMask digitAt
  let Z := ((ℕ × ℕ) × ℕ) × ℕ
  have hm : Primrec (fun z : Z => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec (fun z : Z => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmask : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun z : Z => z.2) := Primrec.snd
  have hfilt : Primrec (fun z : Z => (List.range z.1.1.1).filter (fun i => z.1.2.testBit i)) :=
    (CertGadget.prim_filter (p := fun (z : Z) i => z.1.2.testBit i = true)
      (Primrec.list_range.comp hm)
      (Primrec.eq.comp (CertGadget.bit.comp (hmask.comp Primrec.fst) Primrec.snd) (Primrec.const true))).of_eq
      fun z => by simp [List.filter_congr]
  have hstep : Primrec₂ (fun (z : Z) (p : ℕ × ℕ) =>
      p.2 + ((z.2 / z.1.1.2 ^ p.1) % z.1.1.2) * z.1.1.2 ^ p.1) := by
    have hp1 : Primrec (fun x : Z × (ℕ × ℕ) => x.2.1) := Primrec.fst.comp Primrec.snd
    have hp2 : Primrec (fun x : Z × (ℕ × ℕ) => x.2.2) := Primrec.snd.comp Primrec.snd
    have hpow := CertRec.power.comp (hk.comp Primrec.fst) hp1
    exact (Primrec.nat_add.comp hp2 (Primrec.nat_mul.comp
      (Primrec.nat_mod.comp (Primrec.nat_div.comp (hj.comp Primrec.fst) hpow) (hk.comp Primrec.fst))
      hpow)).to₂
  have hfold := Primrec.list_foldr (Primrec.list_reverse.comp hfilt) (Primrec.const 0) hstep
  exact hfold.of_eq fun z => by
    have : ∀ (xs : List ℕ) (a : ℕ),
        xs.foldr (fun i acc => acc + ((z.2 / z.1.1.2 ^ i) % z.1.1.2) * z.1.1.2 ^ i) a =
        xs.reverse.foldl (fun acc i => acc + ((z.2 / z.1.1.2 ^ i) % z.1.1.2) * z.1.1.2 ^ i) a := by
      intro xs
      induction xs with
      | nil => intro a; rfl
      | cons x xs ih =>
        intro a
        simp only [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih]
    simpa using (this ((List.range z.1.1.1).filter (fun i => z.1.2.testBit i)).reverse 0).symm

lemma prim_fiberList : Primrec (fun z : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
    (List.range z.1.2.2).filter (fun j => decide (projMask z.1.1.1 z.1.1.2 z.1.2.1 j = z.2))) := by
  let A := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ
  have hm : Primrec (fun z : A => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hk : Primrec (fun z : A => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmask : Primrec (fun z : A => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hN : Primrec (fun z : A => z.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hy : Primrec (fun z : A => z.2) := Primrec.snd
  exact (CertGadget.prim_filter
    (p := fun (z : A) j => projMask z.1.1.1 z.1.1.2 z.1.2.1 j = z.2)
    (Primrec.list_range.comp hN)
    (Primrec.eq.comp (prim_projMask.comp
      ((((hm.comp Primrec.fst).pair (hk.comp Primrec.fst)).pair (hmask.comp Primrec.fst)).pair Primrec.snd))
      (hy.comp Primrec.fst))).of_eq fun z => by
    congr 1

lemma prim_sumAt : Primrec₂ (fun (l : List ℕ) (js : List ℕ) => (js.map (fun j => l.getD j 0)).sum) := by
  have hget : Primrec₂ (fun (p : List ℕ × List ℕ) (j : ℕ) => p.1.getD j 0) :=
    (Embed.prim_listGetD (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.const 0)).to₂
  exact (prim_listSum.comp (Primrec.list_map Primrec.snd hget)).to₂

lemma prim_fiberCount : Primrec (fun z : (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ =>
    fiberCount z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) := by
  let Z := (((ℕ × ℕ) × (ℕ × ℕ)) × List ℕ) × ℕ
  have hf1 : Primrec (fun z : Z => z.1.1) := Primrec.fst.comp Primrec.fst
  have hl : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
  have hfl := prim_fiberList.comp (hf1.pair (Primrec.snd : Primrec (fun z : Z => z.2)))
  exact (prim_sumAt.comp hl hfl).of_eq fun z => by
    simp only [fiberCount]

lemma prim_ys : Primrec (fun z : (ℕ × ℕ) × ℕ =>
    ((List.range (z.1.2 ^ z.1.1)).map (projMask z.1.1 z.1.2 z.2)).dedup) := by
  let A := (ℕ × ℕ) × ℕ
  have hm : Primrec (fun z : A => z.1.1) := Primrec.fst.comp Primrec.fst
  have hk : Primrec (fun z : A => z.1.2) := Primrec.snd.comp Primrec.fst
  have hmask : Primrec (fun z : A => z.2) := Primrec.snd
  have hN : Primrec (fun z : A => z.1.2 ^ z.1.1) := CertRec.power.comp hk hm
  exact CertGadget.prim_dedup.comp (Primrec.list_map (Primrec.list_range.comp hN)
    (prim_projMask.comp
      ((((hm.comp Primrec.fst).pair (hk.comp Primrec.fst)).pair (hmask.comp Primrec.fst)).pair Primrec.snd)).to₂)

lemma prim_entTerm : Primrec (fun z : (ℕ × ℕ) × ℕ =>
    if z.2 = 0 then 0 else z.2 * approxLog2 z.1.1 z.2 z.1.2) := by
  have hD : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.1) := Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun z : (ℕ × ℕ) × ℕ => z.1.2) := Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun z : (ℕ × ℕ) × ℕ => z.2) := Primrec.snd
  exact (Primrec.ite (Primrec.eq.comp hc (Primrec.const 0)) (Primrec.const 0)
    (Primrec.nat_mul.comp hc (prim_approxLog2.comp ((hD.pair hc).pair hq)))).of_eq fun z => by
    split_ifs <;> rfl

set_option maxHeartbeats 400000 in
lemma prim_entNum : Primrec (fun z : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × List ℕ =>
    entNum z.1.1.1.1 z.1.1.1.2 z.1.1.2.1 z.1.1.2.2 z.1.2 z.2) := by
  let Z := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × List ℕ
  have hmk : Primrec (fun z : Z => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hDq : Primrec (fun z : Z => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmask : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
  have hl : Primrec (fun z : Z => z.2) := Primrec.snd
  have hN : Primrec (fun z : Z => z.1.1.1.2 ^ z.1.1.1.1) :=
    CertRec.power.comp (Primrec.snd.comp hmk) (Primrec.fst.comp hmk)
  have hys := prim_ys.comp (hmk.pair hmask)
  have hc : Primrec (fun x : Z × ℕ =>
      fiberCount x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.2 (x.1.1.1.1.2 ^ x.1.1.1.1.1) x.1.2 x.2) :=
    prim_fiberCount.comp
      ((((hmk.comp Primrec.fst).pair ((hmask.comp Primrec.fst).pair (hN.comp Primrec.fst))).pair
        (hl.comp Primrec.fst)).pair Primrec.snd)
  have hterm : Primrec₂ (fun (z : Z) (y : ℕ) =>
      let c := fiberCount z.1.1.1.1 z.1.1.1.2 z.1.2 (z.1.1.1.2 ^ z.1.1.1.1) z.2 y
      if c = 0 then 0 else c * approxLog2 z.1.1.2.1 c z.1.1.2.2) :=
    (prim_entTerm.comp ((hDq.comp Primrec.fst).pair hc)).to₂
  exact prim_listSum.comp (Primrec.list_map hys hterm)

/-! ### Grid feasibility test and Proposition 2 -/

def gridDenom (n k m : ℕ) : ℕ := 32 * ((k + 1) ^ (n + 1)) ^ 3 * (m + 1) ^ 2

lemma gridDenom_pos (n k m : ℕ) : 0 < gridDenom n k m := by
  unfold gridDenom; positivity

def gridFeasible (g : Digraph) (k p q m : ℕ) (l : List ℕ) : Prop :=
  let n := count g
  let D := gridDenom n k m
  let prec := 2 * (m + 1)
  let h : ℕ → ℝ := fun mask => (entNum (n + 1) (k + 1) D prec mask l : ℝ) / ((D * prec : ℕ) : ℝ)
  let tol : ℝ := 3 / (2 * ((m + 1 : ℕ) : ℝ))
  (∀ i < n, |h (2 ^ i) - 1| ≤ tol) ∧
  |h (2 ^ n - 1) - n| ≤ tol ∧
  |h (2 ^ (n + 1) - 1) - n| ≤ tol ∧
  (∀ i < n, |h (CertGadget.join (n + 1) (2 ^ n) (CertGadget.join n (2 ^ i) (BetaFromHCG.sideMask g i))) -
      h (CertGadget.join (n + 1) (2 ^ n) (BetaFromHCG.sideMask g i))| ≤ 2 * tol) ∧
  h (2 ^ n) ≤ (p : ℝ) / ((q + 1 : ℕ) : ℝ) + tol

lemma prim_gridFeasible : PrimrecPred (fun z : ((UpperCut.Query × ℕ) × ℕ) × List ℕ =>
    gridFeasible z.1.1.1.1 z.1.1.2 z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 z.2) := by
  let Z := ((UpperCut.Query × ℕ) × ℕ) × List ℕ
  have hg : Primrec (fun z : Z => z.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hp : Primrec (fun z : Z => z.1.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hq : Primrec (fun z : Z => z.1.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  have hk : Primrec (fun z : Z => z.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec (fun z : Z => z.1.2) := Primrec.snd.comp Primrec.fst
  have hl : Primrec (fun z : Z => z.2) := Primrec.snd
  have hn : Primrec (fun z : Z => count z.1.1.1.1) := Primrec.succ.comp (Primrec.fst.comp hg)
  have hD : Primrec (fun z : Z => gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2) := by
    unfold gridDenom
    exact Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 32)
        (CertRec.power.comp (CertRec.power.comp (Primrec.succ.comp hk) (Primrec.succ.comp hn)) (Primrec.const 3)))
      (CertRec.power.comp (Primrec.succ.comp hm) (Primrec.const 2))
  have hprec : Primrec (fun z : Z => 2 * (z.1.2 + 1)) :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ.comp hm)
  have hDq : Primrec (fun z : Z => gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2 * (2 * (z.1.2 + 1))) :=
    Primrec.nat_mul.comp hD hprec
  have hDq_pos : ∀ z : Z, 0 < gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2 * (2 * (z.1.2 + 1)) :=
    fun z => Nat.mul_pos (gridDenom_pos _ _ _) (by omega)
  have at_ent {α : Type} [Primcodable α] {z : α → Z} {mask : α → ℕ}
      (hz : Primrec z) (hmask : Primrec mask) :
      Screening.At (fun a => gridDenom (count (z a).1.1.1.1) (z a).1.1.2 (z a).1.2 * (2 * ((z a).1.2 + 1)))
        (fun a => (entNum (count (z a).1.1.1.1 + 1) ((z a).1.1.2 + 1)
          (gridDenom (count (z a).1.1.1.1) (z a).1.1.2 (z a).1.2) (2 * ((z a).1.2 + 1))
          (mask a) (z a).2 : ℝ) /
          ((gridDenom (count (z a).1.1.1.1) (z a).1.1.2 (z a).1.2 * (2 * ((z a).1.2 + 1)) : ℕ) : ℝ)) := by
    refine ⟨hDq.comp hz, fun a => hDq_pos (z a),
      fun a => entNum (count (z a).1.1.1.1 + 1) ((z a).1.1.2 + 1)
        (gridDenom (count (z a).1.1.1.1) (z a).1.1.2 (z a).1.2) (2 * ((z a).1.2 + 1)) (mask a) (z a).2,
      fun _ => 0, ?_, Primrec.const 0, fun a => by simp⟩
    exact prim_entNum.comp
      (((((Primrec.succ.comp (hn.comp hz)).pair (Primrec.succ.comp (hk.comp hz))).pair
        ((hD.comp hz).pair (hprec.comp hz))).pair hmask).pair (hl.comp hz))
  have habs {α : Type} [Primcodable α] {d1 d2 d3 : α → ℕ} {f1 f2 f3 : α → ℝ}
      (a1 : Screening.At d1 f1) (a2 : Screening.At d2 f2) (a3 : Screening.At d3 f3) :
      PrimrecPred (fun x => |f1 x - f2 x| ≤ f3 x) := by
    refine ((a1.le (a2.add a3)).and (a2.le (a1.add a3))).of_eq fun x => ?_
    rw [abs_le]; constructor <;> intro h <;> constructor <;> linarith
  have htol : Screening.At (fun z : Z => 2 * (z.1.2 + 1))
      (fun z : Z => (3 : ℝ) / (2 * ((z.1.2 + 1 : ℕ) : ℝ))) :=
    ⟨hprec, fun _ => Nat.mul_pos (by decide) (Nat.succ_pos _), _, _, Primrec.const 3, Primrec.const 0, fun z => by
      simp [Nat.cast_mul]⟩
  have hN : Screening.At (fun _ : Z => 1) (fun z : Z => (count z.1.1.1.1 : ℝ)) :=
    ⟨Primrec.const 1, fun _ => Nat.one_pos, _, _, hn, Primrec.const 0, fun _ => by simp⟩
  have hpq : Screening.At (fun z : Z => z.1.1.1.2.2 + 1)
      (fun z : Z => (z.1.1.1.2.1 : ℝ) / ((z.1.1.1.2.2 + 1 : ℕ) : ℝ)) :=
    ⟨Primrec.succ.comp hq, fun _ => Nat.succ_pos _, _, _, hp, Primrec.const 0, fun _ => by simp⟩
  -- Condition 1
  have hc1 : PrimrecPred (fun z : Z => ∀ i < count z.1.1.1.1,
      |(entNum (count z.1.1.1.1 + 1) (z.1.1.2 + 1) (gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2)
          (2 * (z.1.2 + 1)) (2 ^ i) z.2 : ℝ) /
        ((gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2 * (2 * (z.1.2 + 1)) : ℕ) : ℝ) - 1| ≤
        3 / (2 * ((z.1.2 + 1 : ℕ) : ℝ))) := by
    apply CertRec.allLt hn
    exact habs (at_ent Primrec.fst (CertGadget.p2.comp Primrec.snd))
      ⟨Primrec.const 1, fun _ => Nat.one_pos, _, _, Primrec.const 1, Primrec.const 0, fun _ => by simp⟩
      ⟨hprec.comp Primrec.fst, fun _ => by omega, _, _, Primrec.const 3, Primrec.const 0,
        fun _ => by simp [Nat.cast_mul]⟩
  -- Condition 2
  have hc2 := habs (at_ent Primrec.id (CertGadget.prim_top.comp hn)) hN htol
  -- Condition 3
  have hc3 := habs (at_ent Primrec.id (CertGadget.prim_top.comp (Primrec.succ.comp hn))) hN htol
  -- Condition 4
  have hc4 : PrimrecPred (fun z : Z => ∀ i < count z.1.1.1.1,
      |(entNum (count z.1.1.1.1 + 1) (z.1.1.2 + 1) (gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2)
          (2 * (z.1.2 + 1)) (CertGadget.join (count z.1.1.1.1 + 1) (2 ^ count z.1.1.1.1)
            (CertGadget.join (count z.1.1.1.1) (2 ^ i) (BetaFromHCG.sideMask z.1.1.1.1 i))) z.2 : ℝ) /
        ((gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2 * (2 * (z.1.2 + 1)) : ℕ) : ℝ) -
       (entNum (count z.1.1.1.1 + 1) (z.1.1.2 + 1) (gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2)
          (2 * (z.1.2 + 1)) (CertGadget.join (count z.1.1.1.1 + 1) (2 ^ count z.1.1.1.1)
            (BetaFromHCG.sideMask z.1.1.1.1 i)) z.2 : ℝ) /
        ((gridDenom (count z.1.1.1.1) z.1.1.2 z.1.2 * (2 * (z.1.2 + 1)) : ℕ) : ℝ)| ≤
        2 * (3 / (2 * ((z.1.2 + 1 : ℕ) : ℝ)))) := by
    apply CertRec.allLt hn
    have hsm : Primrec (fun x : Z × ℕ => BetaFromHCG.sideMask x.1.1.1.1.1 x.2) :=
      BetaFromHCG.prim_sideMask.comp (hg.comp Primrec.fst) Primrec.snd
    have hn' : Primrec (fun x : Z × ℕ => count x.1.1.1.1.1) := hn.comp Primrec.fst
    have hpowN : Primrec (fun x : Z × ℕ => 2 ^ count x.1.1.1.1.1) :=
      CertGadget.p2.comp hn'
    have hm1 : Primrec (fun x : Z × ℕ =>
        CertGadget.join (count x.1.1.1.1.1 + 1) (2 ^ count x.1.1.1.1.1)
          (BetaFromHCG.sideMask x.1.1.1.1.1 x.2)) :=
      CertGadget.prim_join (Primrec.succ.comp hn') hpowN hsm
    have hm2 : Primrec (fun x : Z × ℕ =>
        CertGadget.join (count x.1.1.1.1.1 + 1) (2 ^ count x.1.1.1.1.1)
          (CertGadget.join (count x.1.1.1.1.1) (2 ^ x.2) (BetaFromHCG.sideMask x.1.1.1.1.1 x.2))) :=
      CertGadget.prim_join (Primrec.succ.comp hn') hpowN
        (CertGadget.prim_join hn' (CertGadget.p2.comp Primrec.snd) hsm)
    have h2tol : Screening.At (fun x : Z × ℕ => x.1.1.2 + 1)
        (fun x : Z × ℕ => 2 * ((3 : ℝ) / (2 * ((x.1.1.2 + 1 : ℕ) : ℝ)))) :=
      ⟨Primrec.succ.comp (hm.comp Primrec.fst), fun _ => Nat.succ_pos _, _, _,
        Primrec.const 3, Primrec.const 0, fun x => by
          simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat]
          have hpos : ((x.1.1.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp⟩
    exact habs (at_ent Primrec.fst hm2) (at_ent Primrec.fst hm1) h2tol
  -- Condition 5
  have hc5 := (at_ent Primrec.id (CertGadget.p2.comp hn)).le (hpq.add htol)
  exact hc1.and (hc2.and (hc3.and (hc4.and hc5)))

lemma jointEntVec_approx {n k m : ℕ} (P : ProbDist (Fin (n + 1) → Fin (k + 1))) :
    let D := gridDenom n k m
    ∃ l ∈ grid ((k + 1) ^ (n + 1)) D, ∀ S : Finset (Fin (n + 1)),
      |(entNum (n + 1) (k + 1) D (2 * (m + 1)) (CertGadget.bits S) l : ℝ) /
        ((D * (2 * (m + 1)) : ℕ) : ℝ) - jointEntVec P S| ≤ 3 / (2 * ((m + 1 : ℕ) : ℝ)) := by
  let N := (k + 1) ^ (n + 1)
  let D := gridDenom n k m
  have hk : 0 < k + 1 := Nat.succ_pos k
  have hN : 0 < N := pow_pos hk _
  have hD : 0 < D := gridDenom_pos n k m
  have hq : 0 < 2 * (m + 1) := by omega
  let P0 : ProbDist (Fin N) := {
    pmf := fun j => P.pmf (tupleEquiv hk j)
    nonneg := fun j => P.nonneg _
    sum_one := by rw [Equiv.sum_comp (tupleEquiv hk)]; exact P.sum_one
  }
  obtain ⟨l, hl, hl1⟩ := grid_exists hN hD P0
  refine ⟨l, hl, fun S => ?_⟩
  let Q := listDist hk hD l hl
  have h1 := entNum_approx hk hD hq S l hl
  have hL1 : ∑ x : Fin (n + 1) → Fin (k + 1), |P.pmf x - Q.pmf x| ≤ 2 * (N : ℝ) / (D : ℝ) := by
    rw [← Equiv.sum_comp (tupleEquiv hk)]
    simpa [P0, Q, listDist] using hl1
  have hcard : (Fintype.card (S → Fin (k + 1)) : ℝ) ≤ (N : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast Nat.pow_le_pow_right hk (card_le_univ S |>.trans (by simp))
  have h2 : |jointEntVec Q S - jointEntVec P S| ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [abs_sub_comm]
    unfold jointEntVec
    have hs := shannonEntropy_dist_le (P.map (fun x (i : S) => x i.1))
      (Q.map (fun x (i : S) => x i.1))
    have hm1 := l1_map_le (fun x (i : S) => x i.1) P Q
    have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
    have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hm' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hsqrt : Real.sqrt (2 * (N : ℝ) / (D : ℝ)) = 1 / (4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      have hD_eq : (D : ℝ) = 32 * (N : ℝ) ^ 3 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
        simp [D, gridDenom, N]
      rw [hD_eq]
      field_simp
      ring
    calc |shannonEntropy (P.map fun x (i : S) => x i.1) -
            shannonEntropy (Q.map fun x (i : S) => x i.1)|
        ≤ 4 * (Fintype.card (S → Fin (k + 1)) : ℝ) *
            Real.sqrt (∑ a, |(P.map fun x (i : S) => x i.1).pmf a -
              (Q.map fun x (i : S) => x i.1).pmf a|) := hs
      _ ≤ 4 * (N : ℝ) * Real.sqrt (2 * (N : ℝ) / (D : ℝ)) := by
          gcongr
          exact hm1.trans hL1
      _ = 4 * (N : ℝ) * (1 / (4 * (N : ℝ) * ((m + 1 : ℕ) : ℝ))) := by rw [hsqrt]
      _ = 1 / ((m + 1 : ℕ) : ℝ) := by field_simp
  have htri := abs_sub_le
    ((entNum (n + 1) (k + 1) D (2 * (m + 1)) (CertGadget.bits S) l : ℝ) /
      ((D * (2 * (m + 1)) : ℕ) : ℝ))
    (jointEntVec Q S) (jointEntVec P S)
  have hq_eq : (1 : ℝ) / ((2 * (m + 1) : ℕ) : ℝ) + 1 / ((m + 1 : ℕ) : ℝ) =
      3 / (2 * ((m + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp; ring
  linarith

lemma bits_insert {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    CertGadget.bits (insert i S) = CertGadget.join n (2 ^ i.val) (CertGadget.bits S) := by
  rw [← singleton_union, CertGadget.bits_union, CertGadget.bits_one]

/-- Proposition 2 (Entropic cardinality bounds imply computability):
if there is a computable alphabet-size bound $f(G)$ such that $\beta(G)$ is attained
over $\Gamma^*_{n+1}[f(G)] \cap \mathcal{L}_G$, then $\beta(G)$ is uniformly computable. -/
theorem entropic_converse
    (hf : ∃ f : Digraph → ℕ, Computable f ∧ ∀ g,
      IsLeast (Region.costY '' (BoundedEntropic (count g + 1) (f g) ∩ AffineSet (inst g)))
        (rate g)) :
    Render.uniform := by
  obtain ⟨f, hf_comp, hf_least⟩ := hf
  -- First note f g ≥ 1 for every g (since the feasible set is nonempty and Fin 0 is empty)
  have hf_pos : ∀ g, 0 < f g := by
    intro g
    obtain ⟨_, ⟨⟨P, rfl⟩, _⟩, _⟩ := (hf_least g).1
    by_contra! h0
    have hz : f g = 0 := Nat.le_zero.mp h0
    have hemp : IsEmpty (Fin (count g + 1) → Fin (f g)) :=
      ⟨fun x => Fin.elim0 (hz ▸ x 0)⟩
    have hsum : (∑ x : Fin (count g + 1) → Fin (f g), P.pmf x) = 0 := by simp
    linarith [P.sum_one]
  let kPred : Digraph → ℕ := fun g => f g - 1
  have hkPred_comp : Computable kPred :=
    Primrec.nat_sub.to_comp.comp hf_comp (Computable.const 1)
  have hkPred_eq (g : Digraph) : kPred g + 1 = f g := Nat.sub_add_cancel (hf_pos g)
  -- Build REPred lower cut: (p : ℝ) / (q + 1) < rate g
  have hlower : REPred (fun x : UpperCut.Query => (x.2.1 : ℝ) / ((x.2.2 + 1 : ℕ) : ℝ) < rate x.1) := by
    let test : UpperCut.Query × ℕ → Prop := fun z =>
      ∀ l ∈ grid ((kPred z.1.1 + 1) ^ (count z.1.1 + 1)) (gridDenom (count z.1.1) (kPred z.1.1) z.2),
        ¬ gridFeasible z.1.1 (kPred z.1.1) z.1.2.1 z.1.2.2 z.2 l
    have htest_comp : ComputablePred test := by
      have hP : PrimrecPred (fun z : ((UpperCut.Query × ℕ) × ℕ) × List (List ℕ) =>
          ∀ l ∈ z.2, ¬ gridFeasible z.1.1.1.1 z.1.1.2 z.1.1.1.2.1 z.1.1.1.2.2 z.1.2 l) :=
        CertGadget.allList Primrec.snd (prim_gridFeasible.not.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
      have hn : Computable (fun z : UpperCut.Query × ℕ => count z.1.1) :=
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
      have hk : Computable (fun z : UpperCut.Query × ℕ => kPred z.1.1) :=
        hkPred_comp.comp (Computable.fst.comp Computable.fst)
      have hN : Computable (fun z : UpperCut.Query × ℕ => (kPred z.1.1 + 1) ^ (count z.1.1 + 1)) :=
        CertRec.power.to_comp.comp (Computable.succ.comp hk) (Computable.succ.comp hn)
      have hD : Computable (fun z : UpperCut.Query × ℕ => gridDenom (count z.1.1) (kPred z.1.1) z.2) := by
        unfold gridDenom
        exact Primrec.nat_mul.to_comp.comp
          (Primrec.nat_mul.to_comp.comp (Computable.const 32)
            (CertRec.power.to_comp.comp hN (Computable.const 3)))
          (CertRec.power.to_comp.comp (Computable.succ.comp Computable.snd) (Computable.const 2))
      have harg : Computable (fun z : UpperCut.Query × ℕ =>
          (((z.1, kPred z.1.1), z.2), grid ((kPred z.1.1 + 1) ^ (count z.1.1 + 1))
            (gridDenom (count z.1.1) (kPred z.1.1) z.2))) :=
        ((Computable.fst.pair hk).pair Computable.snd).pair (prim_grid.to_comp.comp hN hD)
      exact ⟨inferInstance, (hP.decide.to_comp.comp harg).of_eq fun z => by simp [test]⟩
    apply (re_exists_nat htest_comp.to_re).of_eq
    rintro ⟨g, p, q⟩
    let n := count g
    let k := kPred g
    have hk_eq : k + 1 = f g := hkPred_eq g
    have hk_pos : 0 < k + 1 := Nat.succ_pos k
    have hleast := hf_least g
    rw [← hk_eq] at hleast
    constructor
    · rintro ⟨m, hm⟩
      by_contra! hle
      obtain ⟨hmin, ⟨⟨P, rfl⟩, haff⟩, hcost⟩ := hleast.1
      obtain ⟨l, hl, happrox⟩ := jointEntVec_approx (m := m) P
      apply hm l hl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        let i' : Fin (count g) := ⟨i, hi⟩
        have hb : CertGadget.bits (IC.lift ({i'} : Finset (Fin (count g)))) = 2 ^ i := by
          rw [BetaFromHCG.bits_lift, CertGadget.bits_one]
        have ha := happrox (IC.lift {i'})
        have h1 : jointEntVec P (IC.lift {i'}) = 1 := haff.1 i'
        rw [hb, h1] at ha
        exact ha
      · have hb : CertGadget.bits (IC.lift (univ : Finset (Fin (count g)))) = 2 ^ count g - 1 := by
          rw [BetaFromHCG.bits_lift, CertGadget.bits_top]; rfl
        have ha := happrox (IC.lift univ)
        have h2 : jointEntVec P (IC.lift univ) = count g := haff.2.1
        rw [hb, h2] at ha
        exact ha
      · have hb : CertGadget.bits (univ : Finset (Fin (n + 1))) = 2 ^ (n + 1) - 1 := by
          rw [CertGadget.bits_top]; rfl
        have ha := happrox univ
        rw [hb, haff.2.2.2, haff.2.1] at ha
        exact ha
      · intro i hi
        let i' : Fin n := ⟨i, hi⟩
        let K := Region.known (inst g) i'
        have hnot : i' ∉ K := by simp [K, Region.known, (inst g).irrefl]
        have hb1 : CertGadget.bits (insert (Fin.last n) (IC.lift K)) =
            CertGadget.join (n + 1) (2 ^ n) (BetaFromHCG.sideMask g i) := by
          rw [BetaFromHCG.bits_insert_last, BetaFromHCG.sideMask_eq_bits g i']
        have hb2 : CertGadget.bits (insert (Fin.last n) (IC.lift (insert i' K))) =
            CertGadget.join (n + 1) (2 ^ n) (CertGadget.join n (2 ^ i) (BetaFromHCG.sideMask g i)) := by
          rw [BetaFromHCG.bits_insert_last, bits_insert, BetaFromHCG.sideMask_eq_bits g i']
        have ha1 := happrox (insert (Fin.last n) (IC.lift K))
        have ha2 := happrox (insert (Fin.last n) (IC.lift (insert i' K)))
        rw [hb1] at ha1; rw [hb2] at ha2
        have heq : jointEntVec P (insert (Fin.last n) (IC.lift (insert i' K))) =
            jointEntVec P (insert (Fin.last n) (IC.lift K)) := by
          have := haff.2.2.1 i'
          simp only [IC.after, contract_apply] at this
          linarith
        rw [abs_le] at ha1 ha2 ⊢
        constructor <;> linarith
      · have hb : CertGadget.bits ({Fin.last n} : Finset (Fin (n + 1))) = 2 ^ n := by
          rw [CertGadget.bits_one, Fin.val_last]
        have ha := happrox {Fin.last n}
        rw [hb] at ha
        rw [abs_le] at ha
        have hcost' : jointEntVec P {Fin.last n} = rate g := hcost
        linarith
    · intro hlt
      by_contra! hall
      have hex : ∀ m, ∃ l ∈ grid ((k + 1) ^ (n + 1)) (gridDenom n k m), gridFeasible g k p q m l := by
        intro m
        have := hall m
        dsimp only [test] at this
        push Not at this
        exact this
      choose l hl hfeas using hex
      -- Define simplex in ((Fin (n+1) → Fin (k+1)) → ℝ) and extract convergent subsequence
      let Simplex : Set ((Fin (n + 1) → Fin (k + 1)) → ℝ) :=
        {P | (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1}
      have hcomp : IsCompact Simplex := by
        have hsum_cont : Continuous (fun P : (Fin (n + 1) → Fin (k + 1)) → ℝ => ∑ x, P x) := by
          have hgen : ∀ s : Finset (Fin (n + 1) → Fin (k + 1)),
              Continuous (fun P : (Fin (n + 1) → Fin (k + 1)) → ℝ => ∑ x ∈ s, P x) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              exact (continuous_apply a).add ih
          exact hgen univ
        have hclosed : IsClosed Simplex := by
          have hS_eq : Simplex =
              (⋂ x, {P : (Fin (n + 1) → Fin (k + 1)) → ℝ | 0 ≤ P x}) ∩
                {P : (Fin (n + 1) → Fin (k + 1)) → ℝ | ∑ x, P x = 1} := by
            ext P; simp [Simplex]
          rw [hS_eq]
          exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
            (isClosed_eq hsum_cont continuous_const)
        have hsub : Simplex ⊆ Set.Icc (0 : (Fin (n + 1) → Fin (k + 1)) → ℝ) (fun _ => 1) := by
          rintro P ⟨hnn, hsum⟩
          exact ⟨hnn, fun x => hsum ▸ single_le_sum (fun y _ => hnn y) (mem_univ x)⟩
        exact isCompact_Icc.of_isClosed_subset hclosed hsub
      let Pm (m : ℕ) : (Fin (n + 1) → Fin (k + 1)) → ℝ := (listDist hk_pos (gridDenom_pos n k m) (l m) (hl m)).pmf
      have hPm_mem (m : ℕ) : Pm m ∈ Simplex :=
        ⟨(listDist hk_pos (gridDenom_pos n k m) (l m) (hl m)).nonneg,
         (listDist hk_pos (gridDenom_pos n k m) (l m) (hl m)).sum_one⟩
      obtain ⟨P0_fn, hP0_mem, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hPm_mem
      let P0 : ProbDist (Fin (n + 1) → Fin (k + 1)) := ⟨P0_fn, hP0_mem.1, hP0_mem.2⟩
      -- Show for every S, entNum(...) / (D*prec) along φ converges to jointEntVec P0 S
      have hzero : Tendsto (fun m : ℕ => (3 : ℝ) / (2 * ((φ m + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
        have h1 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
        have h2 : Tendsto (fun m : ℕ => (3 / 2 : ℝ) * ((1 : ℝ) / (((φ m : ℕ) : ℝ) + 1))) atTop (nhds 0) := by
          simpa using (h1.comp hφ.tendsto_atTop).const_mul (3 / 2 : ℝ)
        exact h2.congr fun m => by push_cast; field_simp
      have hent_lim (S : Finset (Fin (n + 1))) :
          Tendsto (fun m => (entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits S) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ))
            atTop (nhds (jointEntVec P0 S)) := by
        -- First show jointEntVec (listDist ...) S → jointEntVec P0 S using shannonEntropy_dist_le
        have hl1_zero : Tendsto (fun m => ∑ x, |Pm (φ m) x - P0.pmf x|) atTop (nhds 0) := by
          have hcoord : ∀ x, Tendsto (fun m => |Pm (φ m) x - P0.pmf x|) atTop (nhds 0) := fun x => by
            simpa [P0] using (((continuous_apply x).continuousAt.tendsto.comp hlim).sub
              (tendsto_const_nhds (x := P0_fn x))).abs
          have hsum_tendsto : ∀ s : Finset (Fin (n + 1) → Fin (k + 1)),
              Tendsto (fun m => ∑ x ∈ s, |Pm (φ m) x - P0.pmf x|) atTop (nhds 0) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [tendsto_const_nhds]
            | insert a s ha ih =>
              simpa [Finset.sum_insert ha] using (hcoord a).add ih
          exact hsum_tendsto univ
        have hQ_lim : Tendsto (fun m => jointEntVec (listDist hk_pos (gridDenom_pos n k (φ m)) (l (φ m)) (hl (φ m))) S)
            atTop (nhds (jointEntVec P0 S)) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          have hbound : ∀ m, |jointEntVec (listDist hk_pos (gridDenom_pos n k (φ m)) (l (φ m)) (hl (φ m))) S -
              jointEntVec P0 S| ≤ 4 * (Fintype.card (S → Fin (k + 1)) : ℝ) *
                Real.sqrt (∑ x, |Pm (φ m) x - P0.pmf x|) := fun m => by
            unfold jointEntVec
            refine (shannonEntropy_dist_le _ _).trans ?_
            gcongr
            exact l1_map_le _ _ _
          have hrhs : Tendsto (fun m => 4 * (Fintype.card (S → Fin (k + 1)) : ℝ) *
              Real.sqrt (∑ x, |Pm (φ m) x - P0.pmf x|)) atTop (nhds 0) := by
            have := (Real.continuous_sqrt.continuousAt.tendsto.comp hl1_zero).const_mul
              (4 * (Fintype.card (S → Fin (k + 1)) : ℝ))
            simpa using this
          filter_upwards [(Metric.tendsto_nhds.mp hrhs) ε hε] with m hm
          rw [Real.dist_eq] at hm ⊢
          have hnn : 0 ≤ 4 * (Fintype.card (S → Fin (k + 1)) : ℝ) *
              Real.sqrt (∑ x, |Pm (φ m) x - P0.pmf x|) := by positivity
          rw [sub_zero, abs_of_nonneg hnn] at hm
          exact (hbound m).trans_lt hm
        rw [Metric.tendsto_nhds] at hQ_lim ⊢
        intro ε hε
        have h1 := hQ_lim (ε / 2) (half_pos hε)
        have hq0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((2 * (φ m + 1) : ℕ) : ℝ)) atTop (nhds 0) := by
          have h2 : Tendsto (fun m : ℕ => (1 / 3 : ℝ) * ((3 : ℝ) / (2 * ((φ m + 1 : ℕ) : ℝ)))) atTop (nhds 0) := by
            simpa using hzero.const_mul (1 / 3 : ℝ)
          exact h2.congr fun m => by push_cast; field_simp
        have h2 := (Metric.tendsto_nhds.mp hq0) (ε / 2) (half_pos hε)
        filter_upwards [h1, h2] with m hm1 hm2
        have herr := entNum_approx hk_pos (gridDenom_pos n k (φ m)) (by omega : 0 < 2 * (φ m + 1))
          S (l (φ m)) (hl (φ m))
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm2
        rw [Real.dist_eq] at hm1 ⊢
        linarith [abs_sub_le
          ((entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits S) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ))
          (jointEntVec (listDist hk_pos (gridDenom_pos n k (φ m)) (l (φ m)) (hl (φ m))) S)
          (jointEntVec P0 S)]
      -- Show jointEntVec P0 ∈ AffineSet (inst g) and costY (jointEntVec P0) ≤ p/(q+1)
      have haff : jointEntVec P0 ∈ AffineSet (inst g) := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i
          have hb : CertGadget.bits (IC.lift ({i} : Finset (Fin n))) = 2 ^ i.val := by
            rw [BetaFromHCG.bits_lift, CertGadget.bits_one]
          have h1 : ∀ m, |(entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits (IC.lift {i})) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ) - 1| ≤
            3 / (2 * ((φ m + 1 : ℕ) : ℝ)) := fun m => by
            rw [hb]; exact (hfeas (φ m)).1 i.val i.isLt
          have hle0 := le_of_tendsto_of_tendsto ((hent_lim (IC.lift {i})).sub tendsto_const_nhds |>.abs)
            hzero (Eventually.of_forall h1)
          exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
        · have hb : CertGadget.bits (IC.lift (univ : Finset (Fin n))) = 2 ^ n - 1 := by
            rw [BetaFromHCG.bits_lift, CertGadget.bits_top]; rfl
          have h1 : ∀ m, |(entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits (IC.lift univ)) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ) - n| ≤
            3 / (2 * ((φ m + 1 : ℕ) : ℝ)) := fun m => by
            rw [hb]; exact (hfeas (φ m)).2.1
          have hle0 := le_of_tendsto_of_tendsto ((hent_lim (IC.lift univ)).sub tendsto_const_nhds |>.abs)
            hzero (Eventually.of_forall h1)
          exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
        · intro i
          let K := Region.known (inst g) i
          have hnot : i ∉ K := by simp [K, Region.known, (inst g).irrefl]
          have hb1 : CertGadget.bits (insert (Fin.last n) (IC.lift K)) =
              CertGadget.join (n + 1) (2 ^ n) (BetaFromHCG.sideMask g i.val) := by
            rw [BetaFromHCG.bits_insert_last, BetaFromHCG.sideMask_eq_bits g i]
          have hb2 : CertGadget.bits (insert (Fin.last n) (IC.lift (insert i K))) =
              CertGadget.join (n + 1) (2 ^ n) (CertGadget.join n (2 ^ i.val) (BetaFromHCG.sideMask g i.val)) := by
            rw [BetaFromHCG.bits_insert_last, bits_insert, BetaFromHCG.sideMask_eq_bits g i]
          have h1 : ∀ m, |(entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits (insert (Fin.last n) (IC.lift (insert i K)))) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ) -
            (entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits (insert (Fin.last n) (IC.lift K))) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ)| ≤
            2 * (3 / (2 * ((φ m + 1 : ℕ) : ℝ))) := fun m => by
            rw [hb1, hb2]; exact (hfeas (φ m)).2.2.2.1 i.val i.isLt
          have h2z : Tendsto (fun m : ℕ => 2 * ((3 : ℝ) / (2 * ((φ m + 1 : ℕ) : ℝ)))) atTop (nhds 0) := by
            simpa using hzero.const_mul 2
          have hle0 := le_of_tendsto_of_tendsto (((hent_lim _).sub (hent_lim _)).abs)
            h2z (Eventually.of_forall h1)
          have heq := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
          simp only [IC.after, contract_apply]
          linarith
        · have hb : CertGadget.bits (univ : Finset (Fin (n + 1))) = 2 ^ (n + 1) - 1 := by
            rw [CertGadget.bits_top]; rfl
          have h1 : ∀ m, |(entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits univ) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ) - n| ≤
            3 / (2 * ((φ m + 1 : ℕ) : ℝ)) := fun m => by
            rw [hb]; exact (hfeas (φ m)).2.2.1
          have hle0 := le_of_tendsto_of_tendsto ((hent_lim univ).sub tendsto_const_nhds |>.abs)
            hzero (Eventually.of_forall h1)
          have hu_eq : jointEntVec P0 univ = n := sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
          have hb' : CertGadget.bits (IC.lift (univ : Finset (Fin n))) = 2 ^ n - 1 := by
            rw [BetaFromHCG.bits_lift, CertGadget.bits_top]; rfl
          have h1' : ∀ m, |(entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
              (CertGadget.bits (IC.lift univ)) (l (φ m)) : ℝ) /
            ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ) - n| ≤
            3 / (2 * ((φ m + 1 : ℕ) : ℝ)) := fun m => by
            rw [hb']; exact (hfeas (φ m)).2.1
          have hle0' := le_of_tendsto_of_tendsto ((hent_lim (IC.lift univ)).sub tendsto_const_nhds |>.abs)
            hzero (Eventually.of_forall h1')
          have hb_eq : jointEntVec P0 (IC.lift univ) = n := sub_eq_zero.mp (abs_nonpos_iff.mp hle0')
          exact hu_eq.trans hb_eq.symm
      have hcost : Region.costY (jointEntVec P0) ≤ (p : ℝ) / ((q + 1 : ℕ) : ℝ) := by
        have hb : CertGadget.bits ({Fin.last n} : Finset (Fin (n + 1))) = 2 ^ n := by
          rw [CertGadget.bits_one, Fin.val_last]
        have h1 : ∀ m, (entNum (n + 1) (k + 1) (gridDenom n k (φ m)) (2 * (φ m + 1))
            (CertGadget.bits {Fin.last n}) (l (φ m)) : ℝ) /
          ((gridDenom n k (φ m) * (2 * (φ m + 1)) : ℕ) : ℝ) ≤
          (p : ℝ) / ((q + 1 : ℕ) : ℝ) + 3 / (2 * ((φ m + 1 : ℕ) : ℝ)) := fun m => by
          rw [hb]; exact (hfeas (φ m)).2.2.2.2
        have hrhs : Tendsto (fun m : ℕ => (p : ℝ) / ((q + 1 : ℕ) : ℝ) +
            3 / (2 * ((φ m + 1 : ℕ) : ℝ))) atTop (nhds ((p : ℝ) / ((q + 1 : ℕ) : ℝ))) := by
          simpa using tendsto_const_nhds.add hzero
        exact le_of_tendsto_of_tendsto (hent_lim {Fin.last n}) hrhs (Eventually.of_forall h1)
      have hbeta_le : rate g ≤ Region.costY (jointEntVec P0) :=
        hleast.2 ⟨jointEntVec P0, ⟨⟨P0, rfl⟩, haff⟩, rfl⟩
      linarith
  exact BetaFromHCG.uniform_of_lower_re hlower

end EntropicConverse

open Lean in
run_cmd do
  for n in #[``EntropicConverse.entNum_approx, ``EntropicConverse.prim_entNum,
      ``EntropicConverse.prim_gridFeasible, ``EntropicConverse.jointEntVec_approx,
      ``EntropicConverse.entropic_converse] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
