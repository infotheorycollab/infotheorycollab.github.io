import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.HallTables
import InfoTheory.PaperProofs.SampleCompressionSideBitsSupport.Schemes
import Mathlib.Data.Finset.Sort
import Mathlib.Order.WellFounded

/-! Proposition 1: Run-1-omitted run-pairing codec converting any `(k, b)` unordered
labeled sample compression scheme into a `(2n - 2, 0)` scheme whenever an injective
non-alternating Hall table of block length `n ≥ 2` exists. -/

namespace InfoTheory.PaperProofs.SampleCompressionSideBits

open Finset
open scoped BigOperators

section CodecWithOrder

variable {X : Type*} [LinearOrder X]

private lemma exists_orderEmbOfFin {α : Type*} [LinearOrder α] {s : Finset α} {n : ℕ}
    (h : s.card = n) {x : α} (hx : x ∈ s) :
    ∃ i : Fin n, s.orderEmbOfFin h i = x := by
  have hx' : x ∈ Set.range (s.orderEmbOfFin h) := by
    rw [Finset.range_orderEmbOfFin]
    exact hx
  exact hx'

private lemma sample_ext {S₁ S₂ : Sample X} (hp : S₁.points = S₂.points)
    (hl : ∀ (x : X) (h₁ : x ∈ S₁.points) (h₂ : x ∈ S₂.points),
      S₁.label ⟨x, h₁⟩ = S₂.label ⟨x, h₂⟩) : S₁ = S₂ := by
  cases S₁ with
  | mk p₁ l₁ =>
    cases S₂ with
    | mk p₂ l₂ =>
      dsimp only at hp hl
      subst hp
      congr 1
      funext ⟨x, hx⟩
      exact hl x hx hx

/-- The unified step decoder on a nonempty sorted list of labeled points. -/
def stepDecode {ℓ : ℕ} (hℓ : 0 < ℓ) (u : Fin ℓ → X) (v : Fin ℓ → Bool) (x : X) : Bool :=
  if x < u ⟨0, hℓ⟩ then !v ⟨0, hℓ⟩
  else
    let s := Finset.univ.filter (fun i : Fin ℓ => u i ≤ x)
    if hs : s.Nonempty then v (s.max' hs) else false

/-- The run-start indices of a binary label sequence on `Fin m`: index `0` and every
index where the label differs from its predecessor. -/
private def runStarts {m : ℕ} (ys : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m =>
    if h : 0 < i.val then ys ⟨i.val - 1, by omega⟩ ≠ ys i else True

private lemma mem_runStarts_zero {m : ℕ} (hm : 0 < m) (ys : Fin m → Bool) :
    (⟨0, hm⟩ : Fin m) ∈ runStarts ys := by
  simp [runStarts]

private lemma run_const_between {m : ℕ} (ys : Fin m → Bool) {a b : Fin m}
    (hab : a ≤ b)
    (hno : ∀ j : Fin m, a < j → j ≤ b → j ∉ runStarts ys) :
    ys b = ys a := by
  obtain ⟨bv, hbv⟩ := b
  obtain ⟨av, hav⟩ := a
  have hle : av ≤ bv := hab
  induction bv with
  | zero =>
    have : av = 0 := by omega
    subst this
    rfl
  | succ k ih =>
    by_cases hka : av = k + 1
    · subst hka; rfl
    · have hlt : (⟨av, hav⟩ : Fin m) < ⟨k + 1, hbv⟩ := by
        show av < k + 1; omega
      have hnot : (⟨k + 1, hbv⟩ : Fin m) ∉ runStarts ys :=
        hno ⟨k + 1, hbv⟩ hlt le_rfl
      have heq : ys ⟨k, by omega⟩ = ys ⟨k + 1, hbv⟩ := by
        simp only [runStarts, mem_filter, mem_univ, true_and, Nat.succ_pos, dite_true,
          Nat.add_sub_cancel, not_not] at hnot
        exact hnot
      rw [← heq]
      refine ih (by omega) (by show av ≤ k; omega) ?_ (by omega)
      intro j h1 h2
      exact hno j h1 (le_trans h2 (by show k ≤ k + 1; omega))

private lemma runStarts_alternating {m : ℕ} (ys : Fin m → Bool) :
    let r := (runStarts ys).card
    let s : Fin r ↪o Fin m := (runStarts ys).orderEmbOfFin rfl
    Alternating (fun t : Fin r => ys (s t)) := by
  intro r s i j hj
  have hsj_mem : s j ∈ runStarts ys := Finset.orderEmbOfFin_mem (runStarts ys) rfl j
  have hilt : s i < s j := s.strictMono (show i.val < j.val by omega)
  have hsj_pos : 0 < (s j).val := by
    have : (s i).val < (s j).val := hilt
    omega
  have hdiff : ys ⟨(s j).val - 1, by omega⟩ ≠ ys (s j) := by
    simpa [runStarts, hsj_pos] using hsj_mem
  have hprev_ge : s i ≤ ⟨(s j).val - 1, by omega⟩ := by
    show (s i).val ≤ (s j).val - 1
    have : (s i).val < (s j).val := hilt
    omega
  have hno : ∀ u : Fin m, s i < u → u ≤ ⟨(s j).val - 1, by omega⟩ → u ∉ runStarts ys := by
    intro u h1 h2 hu
    obtain ⟨t, ht⟩ := exists_orderEmbOfFin rfl hu
    have hti : i < t := s.strictMono.lt_iff_lt.mp (ht.symm ▸ h1)
    have htj : t < j := by
      have : s t < s j := by
        rw [ht]
        show u.val < (s j).val
        have : u.val ≤ (s j).val - 1 := h2
        omega
      exact s.strictMono.lt_iff_lt.mp this
    have : i.val < t.val ∧ t.val < j.val := ⟨hti, htj⟩
    omega
  have hconst := run_const_between ys hprev_ge hno
  change ys (s i) ≠ ys (s j)
  rw [← hconst]
  exact hdiff

private lemma label_eq_run_start {m : ℕ} (ys : Fin m → Bool)
    (t : Fin (runStarts ys).card) (j : Fin m)
    (hge : (runStarts ys).orderEmbOfFin rfl t ≤ j)
    (hlt : ∀ (h : t.val + 1 < (runStarts ys).card),
      j < (runStarts ys).orderEmbOfFin rfl ⟨t.val + 1, h⟩) :
    ys j = ys ((runStarts ys).orderEmbOfFin rfl t) := by
  apply run_const_between ys hge
  intro u h1 h2 hu
  obtain ⟨t', ht'⟩ := exists_orderEmbOfFin rfl hu
  have hti : t < t' := ((runStarts ys).orderEmbOfFin rfl).strictMono.lt_iff_lt.mp (ht'.symm ▸ h1)
  have htsucc : t.val + 1 < (runStarts ys).card := by
    have : t.val < t'.val := hti
    have : t'.val < (runStarts ys).card := t'.2
    omega
  have hle_t' : (⟨t.val + 1, htsucc⟩ : Fin (runStarts ys).card) ≤ t' := by
    show t.val + 1 ≤ t'.val
    exact hti
  have h1' : (runStarts ys).orderEmbOfFin rfl ⟨t.val + 1, htsucc⟩ ≤ u :=
    ht' ▸ ((runStarts ys).orderEmbOfFin rfl).monotone hle_t'
  exact not_lt_of_ge (h1'.trans h2) (hlt htsucc)

private lemma alternating_tail {r : ℕ} {w : Word r} (hw : Alternating w) (hr : 1 ≤ r) :
    Alternating (fun i : Fin (r - 1) => w ⟨i.val + 1, by omega⟩) := by
  intro i j hj
  exact hw ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ (by simp [hj])

/-- Helper: existence of an injective non-alternating Hall table for `n ≥ 2` forces `k + 2 ≤ n`. -/
private lemma table_forces_k_le_n_sub_two {n k b : ℕ} (hn : 2 ≤ n)
    (τ : TableInput n k b → {w : Word n // ¬ Alternating w}) (hτ : Function.Injective τ) :
    k + 2 ≤ n := by
  have hvol := (hall_table_finite_volume hn τ hτ).1
  by_contra hlt
  push_neg at hlt
  have hsum_ge : ∑ i ∈ Finset.range n, n.choose i * 2 ^ i ≤
      ∑ i ∈ Finset.range (k + 1), n.choose i * 2 ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hbinom : (∑ i ∈ Finset.range (n + 1), n.choose i * 2 ^ i) = 3 ^ n := by
    have h := add_pow (2 : ℕ) 1 n
    change 3 ^ n = _ at h
    rw [h]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_comm]
  have hsplit : ∑ i ∈ Finset.range n, n.choose i * 2 ^ i + 2 ^ n = 3 ^ n := by
    rw [← hbinom, Finset.sum_range_succ]
    simp
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
  have h3_gt : 2 * 2 ^ n ≤ 3 ^ n := by
    clear hvol hlt hsum_ge hbinom hsplit h1 τ hτ
    induction n with
    | zero => omega
    | succ d ih =>
      rcases d with _ | _ | d'
      · omega
      · norm_num
      · have ih' := ih (by omega)
        have h3s : 3 ^ (d' + 3) = 3 * 3 ^ (d' + 2) := by ring
        have h2s : 2 * 2 ^ (d' + 3) = 2 * (2 * 2 ^ (d' + 2)) := by ring
        omega
  have hle : ∑ i ∈ Finset.range n, n.choose i * 2 ^ i ≤ 2 ^ n - 2 := by
    calc ∑ i ∈ Finset.range n, n.choose i * 2 ^ i
      _ ≤ ∑ i ∈ Finset.range (k + 1), n.choose i * 2 ^ i := hsum_ge
      _ ≤ 2 ^ b * ∑ i ∈ Finset.range (k + 1), n.choose i * 2 ^ i :=
          Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ 2 ^ n - 2 := hvol
  have h2n_ge : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  omega

/-- Reconstruct a `Sample X` from a strictly increasing sequence of points and labels. -/
private noncomputable def sampleOfEmb {ℓ : ℕ} (u : Fin ℓ ↪o X) (v : Fin ℓ → Bool) : Sample X where
  points := Finset.univ.image u
  label := fun x =>
    v (Classical.choose (Finset.mem_image.mp x.2))

private lemma sampleOfEmb_card {ℓ : ℕ} (u : Fin ℓ ↪o X) (v : Fin ℓ → Bool) :
    (sampleOfEmb u v).points.card = ℓ := by
  simp [sampleOfEmb, Finset.card_image_of_injective _ u.injective]

private lemma sampleOfEmb_orderEmb_apply {ℓ : ℕ} (u : Fin ℓ ↪o X) (v : Fin ℓ → Bool)
    (i : Fin (sampleOfEmb u v).points.card) :
    (sampleOfEmb u v).points.orderEmbOfFin rfl i = u (i.cast (sampleOfEmb_card u v)) := by
  let hcard := sampleOfEmb_card u v
  let f : Fin (sampleOfEmb u v).points.card ↪o X :=
    (Fin.castOrderIso hcard).toOrderEmbedding.trans u
  have hmem : ∀ j, f j ∈ (sampleOfEmb u v).points := fun j =>
    Finset.mem_image_of_mem u (Finset.mem_univ (j.cast hcard))
  have heq : (sampleOfEmb u v).points.orderEmbOfFin rfl = f :=
    (Finset.orderEmbOfFin_unique' rfl hmem).symm
  have := congrArg (fun g : Fin (sampleOfEmb u v).points.card ↪o X => g i) heq
  exact this

private lemma sampleOfEmb_label {ℓ : ℕ} (u : Fin ℓ ↪o X) (v : Fin ℓ → Bool) (i : Fin ℓ) :
    (sampleOfEmb u v).label ⟨u i, Finset.mem_image_of_mem u (Finset.mem_univ i)⟩ = v i := by
  dsimp only [sampleOfEmb]
  have hspec := Classical.choose_spec
    (Finset.mem_image.mp (Finset.mem_image_of_mem u (Finset.mem_univ i)))
  have heq : Classical.choose (Finset.mem_image.mp (Finset.mem_image_of_mem u (Finset.mem_univ i))) = i :=
    u.injective hspec.2
  rw [heq]

/-- Proposition 1 (ordered domain version): given an injective non-alternating Hall table
of block length `n ≥ 2`, any `(k, b)` scheme converts into a `(2n - 2, 0)` scheme. -/
theorem run_pairing_codec_linearOrder {C : Set (X → Bool)} {k b n : ℕ} (hn : 2 ≤ n)
    (τ : TableInput n k b → {w : Word n // ¬ Alternating w})
    (hτ_inj : Function.Injective τ) (hτ_ext : ∀ u, Extends u (τ u).val)
    (hcomp : AdmitsCompression C k b) :
    AdmitsCompression C (2 * n - 2) 0 := by
  classical
  have hkn : k + 2 ≤ n := table_forces_k_le_n_sub_two hn τ hτ_inj
  obtain ⟨decode0, hdecode0⟩ := hcomp
  let decode : {U : Sample X // U.points.card ≤ 2 * n - 2} → Fin (2 ^ 0) → X → Bool :=
    fun U _ =>
      let ℓ := U.1.points.card
      if hℓ : ℓ = 0 then
        fun _ => false
      else
        let u : Fin ℓ ↪o X := U.1.points.orderEmbOfFin rfl
        let v : Word ℓ := fun i => U.1.label ⟨u i, Finset.orderEmbOfFin_mem U.1.points rfl i⟩
        if Alternating v then
          stepDecode (Nat.pos_of_ne_zero hℓ) u v
        else
          if hℓn : ℓ = n then
            let w : Word n := fun i => v (i.cast hℓn.symm)
            if hw : ∃ inp : TableInput n k b, (τ inp).val = w then
              let inp := Classical.choose hw
              let I := inp.1.1
              let j := inp.2
              let Tpts : Finset X := I.val.image (fun i => u (i.cast hℓn.symm))
              let T : Sample X :=
                ⟨Tpts, fun x => U.1.label ⟨x.1, by
                  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
                  rw [← hi]
                  exact Finset.orderEmbOfFin_mem U.1.points rfl _⟩⟩
              have hTcard : T.points.card ≤ k := by
                calc Tpts.card ≤ I.val.card := Finset.card_image_le
                  _ ≤ k := I.2
              decode0 ⟨T, hTcard⟩ j
            else fun _ => false
          else fun _ => false
  refine ⟨decode, ?_⟩
  intro S hS
  let m := S.points.card
  let pts : Fin m ↪o X := S.points.orderEmbOfFin rfl
  let ys : Fin m → Bool := fun i => S.label ⟨pts i, Finset.orderEmbOfFin_mem S.points rfl i⟩
  let R := runStarts ys
  let r := R.card
  let s : Fin r ↪o Fin m := R.orderEmbOfFin rfl
  have hsalt : Alternating (fun t : Fin r => ys (s t)) := runStarts_alternating ys
  -- Case 1: r = 0 (so m = 0, S.points = ∅)
  by_cases hr0 : r = 0
  · have hm0 : m = 0 := by
      by_contra hm
      have hmem : (⟨0, Nat.pos_of_ne_zero hm⟩ : Fin m) ∈ R := mem_runStarts_zero _ ys
      have : 0 < r := Finset.card_pos.mpr ⟨_, hmem⟩
      omega
    have hSempty : S.points = ∅ := Finset.card_eq_zero.mp hm0
    let U : Sample X := ⟨∅, fun x => (Finset.notMem_empty x.1 x.2).elim⟩
    refine ⟨⟨U, by simp [U]⟩, ⟨0, by simp⟩, ⟨by simp [U], ?_⟩, ?_⟩
    · intro x; exact (Finset.notMem_empty x.1 x.2).elim
    · intro x; exfalso; rw [hSempty] at x; exact Finset.notMem_empty x.1 x.2
  -- Case 2: r = 1
  · by_cases hr1 : r = 1
    · have hm_pos : 0 < m := by
        by_contra hm
        have hm0 : m = 0 := by omega
        have : R = ∅ := by ext i; exact (Nat.not_lt_zero i.val (hm0 ▸ i.2)).elim
        have : r = 0 := by simp [r, this]
        omega
      have hs0 : s ⟨0, by omega⟩ = ⟨0, hm_pos⟩ := by
        have hmem0 : (⟨0, hm_pos⟩ : Fin m) ∈ R := mem_runStarts_zero hm_pos ys
        obtain ⟨t, ht⟩ := exists_orderEmbOfFin rfl hmem0
        have ht_lt : t.val < r := t.2
        have ht_val : t.val = 0 := by omega
        have ht0 : t = ⟨0, by omega⟩ := Fin.ext ht_val
        exact ht0 ▸ ht
      let u1 : Fin 1 ↪o X :=
        ⟨⟨fun _ => pts ⟨0, hm_pos⟩, fun a b _ => Subsingleton.elim a b⟩,
          fun {a b} => by simp [Subsingleton.elim a b]⟩
      let v1 : Word 1 := fun _ => ys ⟨0, hm_pos⟩
      let U := sampleOfEmb u1 v1
      have hUcard : U.points.card ≤ 2 * n - 2 := by
        rw [sampleOfEmb_card]; omega
      refine ⟨⟨U, hUcard⟩, ⟨0, by simp⟩, ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.orderEmbOfFin_mem S.points rfl ⟨0, hm_pos⟩
        · intro x
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
          have hx : x = ⟨u1 i, Finset.mem_image_of_mem u1 (Finset.mem_univ i)⟩ := Subtype.ext hi.symm
          rw [hx, sampleOfEmb_label]
          rfl
      · intro x
        have hℓ1 : U.points.card = 1 := sampleOfEmb_card u1 v1
        have hℓne : U.points.card ≠ 0 := by omega
        have hu_eq : ∀ i : Fin U.points.card, U.points.orderEmbOfFin rfl i = u1 (i.cast hℓ1) :=
          sampleOfEmb_orderEmb_apply u1 v1
        have hv_eq : (fun i : Fin U.points.card =>
            U.label ⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩) =
            fun i => v1 (i.cast hℓ1) := by
          funext i
          have hsub : (⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩ : U.points) =
              ⟨u1 (i.cast hℓ1), Finset.mem_image_of_mem u1 (Finset.mem_univ _)⟩ :=
            Subtype.ext (hu_eq i)
          rw [hsub, sampleOfEmb_label]
        have halt1 : Alternating (fun i : Fin U.points.card =>
            U.label ⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩) := by
          intro i j hj
          have hi := i.2; have hj' := j.2; omega
        dsimp only [decode]
        simp only [hℓne, ↓reduceDIte, halt1, ↓reduceIte]
        obtain ⟨j, hj⟩ := exists_orderEmbOfFin rfl x.2
        have hu0 : U.points.orderEmbOfFin rfl ⟨0, Nat.pos_of_ne_zero hℓne⟩ = pts ⟨0, hm_pos⟩ :=
          hu_eq ⟨0, Nat.pos_of_ne_zero hℓne⟩
        have hle0 : pts ⟨0, hm_pos⟩ ≤ x.1 := by
          rw [← hj]; exact pts.monotone (Nat.zero_le j.val)
        have hnotlt : ¬ (x.1 < U.points.orderEmbOfFin rfl ⟨0, Nat.pos_of_ne_zero hℓne⟩) := by
          rw [hu0]; exact not_lt_of_ge hle0
        dsimp only [stepDecode]
        simp only [hnotlt, ↓reduceIte]
        have hne : (Finset.univ.filter (fun i : Fin U.points.card =>
            U.points.orderEmbOfFin rfl i ≤ x.1)).Nonempty :=
          ⟨⟨0, Nat.pos_of_ne_zero hℓne⟩, by simp [hu0, hle0]⟩
        simp only [hne, ↓reduceDIte]
        rw [congrFun hv_eq _]
        change ys ⟨0, hm_pos⟩ = S.label x
        have hysj : ys j = ys ⟨0, hm_pos⟩ := by
          have := label_eq_run_start ys
            ⟨0, show 0 < (runStarts ys).card by change 0 < r; omega⟩ j
            (by rw [hs0]; exact Nat.zero_le j.val)
            (fun h => by change 0 + 1 < r at h; omega)
          rwa [hs0] at this
        rw [← hysj]
        dsimp only [ys]
        exact congrArg S.label (Subtype.ext hj)
    -- Case 3: 2 ≤ r ≤ 2n - 1
    · by_cases hr_small : r ≤ 2 * n - 1
      · have hr2 : 2 ≤ r := by omega
        let ℓ := r - 1
        let idxEmb : Fin ℓ ↪o Fin r :=
          ⟨⟨fun i => ⟨i.val + 1, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩,
            fun {a b} => by show a.val + 1 ≤ b.val + 1 ↔ a.val ≤ b.val; omega⟩
        let uEmb : Fin ℓ ↪o X := idxEmb.trans (s.trans pts)
        let vWord : Word ℓ := fun i => ys (s (idxEmb i))
        let U := sampleOfEmb uEmb vWord
        have hUcard : U.points.card = ℓ := sampleOfEmb_card uEmb vWord
        have hUle : U.points.card ≤ 2 * n - 2 := by rw [hUcard]; omega
        refine ⟨⟨U, hUle⟩, ⟨0, by simp⟩, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.orderEmbOfFin_mem S.points rfl (s (idxEmb i))
          · intro x
            obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
            have hx : x = ⟨uEmb i, Finset.mem_image_of_mem uEmb (Finset.mem_univ i)⟩ :=
              Subtype.ext hi.symm
            rw [hx, sampleOfEmb_label]
            rfl
        · intro x
          have hℓne : U.points.card ≠ 0 := by omega
          have hu_eq : ∀ i : Fin U.points.card, U.points.orderEmbOfFin rfl i = uEmb (i.cast hUcard) :=
            sampleOfEmb_orderEmb_apply uEmb vWord
          have hv_eq : ∀ i : Fin U.points.card,
              U.label ⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩ =
              vWord (i.cast hUcard) := by
            intro i
            have hsub : (⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩ : U.points) =
                ⟨uEmb (i.cast hUcard), Finset.mem_image_of_mem uEmb (Finset.mem_univ _)⟩ :=
              Subtype.ext (hu_eq i)
            rw [hsub, sampleOfEmb_label]
          have haltU : Alternating (fun i : Fin U.points.card =>
              U.label ⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩) := by
            intro i j hj
            dsimp only
            rw [hv_eq, hv_eq]
            exact alternating_tail hsalt (by omega) (i.cast hUcard) (j.cast hUcard) (by simpa using hj)
          dsimp only [decode]
          simp only [hℓne, ↓reduceDIte, haltU, ↓reduceIte]
          obtain ⟨j, hj⟩ := exists_orderEmbOfFin rfl x.2
          have hSlabel : S.label x = ys j := congrArg S.label (Subtype.ext hj.symm)
          rw [hSlabel]
          dsimp only [stepDecode]
          by_cases hlt0 : x.1 < U.points.orderEmbOfFin rfl ⟨0, Nat.pos_of_ne_zero hℓne⟩
          · simp only [hlt0, ↓reduceIte]
            rw [hv_eq]
            have hjs1 : j < s ⟨1, by omega⟩ := by
              rw [hu_eq] at hlt0
              exact pts.strictMono.lt_iff_lt.mp (hj.symm ▸ hlt0)
            have hs0 : s ⟨0, by omega⟩ ≤ j := by
              have hmem0 : (⟨0, by have := j.2; omega⟩ : Fin m) ∈ R := mem_runStarts_zero _ ys
              obtain ⟨t, ht⟩ := exists_orderEmbOfFin rfl hmem0
              have : s ⟨0, by omega⟩ ≤ s t := s.monotone (Nat.zero_le t.val)
              rw [ht] at this
              exact this.trans (Nat.zero_le j.val)
            have hys0 : ys j = ys (s ⟨0, by omega⟩) :=
              label_eq_run_start ys ⟨0, show 0 < (runStarts ys).card by change 0 < r; omega⟩ j
                hs0 (fun _ => hjs1)
            have hdiff : ys (s ⟨0, by omega⟩) ≠ ys (s ⟨1, by omega⟩) :=
              hsalt ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
            rw [hys0]
            dsimp only [vWord, idxEmb]
            have hidx1 : (⟨((⟨0, Nat.pos_of_ne_zero hℓne⟩ : Fin U.points.card).cast hUcard).val + 1,
                by omega⟩ : Fin r) = ⟨1, by omega⟩ := Fin.ext rfl
            change (!ys (s ⟨((⟨0, Nat.pos_of_ne_zero hℓne⟩ : Fin U.points.card).cast hUcard).val + 1,
                by omega⟩)) = ys (s ⟨0, by omega⟩)
            rw [hidx1]
            cases h0 : ys (s ⟨0, by omega⟩) <;> cases h1 : ys (s ⟨1, by omega⟩) <;> simp_all
          · simp only [hlt0, ↓reduceIte]
            have hle0 : U.points.orderEmbOfFin rfl ⟨0, Nat.pos_of_ne_zero hℓne⟩ ≤ x.1 :=
              le_of_not_gt hlt0
            let filt := Finset.univ.filter (fun i : Fin U.points.card =>
              U.points.orderEmbOfFin rfl i ≤ x.1)
            have hne : filt.Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hℓne⟩, by simp [filt, hle0]⟩
            have hne' : (Finset.univ.filter (fun i : Fin U.points.card =>
                U.points.orderEmbOfFin rfl i ≤ x.1)).Nonempty := hne
            simp only [hne', ↓reduceDIte]
            rw [hv_eq]
            let imax := filt.max' hne
            have himax_le : U.points.orderEmbOfFin rfl imax ≤ x.1 :=
              (Finset.mem_filter.mp (Finset.max'_mem filt hne)).2
            have himax_ge : s (idxEmb (imax.cast hUcard)) ≤ j := by
              rw [hu_eq] at himax_le
              exact pts.le_iff_le.mp (hj.symm ▸ himax_le)
            have himax_lt : ∀ (h : (idxEmb (imax.cast hUcard)).val + 1 < r),
                j < s ⟨(idxEmb (imax.cast hUcard)).val + 1, h⟩ := by
              intro h
              by_contra hge
              push_neg at hge
              let inext : Fin U.points.card := ⟨imax.val + 1, by
                have : (idxEmb (imax.cast hUcard)).val = imax.val + 1 := rfl
                omega⟩
              have hinext_mem : inext ∈ filt := by
                simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [hu_eq, ← hj]
                exact pts.monotone hge
              have hle_max := Finset.le_max' filt inext hinext_mem
              have : imax.val + 1 ≤ imax.val := hle_max
              omega
            exact (label_eq_run_start ys (idxEmb (imax.cast hUcard)) j himax_ge himax_lt).symm
      -- Case 4: r ≥ 2n (run-pairing + non-alternating Hall code)
      · have hr_ge : 2 * n ≤ r := by omega
        obtain ⟨⟨T, hTcard⟩, j0, hTsub, hTcons⟩ := hdecode0 S hS
        obtain ⟨hTpts, hTlab⟩ := hTsub
        let Tidx : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => pts i ∈ T.points)
        have hTidx_card : Tidx.card = T.points.card := by
          have hbij : Tidx.image pts = T.points := by
            ext x
            simp only [Tidx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              obtain ⟨i, hi⟩ := exists_orderEmbOfFin rfl (hTpts hx)
              exact ⟨i, hi.symm ▸ hx, hi⟩
          rw [← hbij, Finset.card_image_of_injective _ pts.injective]
        have hTidx_le_k : Tidx.card ≤ k := hTidx_card ▸ hTcard
        let inPair (p : Fin n) (i : Fin m) : Prop :=
          s ⟨2 * p.val, by omega⟩ ≤ i ∧
          ∀ (h : 2 * p.val + 2 < r), i < s ⟨2 * p.val + 2, h⟩
        let freePairs : Finset (Fin n) :=
          Finset.univ.filter (fun p : Fin n => ∀ i ∈ Tidx, ¬ inPair p i)
        have hpair_disj : ∀ p q : Fin n, ∀ i : Fin m, inPair p i → inPair q i → p = q := by
          intro p q i hp hq
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h2 : 2 * p.val + 2 ≤ 2 * q.val := by
              have : p.val < q.val := hlt; omega
            have h2r : 2 * p.val + 2 < r := by omega
            have h1 := hp.2 h2r
            have h3 : s ⟨2 * p.val + 2, h2r⟩ ≤ s ⟨2 * q.val, by omega⟩ :=
              s.monotone (show (⟨2 * p.val + 2, h2r⟩ : Fin r) ≤ ⟨2 * q.val, by omega⟩ from h2)
            exact not_lt_of_ge (h3.trans hq.1) h1
          · have h2 : 2 * q.val + 2 ≤ 2 * p.val := by
              have : q.val < p.val := hgt; omega
            have h2r : 2 * q.val + 2 < r := by omega
            have h1 := hq.2 h2r
            have h3 : s ⟨2 * q.val + 2, h2r⟩ ≤ s ⟨2 * p.val, by omega⟩ :=
              s.monotone (show (⟨2 * q.val + 2, h2r⟩ : Fin r) ≤ ⟨2 * p.val, by omega⟩ from h2)
            exact not_lt_of_ge (h3.trans hp.1) h1
        have hfree_card : n - Tidx.card ≤ freePairs.card := by
          let bad := (Finset.univ : Finset (Fin n)) \ freePairs
          have hbad_le : bad.card ≤ Tidx.card := by
            have hhit : ∀ p ∈ bad, ∃ i ∈ Tidx, inPair p i := by
              intro p hp
              have hnot : p ∉ freePairs := (Finset.mem_sdiff.mp hp).2
              simp only [freePairs, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
                not_not] at hnot
              obtain ⟨i, hi, hp'⟩ := hnot
              exact ⟨i, hi, hp'⟩
            let witness : Fin n → Fin m := fun p =>
              if h : p ∈ bad then Classical.choose (hhit p h) else ⟨0, by
                have := (s ⟨0, by omega⟩).2; omega⟩
            have hmaps : ∀ p ∈ bad, witness p ∈ Tidx := by
              intro p hp
              simp only [witness, hp, ↓reduceDIte]
              exact (Classical.choose_spec (hhit p hp)).1
            have hinj : Set.InjOn witness ↑bad := by
              intro p hp q hq heq
              have hp' := (Classical.choose_spec (hhit p hp)).2
              have hq' := (Classical.choose_spec (hhit q hq)).2
              have hp_mem : p ∈ bad := hp
              have hq_mem : q ∈ bad := hq
              have hw : Classical.choose (hhit p hp) = Classical.choose (hhit q hq) := by
                have h1 : witness p = Classical.choose (hhit p hp_mem) := by simp [witness, hp_mem]
                have h2 : witness q = Classical.choose (hhit q hq_mem) := by simp [witness, hq_mem]
                exact h1.symm.trans (heq.trans h2)
              exact hpair_disj p q _ hp' (hw ▸ hq')
            exact Finset.card_le_card_of_injOn witness hmaps hinj
          have hsum : bad.card + freePairs.card = n := by
            have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ freePairs)
            simpa [bad] using this
          omega
        obtain ⟨chosen, hchosen_sub, hchosen_card⟩ := Finset.exists_subset_card_eq hfree_card
        let pick (p : Fin n) (bit : Bool) : Fin m :=
          if ys (s ⟨2 * p.val, by omega⟩) = bit then s ⟨2 * p.val, by omega⟩
          else s ⟨2 * p.val + 1, by omega⟩
        have hpick_label (p : Fin n) (bit : Bool) : ys (pick p bit) = bit := by
          dsimp only [pick]
          split_ifs with h
          · exact h
          · have hdiff := hsalt ⟨2 * p.val, by omega⟩ ⟨2 * p.val + 1, by omega⟩ rfl
            cases h0 : ys (s ⟨2 * p.val, by omega⟩) <;>
            cases h1 : ys (s ⟨2 * p.val + 1, by omega⟩) <;>
            cases bit <;> simp_all
        have hpick_ge (p : Fin n) (bit : Bool) : s ⟨2 * p.val, by omega⟩ ≤ pick p bit := by
          dsimp only [pick]
          split_ifs
          · exact le_rfl
          · exact s.monotone (show 2 * p.val ≤ 2 * p.val + 1 by omega)
        have hpick_le (p : Fin n) (bit : Bool) : pick p bit ≤ s ⟨2 * p.val + 1, by omega⟩ := by
          dsimp only [pick]
          split_ifs
          · exact s.monotone (show 2 * p.val ≤ 2 * p.val + 1 by omega)
          · exact le_rfl
        have hfree_sep : ∀ p ∈ chosen, ∀ i ∈ Tidx,
            i < s ⟨2 * p.val, by omega⟩ ∨ s ⟨2 * p.val + 1, by omega⟩ < i := by
          intro p hp i hi
          have hnot := (Finset.mem_filter.mp (hchosen_sub hp)).2 i hi
          by_cases hlt : i < s ⟨2 * p.val, by omega⟩
          · exact Or.inl hlt
          · right
            have hge : s ⟨2 * p.val, by omega⟩ ≤ i := le_of_not_gt hlt
            simp only [inPair, hge, true_and, not_forall, not_lt] at hnot
            obtain ⟨h2r, hge2⟩ := hnot
            have h12 : s ⟨2 * p.val + 1, by omega⟩ < s ⟨2 * p.val + 2, h2r⟩ :=
              s.strictMono (show 2 * p.val + 1 < 2 * p.val + 2 by omega)
            exact lt_of_lt_of_le h12 hge2
        let pairStart : Fin n → Fin m := fun p => s ⟨2 * p.val, by omega⟩
        have hpairStart_inj : Function.Injective pairStart := by
          intro p q heq
          have := s.injective heq
          have : 2 * p.val = 2 * q.val := congrArg Fin.val this
          exact Fin.ext (by omega)
        have hdisj_base : Disjoint Tidx (chosen.image pairStart) := by
          rw [Finset.disjoint_left]
          intro i hiT hiImg
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hiImg
          rcases hfree_sep p hp (pairStart p) hiT with h1 | h2
          · exact lt_irrefl _ h1
          · have : s ⟨2 * p.val, by omega⟩ < s ⟨2 * p.val + 1, by omega⟩ :=
              s.strictMono (show 2 * p.val < 2 * p.val + 1 by omega)
            exact lt_asymm this h2
        let BaseSet : Finset (Fin m) := Tidx ∪ chosen.image pairStart
        have hBase_card : BaseSet.card = n := by
          rw [Finset.card_union_of_disjoint hdisj_base,
            Finset.card_image_of_injective _ hpairStart_inj, hchosen_card]
          omega
        let e0 : Fin n ↪o Fin m := BaseSet.orderEmbOfFin hBase_card
        let Iset : Finset (Fin n) := Finset.univ.filter (fun t : Fin n => e0 t ∈ Tidx)
        have hIset_card : Iset.card = Tidx.card := by
          have hbij : Iset.image e0 = Tidx := by
            ext i
            simp only [Iset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ht
            · intro hi
              have hmem : i ∈ BaseSet := Finset.mem_union_left _ hi
              obtain ⟨t, ht⟩ := exists_orderEmbOfFin hBase_card hmem
              exact ⟨t, ht.symm ▸ hi, ht⟩
          rw [← hbij, Finset.card_image_of_injective _ e0.injective]
        let I : Slots n k := ⟨Iset, hIset_card.le.trans hTidx_le_k⟩
        let a : I.val → Bool := fun t => ys (e0 t.1)
        let inp : TableInput n k b := (⟨I, a⟩, j0)
        let w : Word n := (τ inp).val
        have hw_nalt : ¬ Alternating w := (τ inp).2
        have hw_ext : Extends inp w := hτ_ext inp
        have hnotI_pair : ∀ t : Fin n, t ∉ Iset → ∃ p ∈ chosen, e0 t = pairStart p := by
          intro t ht
          have hmem : e0 t ∈ BaseSet := Finset.orderEmbOfFin_mem BaseSet hBase_card t
          have hnotT : e0 t ∉ Tidx := by simpa [Iset] using ht
          rcases Finset.mem_union.mp hmem with hT | hImg
          · exact (hnotT hT).elim
          · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hImg
            exact ⟨p, hp, heq.symm⟩
        let f : Fin n → Fin m := fun t =>
          if ht : t ∈ Iset then e0 t
          else pick (Classical.choose (hnotI_pair t ht)) (w t)
        have hf_strict : StrictMono f := by
          intro t1 t2 hlt
          have he0_lt : e0 t1 < e0 t2 := e0.strictMono hlt
          dsimp only [f]
          split_ifs with h1 h2 h2
          · exact he0_lt
          · let p2 := Classical.choose (hnotI_pair t2 h2)
            have hp2_eq : e0 t2 = s ⟨2 * p2.val, by omega⟩ :=
              (Classical.choose_spec (hnotI_pair t2 h2)).2
            have he0_lt' : e0 t1 < s ⟨2 * p2.val, by omega⟩ := hp2_eq ▸ he0_lt
            exact lt_of_lt_of_le he0_lt' (hpick_ge p2 (w t2))
          · let p1 := Classical.choose (hnotI_pair t1 h1)
            have hp1_mem : p1 ∈ chosen := (Classical.choose_spec (hnotI_pair t1 h1)).1
            have hp1_eq : e0 t1 = s ⟨2 * p1.val, by omega⟩ :=
              (Classical.choose_spec (hnotI_pair t1 h1)).2
            have ht2T : e0 t2 ∈ Tidx := (Finset.mem_filter.mp h2).2
            rcases hfree_sep p1 hp1_mem (e0 t2) ht2T with hbad | hgood
            · have he0_lt' : s ⟨2 * p1.val, by omega⟩ < e0 t2 := hp1_eq ▸ he0_lt
              exact (lt_asymm he0_lt' hbad).elim
            · exact lt_of_le_of_lt (hpick_le p1 (w t1)) hgood
          · let p1 := Classical.choose (hnotI_pair t1 h1)
            let p2 := Classical.choose (hnotI_pair t2 h2)
            have hp1_eq : e0 t1 = s ⟨2 * p1.val, by omega⟩ :=
              (Classical.choose_spec (hnotI_pair t1 h1)).2
            have hp2_eq : e0 t2 = s ⟨2 * p2.val, by omega⟩ :=
              (Classical.choose_spec (hnotI_pair t2 h2)).2
            have hp12 : s ⟨2 * p1.val, by omega⟩ < s ⟨2 * p2.val, by omega⟩ := by
              rw [← hp1_eq, ← hp2_eq]; exact he0_lt
            have hp1_lt_p2 : p1.val < p2.val := by
              have := s.strictMono.lt_iff_lt.mp hp12
              have : 2 * p1.val < 2 * p2.val := this
              omega
            have hmid : s ⟨2 * p1.val + 1, by omega⟩ < s ⟨2 * p2.val, by omega⟩ :=
              s.strictMono (show 2 * p1.val + 1 < 2 * p2.val by omega)
            exact lt_of_le_of_lt (hpick_le p1 (w t1)) (lt_of_lt_of_le hmid (hpick_ge p2 (w t2)))
        have hf_label : ∀ t : Fin n, ys (f t) = w t := by
          intro t
          dsimp only [f]
          split_ifs with ht
          · exact (hw_ext ⟨t, ht⟩).symm
          · exact hpick_label _ (w t)
        let uEmb : Fin n ↪o X := (OrderEmbedding.ofStrictMono f hf_strict).trans pts
        let U := sampleOfEmb uEmb w
        have hUcard : U.points.card = n := sampleOfEmb_card uEmb w
        have hUle : U.points.card ≤ 2 * n - 2 := by rw [hUcard]; omega
        refine ⟨⟨U, hUle⟩, ⟨0, by simp⟩, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
            exact Finset.orderEmbOfFin_mem S.points rfl (f t)
          · intro x
            obtain ⟨t, _, ht⟩ := Finset.mem_image.mp x.2
            have hx : x = ⟨uEmb t, Finset.mem_image_of_mem uEmb (Finset.mem_univ t)⟩ :=
              Subtype.ext ht.symm
            rw [hx, sampleOfEmb_label, ← hf_label t]
            rfl
        · have hℓne : U.points.card ≠ 0 := by omega
          have hu_eq : ∀ i : Fin U.points.card, U.points.orderEmbOfFin rfl i = uEmb (i.cast hUcard) :=
            sampleOfEmb_orderEmb_apply uEmb w
          have hv_eq : ∀ i : Fin U.points.card,
              U.label ⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩ =
              w (i.cast hUcard) := by
            intro i
            have hsub : (⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩ : U.points) =
                ⟨uEmb (i.cast hUcard), Finset.mem_image_of_mem uEmb (Finset.mem_univ _)⟩ :=
              Subtype.ext (hu_eq i)
            rw [hsub, sampleOfEmb_label]
          have hnaltU : ¬ Alternating (fun i : Fin U.points.card =>
              U.label ⟨U.points.orderEmbOfFin rfl i, Finset.orderEmbOfFin_mem U.points rfl i⟩) := by
            intro halt
            apply hw_nalt
            intro i j hj
            have := halt (i.cast hUcard.symm) (j.cast hUcard.symm) (by simpa using hj)
            simpa [hv_eq] using this
          have hw_eq : (fun i : Fin n =>
              U.label ⟨U.points.orderEmbOfFin rfl (i.cast hUcard.symm),
                Finset.orderEmbOfFin_mem U.points rfl _⟩) = w := by
            funext i; simpa using hv_eq (i.cast hUcard.symm)
          have hdec_eq : decode ⟨U, hUle⟩ ⟨0, by simp⟩ = decode0 ⟨T, hTcard⟩ j0 := by
            have hn0 : n ≠ 0 := by omega
            dsimp only [decode]
            simp only [hℓne, hn0, ↓reduceDIte, hnaltU, ↓reduceIte, hUcard]
            have hex : ∃ inp' : TableInput n k b, (τ inp').val =
                fun i : Fin n => U.label ⟨U.points.orderEmbOfFin rfl (i.cast hUcard.symm),
                  Finset.orderEmbOfFin_mem U.points rfl _⟩ :=
              ⟨inp, hw_eq.symm⟩
            simp only [hex, ↓reduceDIte]
            have hinp_eq : Classical.choose hex = inp := by
              apply hτ_inj
              apply Subtype.ext
              exact (Classical.choose_spec hex).trans hw_eq
            have hTrec_pts :
                (Classical.choose hex).1.1.val.image
                  (fun i : Fin n => U.points.orderEmbOfFin rfl (i.cast hUcard.symm)) = T.points := by
              rw [hinp_eq]
              ext x
              simp only [inp, I, Finset.mem_image]
              constructor
              · rintro ⟨t, ht, rfl⟩
                rw [hu_eq]
                have hf_t : f t = e0 t := by simp [f, ht]
                change pts (f t) ∈ T.points
                rw [hf_t]
                exact (Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).2
              · intro hx
                obtain ⟨i, hi⟩ := exists_orderEmbOfFin rfl (hTpts hx)
                have hiT : i ∈ Tidx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ hx⟩
                have hiB : i ∈ BaseSet := Finset.mem_union_left _ hiT
                obtain ⟨t, ht⟩ := exists_orderEmbOfFin hBase_card hiB
                have htI : t ∈ Iset := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht.symm ▸ hiT⟩
                refine ⟨t, htI, ?_⟩
                rw [hu_eq]
                change pts (f t) = x
                have hf_t : f t = e0 t := by simp [f, htI]
                rw [hf_t, ht, hi]
            have hTrec_eq :
                (⟨⟨(Classical.choose hex).1.1.val.image
                    (fun i : Fin n => U.points.orderEmbOfFin rfl (i.cast hUcard.symm)),
                  fun x => U.label ⟨x.1, by
                    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.2
                    rw [← hi]
                    exact Finset.orderEmbOfFin_mem U.points rfl _⟩⟩,
                  by
                    calc ((Classical.choose hex).1.1.val.image _).card
                      _ ≤ (Classical.choose hex).1.1.val.card := Finset.card_image_le
                      _ ≤ k := (Classical.choose hex).1.1.2⟩ :
                  {T' : Sample X // T'.points.card ≤ k}) = ⟨T, hTcard⟩ := by
              apply Subtype.ext
              apply sample_ext hTrec_pts
              intro x hx1 hx2
              obtain ⟨t, ht, htx⟩ := Finset.mem_image.mp hx1
              have hsub : (⟨x, by
                obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx1
                rw [← hi]
                exact Finset.orderEmbOfFin_mem U.points rfl _⟩ : U.points) =
                ⟨U.points.orderEmbOfFin rfl (t.cast hUcard.symm),
                  Finset.orderEmbOfFin_mem U.points rfl _⟩ := Subtype.ext htx.symm
              change U.label _ = T.label ⟨x, hx2⟩
              rw [hsub, hv_eq]
              have htI : t ∈ Iset := by simpa [hinp_eq, inp, I] using ht
              have hwt : w t = ys (f t) := (hf_label t).symm
              have hft : f t = e0 t := by simp [f, htI]
              change w t = T.label ⟨x, hx2⟩
              rw [hwt, hft]
              have hx_eq : pts (e0 t) = x := by
                have := hu_eq (t.cast hUcard.symm)
                rw [htx] at this
                simpa [uEmb, hft] using this.symm
              rw [hTlab ⟨x, hx2⟩]
              exact congrArg S.label (Subtype.ext hx_eq)
            rw [hTrec_eq, hinp_eq]
          rw [hdec_eq]
          exact hTcons

end CodecWithOrder

/-- Proposition 1 (arbitrary domain): if a concept class `C` admits a `(k, b)` unordered
labeled sample compression scheme and an injective non-alternating Hall table of block
length `n ≥ 2` exists, then `C` admits a `(2n - 2, 0)` zero-side-bits scheme. -/
theorem run_pairing_codec {X : Type*} {C : Set (X → Bool)} {k b n : ℕ} (hn : 2 ≤ n)
    (τ : TableInput n k b → {w : Word n // ¬ Alternating w})
    (hτ_inj : Function.Injective τ) (hτ_ext : ∀ u, Extends u (τ u).val)
    (hcomp : AdmitsCompression C k b) :
    AdmitsCompression C (2 * n - 2) 0 := by
  classical
  let _ : LinearOrder X := linearOrderOfSTO WellOrderingRel
  exact run_pairing_codec_linearOrder hn τ hτ_inj hτ_ext hcomp

/-- Proposition 1 combined with Lemma 1: whenever `n ≥ 2`, `k ≤ n - 2`, and `hallLoad k b n ≤ 1`,
any `(k, b)` scheme converts into a `(2n - 2, 0)` zero-side-bits scheme. -/
theorem run_pairing_codec_of_hallLoad {X : Type*} {C : Set (X → Bool)} {k b n : ℕ}
    (hn : 2 ≤ n) (hk : k ≤ n - 2) (hload : hallLoad k b n ≤ 1)
    (hcomp : AdmitsCompression C k b) :
    AdmitsCompression C (2 * n - 2) 0 := by
  obtain ⟨τ, hτ_inj, hτ_ext⟩ := nonalternating_hall_tables hn hk hload
  exact run_pairing_codec hn τ hτ_inj hτ_ext hcomp

end InfoTheory.PaperProofs.SampleCompressionSideBits
