module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.ReleasedSuffix
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi

/-! Coordinates for the released-suffix decoder. The full transform input
is a function I → ZMod 2, with information set A. Causal frozen values may
be arbitrary functions of the preceding information bits. -/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix
open MeasureTheory
open scoped Classical

variable {I : Type*} [LinearOrder I] (A : Set I)

abbrev Info := A → ZMod 2
abbrev Future (i : I) := {j : I // j ∉ A ∧ i < j} → ZMod 2

structure Code where
  rule : I → Info A → ZMod 2
  causal : ∀ j c c', (∀ k : A, k.val < j → c k = c' k) → rule j c = rule j c'

variable {A}
namespace Code
variable (d : Code A)

def fill (c : Info A) (j : I) := if h : j ∈ A then c ⟨j,h⟩ else d.rule j c

def read (u : I → ZMod 2) (j : A) := u j.val

theorem read_fill (c : Info A) : read (d.fill c) = c := by
  funext j
  simp [read, fill, j.property]

theorem fill_injective : Function.Injective d.fill :=
  Function.LeftInverse.injective (show Function.LeftInverse read d.fill from d.read_fill)

def lift (i : I) (r : Future A i) (j : I) :=
  if h : j ∉ A ∧ i < j then r ⟨j,h⟩ else 0

theorem lift_zero (i : I) : lift i (0 : Future A i) = 0 := by
  funext j
  simp [lift]

theorem lift_add (i : I) (r t : Future A i) : lift i (r+t) = lift i r + lift i t := by
  funext j
  by_cases h : j ∉ A ∧ i < j <;> simp [lift, h]

def released (i : I) (c : Info A) (r : Future A i) := d.fill c + lift i r

theorem released_prefix (i : I) (c : Info A) (r : Future A i) (j : I) (h : j ≤ i) :
    d.released i c r j = d.fill c j := by
  simp [released, lift, not_lt.mpr h]

theorem released_info (i : I) (c : Info A) (r : Future A i) :
    read (d.released i c r) = c := by
  funext j
  simp [read, released, fill, lift, j.property]

def residual (i : I) (u : I → ZMod 2) : Future A i :=
  fun j => u j.val - d.fill (read u) j.val

theorem residual_released (i : I) (c : Info A) (r : Future A i) :
    d.residual i (d.released i c r) = r := by
  funext j
  simp only [residual, d.released_info]
  simp [released, lift, j.property]

def same (i : I) (c c' : Info A) : Prop := ∀ j : A, j.val ≤ i → c j = c' j

def extendsPrefix (i : I) (c : Info A) (u : I → ZMod 2) : Prop :=
  ∀ j ≤ i, u j = d.fill c j

theorem same_fill (i : I) (c c' : Info A) (h : same i c c') (j : I) (hj : j ≤ i) :
    d.fill c j = d.fill c' j := by
  by_cases ha : j ∈ A
  · simp [fill, ha, h ⟨j,ha⟩ hj]
  simp only [fill, dite_eq_right ha]
  exact d.causal j c c' (fun k hk => h k (hk.le.trans hj))

theorem same_read (i : I) (c : Info A) (u : I → ZMod 2) (h : d.extendsPrefix i c u) :
    same i (read u) c := by
  intro j hj
  simpa [read, fill, j.property] using h j.val hj

theorem released_residual (i : I) (c : Info A) (u : I → ZMod 2) (h : d.extendsPrefix i c u) :
    d.released i (read u) (d.residual i u) = u := by
  funext j
  by_cases hj : j ≤ i
  · rw [d.released_prefix _ _ _ _ hj, d.same_fill i _ _ (d.same_read i c u h) _ hj, h j hj]
  have hgt := lt_of_not_ge hj
  by_cases ha : j ∈ A
  · simp [released, fill, lift, ha, read]
  simp [released, lift, ha, hgt, residual]

/-- No probabilistic assumption is required for this bijection: a compatible
prefix leaves the future syndrome vector completely unrestricted. -/
def suffixEquiv (i : I) (c : Info A) :
    ({b : Info A // same i b c} × Future A i) ≃
      {u : I → ZMod 2 // d.extendsPrefix i c u} where
  toFun p := ⟨d.released i p.1.val p.2, fun j hj =>
    (d.released_prefix _ _ _ _ hj).trans (d.same_fill i _ _ p.1.property j hj)⟩
  invFun u := (⟨read u.val, d.same_read i c u.val u.property⟩, d.residual i u.val)
  left_inv p := by
    apply Prod.ext
    · exact Subtype.ext (d.released_info _ _ _)
    · exact d.residual_released _ _ _
  right_inv u := Subtype.ext (d.released_residual i c u.val u.property)

variable [Fintype I]

theorem sc_sum (i : I) (c : Info A) (w : (I → ZMod 2) → ℝ) :
    (∑ u : {u : I → ZMod 2 // d.extendsPrefix i c u}, w u.val) =
    ∑ b : {b : Info A // same i b c}, ∑ r : Future A i, w (d.released i b.val r) := by
  rw [← Equiv.sum_comp (d.suffixEquiv i c), Fintype.sum_prod_type]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A channel action on the entire transform input. For a polar encoder this
is the BMS output flip by the encoded vector. The reference measure and
likelihood can use any common positive scaling. -/
structure WordChannel (μ : Measure Ω) (I : Type*) where
  shift : (I → ZMod 2) → Ω ≃ᵐ Ω
  preserve : ∀ u, MeasurePreserving (shift u) μ μ
  zero : ∀ y, shift 0 y = y
  add : ∀ u v y, shift u (shift v y) = shift (u + v) y
  density : (I → ZMod 2) → Ω → ℝ
  covariant : ∀ u v y, density u (shift v y) = density (u + v) y
  nonneg : ∀ u y, 0 ≤ density u y
  integrable : ∀ u, Integrable (density u) μ

variable (W : WordChannel μ I)

def translations (A : Set I) (W : WordChannel μ I) : Translation μ (Future A) where
  shift i r := W.shift (lift i r)
  preserve _ _ := W.preserve _
  zero i y := by rw [lift_zero]; exact W.zero y
  act i r t y := by rw [W.add, lift_add]

def fiber (i : I) (c : Info A) := Finset.univ.filter fun b => same i b c

def score (i : I) (y : Ω) (c : Info A) :=
  ∑ u : {u : I → ZMod 2 // d.extendsPrefix i c u}, W.density u.val y

theorem card_future (i : I) :
    Fintype.card (Future A i) = 2 ^ Fintype.card {j : I // j ∉ A ∧ i < j} := by
  unfold Future
  rw [Fintype.card_fun, ZMod.card]

theorem discounted (i : I) (y : Ω) (c : Info A) :
    scores (translations A W) (fun b => W.density (d.fill b)) fiber i y c =
      d.score W i y c / 2 ^ Fintype.card {j : I // j ∉ A ∧ i < j} := by
  unfold scores fiber Translation.avg score
  rw [← Finset.sum_div, Finset.sum_subtype (p := fun b => same i b c) (F := inferInstance) _ (fun b => by simp) _, card_future,
    Nat.cast_pow, Nat.cast_ofNat, d.sc_sum i c (fun u => W.density u y)]
  simp only [translations, W.covariant, released]

/-- A later syndrome is also a permissible earlier syndrome. Between
the two depths its coordinates are zero. -/
def extend {j i : I} (_hji : j ≤ i) (r : Future A i) : Future A j :=
  fun k => lift i r k.val

omit [Fintype I] in
theorem lift_extend {j i : I} (hji : j ≤ i) (r : Future A i) :
    lift j (extend hji r) = lift i r := by
  funext k
  by_cases h : k ∉ A ∧ j < k
  · simp [lift, extend, h]
  have h' : ¬ (k ∉ A ∧ i < k) := fun e => h ⟨e.1,hji.trans_lt e.2⟩
  simp [lift, h, h']

theorem history {j i : I} (hji : j ≤ i) (r : Future A i) (y : Ω) :
    d.score W j (W.shift (lift i r) y) = d.score W j y := by
  funext b
  apply (div_left_inj₀ (show (2:ℝ)^Fintype.card {k : I // k ∉ A ∧ j < k} ≠ 0 by positivity)).mp
  rw [← d.discounted, ← d.discounted, ← lift_extend hji]
  change scores (translations A W) _ fiber j ((translations A W).shift j (extend hji r) y) b = _
  simp only [scores, Translation.avg_shift]

structure Selection (d : Code A) (W : WordChannel μ I) where
  cut : I → Info A → Set Ω
  measurable : ∀ i c, MeasurableSet (cut i c)
  deterministic : ∀ i c y z, (∀ j ≤ i, d.score W j y = d.score W j z) →
    (y ∈ cut i c ↔ z ∈ cut i c)
  disjoint : ∀ i j c y, y ∈ cut i c → y ∈ cut j c → i = j
  winner : Ω → Info A
  selected : ∀ c, MeasurableSet {y | winner y = c}
  kept : ∀ y i, y ∉ cut i (winner y)
  prefixCut : ∀ i c b y, same i b c → y ∈ cut i c → y ∈ cut i b

def decoder (s : Selection d W) : Decoder μ (Info A) (Future A) where
  G := translations A W
  w c := W.density (d.fill c)
  wi c := W.integrable (d.fill c)
  wn c := W.nonneg (d.fill c)
  cut := s.cut
  measurable := s.measurable
  cut_shift i c r y := s.deterministic i c _ y (fun _ hj => d.history W hj r y)
  disjoint := s.disjoint
  winner := s.winner
  selected := s.selected
  kept := s.kept

/-- Summing one discounted SC term per discarded prefix counts each
discarded word exactly once. A representative is any complete information
assignment extending that prefix. -/
theorem pruned_sum (s : Selection d W) (i : I) (y : Ω) (P : Finset (Info A))
    (cover : ∀ c, y ∈ s.cut i c ↔ ∃ b ∈ P, same i c b)
    (sep : ∀ c, ∀ b ∈ P, ∀ t ∈ P, same i c b → same i c t → b = t) :
    (∑ b ∈ P, d.score W i y b / 2 ^ Fintype.card {j : I // j ∉ A ∧ i < j}) =
      (d.decoder W s).released i y := by
  simp_rw [← d.discounted W, scores, fiber, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Decoder.released, decoder]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : y ∈ s.cut i c
  · obtain ⟨b, hb, hcb⟩ := (cover c).mp h
    rw [Finset.sum_eq_single_of_mem b hb, ite_eq_left hcb, Set.indicator_of_mem h]
    intro t ht ht'
    exact ite_eq_right (fun hct => ht' (sep c t ht b hb hct hcb))
  rw [Set.indicator_of_notMem h]
  exact Finset.sum_eq_zero fun t ht => ite_eq_right (fun hct => h ((cover c).mpr ⟨t, ht, hct⟩))

theorem prune_symmetry (s : Selection d W) (i : I) :
    (∫ y, (d.decoder W s).released i y ∂μ) = ∫ y, (d.decoder W s).loss i y ∂μ :=
  (d.decoder W s).symmetry i

end Code
end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix
