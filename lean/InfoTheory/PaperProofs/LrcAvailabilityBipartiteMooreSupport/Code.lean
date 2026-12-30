import Mathlib

/-! Linear codes with all-symbol locality and availability: definitions and basic facts. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The set of nonzero coordinates of a vector. -/
noncomputable def supp (x : ι → F) : Finset ι :=
  open scoped Classical in univ.filter (fun i => x i ≠ 0)

@[simp] theorem mem_supp (x : ι → F) (i : ι) : i ∈ supp x ↔ x i ≠ 0 := by
  classical simp [supp]

theorem notMem_supp (x : ι → F) (i : ι) : i ∉ supp x ↔ x i = 0 := by simp

theorem supp_smul (a : F) (ha : a ≠ 0) (x : ι → F) : supp (a • x) = supp x := by
  ext i; simp [ha]

theorem supp_eq_empty (x : ι → F) : supp x = ∅ ↔ x = 0 := by
  constructor
  · intro h; funext i
    by_contra hi
    have : i ∈ supp x := by simpa using hi
    simp [h] at this
  · rintro rfl; ext i; simp

/-- The dual code. -/
def dualCode (C : Submodule F (ι → F)) : Submodule F (ι → F) where
  carrier := {h | ∀ c ∈ C, ∑ i, h i * c i = 0}
  add_mem' := by
    intro a b ha hb c hc
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [ha c hc, hb c hc, add_zero]
  zero_mem' := by intro c _; simp
  smul_mem' := by
    intro a h hh c hc
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [hh c hc, mul_zero]

theorem mem_dualCode {C : Submodule F (ι → F)} {h : ι → F} :
    h ∈ dualCode C ↔ ∀ c ∈ C, ∑ i, h i * c i = 0 := Iff.rfl

theorem dualCode_anti {C D : Submodule F (ι → F)} (h : C ≤ D) : dualCode D ≤ dualCode C :=
  fun _ hx c hc => hx c (h hc)

/-- `C` and its dual have complementary dimensions. -/
theorem finrank_add_finrank_dualCode (C : Submodule F (ι → F)) :
    finrank F C + finrank F (dualCode C) = Fintype.card ι := by
  classical
  have e : (dualCode C).map (dotProductEquiv F ι).toLinearMap = C.dualAnnihilator := by
    ext g
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · rintro ⟨h, hh, rfl⟩ c hc
      exact hh c hc
    · intro hg
      refine ⟨(dotProductEquiv F ι).symm g, ?_, (dotProductEquiv F ι).apply_symm_apply g⟩
      intro c hc
      have h1 : (dotProductEquiv F ι) ((dotProductEquiv F ι).symm g) c = 0 := by
        rw [LinearEquiv.apply_symm_apply]; exact hg c hc
      exact h1
  have h1 : finrank F (dualCode C) = finrank F C.dualAnnihilator := by
    rw [← e]
    exact (LinearEquiv.finrank_map_eq (dotProductEquiv F ι) (dualCode C)).symm
  rw [h1, Subspace.finrank_add_finrank_dualAnnihilator_eq, Module.finrank_pi]

/-- Coordinate `i` is recoverable from the set `R`: `i ∉ R`, and one fixed linear combination
of the coordinates in `R` gives coordinate `i` of every codeword. -/
def Recoverable (C : Submodule F (ι → F)) (i : ι) (R : Finset ι) : Prop :=
  i ∉ R ∧ ∃ a : ι → F, ∀ c ∈ C, c i = ∑ j ∈ R, a j * c j

/-- All-symbol locality `r` and availability `t`: every coordinate has `t` pairwise disjoint
repair sets of size at most `r`. -/
def HasAvailability (C : Submodule F (ι → F)) (r t : ℕ) : Prop :=
  ∀ i, ∃ R : Fin t → Finset ι, (∀ s, (R s).card ≤ r ∧ Recoverable C i (R s)) ∧
    ∀ s s', s ≠ s' → Disjoint (R s) (R s')

/-- Minimum Hamming distance of a linear code: least weight of a nonzero codeword. -/
noncomputable def minDist (C : Submodule F (ι → F)) : ℕ :=
  sInf {w | ∃ c ∈ C, c ≠ 0 ∧ (supp c).card = w}

theorem minDist_le {C : Submodule F (ι → F)} {c : ι → F} (hc : c ∈ C) (h0 : c ≠ 0) :
    minDist C ≤ (supp c).card := Nat.sInf_le ⟨c, hc, h0, rfl⟩

theorem exists_minDist {C : Submodule F (ι → F)} (hC : 0 < finrank F C) :
    ∃ c ∈ C, c ≠ 0 ∧ (supp c).card = minDist C := by
  have : C ≠ ⊥ := by rintro rfl; simp at hC
  obtain ⟨c, hc, h0⟩ := C.exists_mem_ne_zero_of_ne_bot this
  exact Nat.sInf_mem (s := {w | ∃ c ∈ C, c ≠ 0 ∧ (supp c).card = w}) ⟨_, c, hc, h0, rfl⟩

theorem le_minDist {C : Submodule F (ι → F)} (hC : 0 < finrank F C) {d : ℕ}
    (h : ∀ c ∈ C, c ≠ 0 → d ≤ (supp c).card) : d ≤ minDist C := by
  obtain ⟨c, hc, h0, he⟩ := exists_minDist hC
  exact he ▸ h c hc h0

/-- A coordinate determined by the coordinates in `R` is recoverable from `R`. -/
theorem recoverable_of_determined {C : Submodule F (ι → F)} {i : ι} {R : Finset ι} (hi : i ∉ R)
    (h : ∀ c ∈ C, (∀ j ∈ R, c j = 0) → c i = 0) : Recoverable C i R := by
  classical
  refine ⟨hi, ?_⟩
  let f : R → (C →ₗ[F] F) := fun j => (LinearMap.proj (j : ι)).comp C.subtype
  let g : C →ₗ[F] F := (LinearMap.proj i).comp C.subtype
  have hk : ⨅ j, LinearMap.ker (f j) ≤ LinearMap.ker g := by
    intro c hc
    rw [LinearMap.mem_ker]
    refine h c c.2 fun j hj => ?_
    have := (Submodule.mem_iInf _).mp hc ⟨j, hj⟩
    simpa [f] using this
  have hs := mem_span_of_iInf_ker_le_ker hk
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hs
  refine ⟨fun j => if hj : j ∈ R then a ⟨j, hj⟩ else 0, fun c hc => ?_⟩
  have := congrArg (fun l => l ⟨c, hc⟩) ha
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at this
  change ∑ d : R, a d * c d = c i at this
  rw [← this, ← Finset.sum_coe_sort R]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- A dual vector through `i` makes `i` recoverable from the rest of its support. -/
theorem recoverable_of_dual [DecidableEq ι] {C : Submodule F (ι → F)} {h : ι → F}
    (hh : h ∈ dualCode C) {i : ι} (hi : h i ≠ 0) {R : Finset ι} (hR : (supp h).erase i ⊆ R)
    (hiR : i ∉ R) : Recoverable C i R := by
  refine recoverable_of_determined hiR fun c hc hz => ?_
  have := hh c hc
  rw [Finset.sum_eq_single i] at this
  · exact (mul_eq_zero.mp this).resolve_left hi
  · intro j _ hj
    by_cases hs : h j = 0
    · simp [hs]
    · rw [hz j (hR (by simp [hj, hs])), mul_zero]
  · simp

/-- A repair set yields a dual vector supported on `{i} ∪ R` with `i` in its support. -/
theorem exists_dual_of_recoverable [DecidableEq ι] {C : Submodule F (ι → F)} {i : ι}
    {R : Finset ι} (h : Recoverable C i R) :
    ∃ h ∈ dualCode C, h i ≠ 0 ∧ supp h ⊆ insert i R := by
  obtain ⟨hi, a, ha⟩ := h
  refine ⟨fun j => if j = i then 1 else if j ∈ R then - a j else 0, ?_, by simp, ?_⟩
  · intro c hc
    have e : ∀ j, (if j = i then (1 : F) else if j ∈ R then - a j else 0) * c j
        = (if j = i then c j else 0) + (if j ∈ R then - (a j * c j) else 0) := by
      intro j
      by_cases hj : j = i
      · subst hj; simp [hi]
      · by_cases hR : j ∈ R <;> simp [hj, hR]
    simp only [e, Finset.sum_add_distrib]
    simp [ha c hc]
  · intro j hj
    simp only [mem_supp] at hj
    by_cases h1 : j = i
    · simp [h1]
    · by_cases h2 : j ∈ R
      · simp [h2]
      · simp [h1, h2] at hj

theorem HasAvailability.mono {C D : Submodule F (ι → F)} {r t : ℕ} (hD : HasAvailability D r t)
    (h : C ≤ D) : HasAvailability C r t := by
  intro i
  obtain ⟨R, hR, hd⟩ := hD i
  exact ⟨R, fun s => ⟨(hR s).1, (hR s).2.1, (hR s).2.2.imp fun a ha c hc => ha c (h hc)⟩, hd⟩

/-- The set of minimum distances of `(n, k, r, t)_q` linear codes over all finite fields. -/
def distSet (n k r t : ℕ) : Set ℕ :=
  {d | ∃ (F : Type) (_ : Field F) (_ : Finite F) (C : Submodule F (Fin n → F)),
    finrank F C = k ∧ HasAvailability C r t ∧ minDist C = d}

/-- The large-field optimal minimum distance `d_max(n, k, r, t)`. -/
noncomputable def dMax (n k r t : ℕ) : ℕ := sSup (distSet n k r t)

/-- The set of dimensions of `(n, k, r, t)_q` linear codes over all finite fields. -/
def dimSet (n r t : ℕ) : Set ℕ :=
  {k | ∃ (F : Type) (_ : Field F) (_ : Finite F) (C : Submodule F (Fin n → F)),
    finrank F C = k ∧ HasAvailability C r t}

/-- The largest dimension `k_max(n, r, t)`. -/
noncomputable def kMax (n r t : ℕ) : ℕ := sSup (dimSet n r t)

/-- Relabelling coordinates along a bijection. -/
def relabel {κ : Type*} (e : κ ≃ ι) (C : Submodule F (ι → F)) : Submodule F (κ → F) :=
  C.map (LinearEquiv.funCongrLeft F F e).toLinearMap

theorem mem_relabel {κ : Type*} (e : κ ≃ ι) {C : Submodule F (ι → F)} {x : κ → F} :
    x ∈ relabel e C ↔ (fun i => x (e.symm i)) ∈ C := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    have : (fun i => (LinearEquiv.funCongrLeft F F e).toLinearMap c (e.symm i)) = c := by
      funext i; simp [LinearEquiv.funCongrLeft, LinearMap.funLeft]
    rw [this]; exact hc
  · intro h
    refine ⟨_, h, ?_⟩
    funext i; simp [LinearEquiv.funCongrLeft, LinearMap.funLeft]

theorem finrank_relabel {κ : Type*} (e : κ ≃ ι) (C : Submodule F (ι → F)) :
    finrank F (relabel e C) = finrank F C :=
  LinearEquiv.finrank_map_eq (LinearEquiv.funCongrLeft F F e) C

theorem HasAvailability.relabel {κ : Type*} [Fintype κ] (e : κ ≃ ι)
    {C : Submodule F (ι → F)} {r t : ℕ}
    (h : HasAvailability C r t) : HasAvailability (relabel e C) r t := by
  classical
  intro i
  obtain ⟨R, hR, hd⟩ := h (e i)
  refine ⟨fun s => (R s).map e.symm.toEmbedding, fun s => ⟨by simpa using (hR s).1, ?_⟩, ?_⟩
  · obtain ⟨hi, a, ha⟩ := (hR s).2
    refine ⟨by simpa [Finset.mem_map_equiv] using hi, fun j => a (e j), fun c hc => ?_⟩
    have := ha _ ((mem_relabel e).mp hc)
    simpa using this
  · intro s s' hs
    exact (Finset.disjoint_map _).mpr (hd s s' hs)

theorem card_supp_relabel {κ : Type*} [Fintype κ] (e : κ ≃ ι) (x : κ → F) :
    (supp (fun i => x (e.symm i))).card = (supp x).card := by
  classical
  have : supp (fun i => x (e.symm i)) = (supp x).map e.toEmbedding := by
    ext i; simp [Finset.mem_map_equiv]
  rw [this, Finset.card_map]

theorem minDist_relabel {κ : Type*} [Fintype κ] (e : κ ≃ ι) (C : Submodule F (ι → F)) :
    minDist (relabel e C) = minDist C := by
  unfold minDist
  congr 1
  ext w
  constructor
  · rintro ⟨c, hc, h0, rfl⟩
    refine ⟨_, (mem_relabel e).mp hc, ?_, card_supp_relabel e c⟩
    intro h; apply h0; funext i; simpa using congrFun h (e i)
  · rintro ⟨c, hc, h0, rfl⟩
    refine ⟨fun i => c (e i), (mem_relabel e).mpr (by simpa using hc), ?_, ?_⟩
    · intro h; apply h0; funext i; simpa using congrFun h (e.symm i)
    · rw [← card_supp_relabel e]; simp

theorem mem_distSet {F : Type} [Field F] [Finite F] {ι : Type*} [Fintype ι] {n k r t d : ℕ}
    (hn : Fintype.card ι = n) (C : Submodule F (ι → F)) (hk : finrank F C = k)
    (hC : HasAvailability C r t) (hd : minDist C = d) : d ∈ distSet n k r t := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨F, _, ‹_›, relabel e C, by rw [finrank_relabel, hk], hC.relabel e,
    by rw [minDist_relabel, hd]⟩

theorem mem_dimSet {F : Type} [Field F] [Finite F] {ι : Type*} [Fintype ι] {n k r t : ℕ}
    (hn : Fintype.card ι = n) (C : Submodule F (ι → F)) (hk : finrank F C = k)
    (hC : HasAvailability C r t) : k ∈ dimSet n r t := by
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hn).symm
  exact ⟨F, _, ‹_›, relabel e C, by rw [finrank_relabel, hk], hC.relabel e⟩

/-- A subspace whose vectors are determined by their values on `U` has dimension at most `|U|`. -/
theorem finrank_le_card_of_determined (D : Submodule F (ι → F)) (U : Finset ι)
    (h : ∀ c ∈ D, (∀ i ∈ U, c i = 0) → c = 0) : finrank F D ≤ U.card := by
  classical
  let f : D →ₗ[F] (U → F) := LinearMap.pi fun i => (LinearMap.proj (i : ι)).comp D.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact Subtype.ext (h c c.2 fun i hi => congrFun hc ⟨i, hi⟩)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- A nonzero subspace supported on `S` has a nonzero vector of weight at most
`|S| - dim + 1` (Singleton bound). -/
theorem exists_low_weight (D : Submodule F (ι → F)) (S : Finset ι)
    (hS : ∀ c ∈ D, supp c ⊆ S) (hD : 0 < finrank F D) :
    ∃ c ∈ D, c ≠ 0 ∧ (supp c).card + finrank F D ≤ S.card + 1 := by
  classical
  have hle : finrank F D ≤ S.card := finrank_le_card_of_determined D S fun c hc hz => by
    rw [← supp_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact (mem_supp c i).mp hi (hz i (hS c hc hi))
  obtain ⟨U, hU, hUc⟩ := Finset.exists_subset_card_eq (show finrank F D - 1 ≤ S.card by omega)
  have : ¬ ∀ c ∈ D, (∀ i ∈ U, c i = 0) → c = 0 := fun h => by
    have := finrank_le_card_of_determined D U h; omega
  push Not at this
  obtain ⟨c, hc, hz, h0⟩ := this
  refine ⟨c, hc, h0, ?_⟩
  have hsub : supp c ⊆ S \ U := fun i hi => by
    rw [Finset.mem_sdiff]
    exact ⟨hS c hc hi, fun hiU => (mem_supp c i).mp hi (hz i hiU)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hU] at this
  omega

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
