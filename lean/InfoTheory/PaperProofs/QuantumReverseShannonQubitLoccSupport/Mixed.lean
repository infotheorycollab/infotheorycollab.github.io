import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Entropy

/-!
# Pure and mixed resource costs
-/

open scoped BigOperators Matrix ComplexOrder Kronecker
open Filter Topology

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

section
variable {D : Type} [Fintype D] [DecidableEq D]

/-- **Theorem 1, part 2.** The exact one-use pure-resource cost is `h₂(t(N))`, and it is attained
by a two-qubit state and a one-way protocol. -/
theorem pureCost_eq (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    pureCost N = binaryEntropy (chanTail N) := by
  have ht0 := chanTail_nonneg N
  have ht2 := chanTail_le_half hD N
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
      stdRes (chanTail N), hs_stdRes ht0 (by linarith), ?_, (vN_stdRes ht0 (by linarith)).symm⟩
    exact ((one_shot_tfae hD N _ (hs_stdRes ht0 (by linarith))).out 4 2).1
      (lamMax_stdRes ht0 ht2)
  · rintro r ⟨A₀, B₀, _, _, _, _, Φ, hΦ, hP, rfl⟩
    exact h2_le_vN hΦ ht0 ht2 (((one_shot_tfae hD N Φ hΦ).out 2 4).1 hP)

/-- The two-qubit resource `√(1-t)|00⟩ + √t|11⟩` simulates `N` by a one-way protocol. -/
theorem stdRes_simulates (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    ∃ P : Locc Unit D (Fin 2 × Fin 2) (Fin 2), P.OneWay ∧
      Simulates P (proj (stdRes (chanTail N))) N := by
  have ht0 := chanTail_nonneg N
  have ht2 := chanTail_le_half hD N
  exact ((one_shot_tfae hD N _ (hs_stdRes ht0 (by linarith))).out 4 1).1 (lamMax_stdRes ht0 ht2)

/-! ### Convex decompositions of a channel -/

/-- `N = ∑ p_k C_k` as a convex combination of channels. -/
structure IsMix (N : Chan (Fin 2) D) {m : ℕ} (p : Fin m → ℝ) (C : Fin m → Chan (Fin 2) D) :
    Prop where
  nonneg : ∀ k, 0 ≤ p k
  sum_one : ∑ k, p k = 1
  eq : N.choi = ∑ k, (p k : ℂ) • (C k).choi

/-- The lower convex envelope of `P = h₂ ∘ t` at `N`. -/
noncomputable def envelope (N : Chan (Fin 2) D) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (C : Fin m → Chan (Fin 2) D), IsMix N p C ∧
    r = ∑ k, p k * binaryEntropy (chanTail (C k))}

theorem h2t_nonneg (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    0 ≤ binaryEntropy (chanTail N) :=
  Known.binaryEntropy_nonneg (chanTail_nonneg N) (by linarith [chanTail_le_half hD N])

theorem envelope_bddBelow (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    BddBelow {r : ℝ | ∃ (m : ℕ) (p : Fin m → ℝ) (C : Fin m → Chan (Fin 2) D), IsMix N p C ∧
      r = ∑ k, p k * binaryEntropy (chanTail (C k))} := by
  refine ⟨0, ?_⟩
  rintro r ⟨m, p, C, h, rfl⟩
  exact Finset.sum_nonneg fun k _ => mul_nonneg (h.nonneg k) (h2t_nonneg hD _)

theorem trivial_mix (N : Chan (Fin 2) D) : IsMix N (fun _ : Fin 1 => 1) fun _ => N :=
  ⟨fun _ => zero_le_one, by simp, by simp⟩

theorem envelope_le (hD : 2 ≤ Fintype.card D) {N : Chan (Fin 2) D} {m : ℕ} {p : Fin m → ℝ}
    {C : Fin m → Chan (Fin 2) D} (h : IsMix N p C) :
    envelope N ≤ ∑ k, p k * binaryEntropy (chanTail (C k)) :=
  csInf_le (envelope_bddBelow hD N) ⟨m, p, C, h, rfl⟩

/-- The channel of a complete framed family. -/
def frameChan {m : ℕ} (w : Frames D m) : Chan (Fin 2) D where
  κ := Fin m
  K := fun i => op (w.1 i)
  tp := by
    rw [Finset.sum_congr rfl fun i _ => op_gram (w.2.1 i), Finset.sum_add_distrib]
    exact w.2.2

theorem frameChan_choi {m : ℕ} (w : Frames D m) :
    (frameChan w).choi = ∑ i, proj (op (w.1 i))ᵀ := (frameChan w).choi_eq

theorem continuous_frameChan (m : ℕ) : Continuous (frameChan : Frames D m → Chan (Fin 2) D) := by
  rw [continuous_induced_rng]
  refine ((continuous_frames_choi (D := D) m).comp continuous_subtype_val).congr fun w => ?_
  exact (frameChan_choi w).symm

theorem exists_frameChan (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    ∃ w : Frames D (len D), (frameChan w).choi = N.choi := by
  obtain ⟨w, hw, hc, -⟩ := exists_optimal_frames hD N
  exact ⟨⟨w, hw⟩, by rw [frameChan_choi, hc]⟩

noncomputable instance framesTop (m : ℕ) : TopologicalSpace (Frames D m) :=
  instTopologicalSpaceSubtype

instance (m : ℕ) : CompactSpace (Frames D m) := isCompact_iff_compactSpace.1 (isCompact_frames m)

noncomputable instance framesPiTop (n m : ℕ) : TopologicalSpace (Fin n → Frames D m) :=
  Pi.topologicalSpace

instance (n m : ℕ) : CompactSpace (Fin n → Frames D m) := Pi.compactSpace

/-- Uniform length of optimal convex decompositions. -/
noncomputable def mixLen (D : Type) [Fintype D] : ℕ :=
  Module.finrank ℝ (Matrix (Fin 2 × D) (Fin 2 × D) ℂ × ℝ) + 1

/-- The compact space of decompositions of uniform length. -/
abbrev Mixes (D : Type) [Fintype D] : Type :=
  stdSimplex ℝ (Fin (mixLen D)) × (Fin (mixLen D) → Frames D (len D))

/-- The mixture of a decomposition. -/
noncomputable def mixChoi (x : Mixes D) : Matrix (Fin 2 × D) (Fin 2 × D) ℂ :=
  ∑ k, (x.1.1 k : ℂ) • (frameChan (x.2 k)).choi

/-- The average pure cost of a decomposition. -/
noncomputable def mixVal (x : Mixes D) : ℝ :=
  ∑ k, x.1.1 k * binaryEntropy (chanTail (frameChan (x.2 k)))

theorem Mixes.isMix {x : Mixes D} {N : Chan (Fin 2) D} (h : mixChoi x = N.choi) :
    IsMix N x.1.1 fun k => frameChan (x.2 k) :=
  ⟨x.1.2.1, x.1.2.2, h.symm⟩

theorem continuous_mixChoi : Continuous (mixChoi : Mixes D → _) := by
  refine continuous_finsetSum _ fun k _ => ?_
  refine Continuous.smul (Complex.continuous_ofReal.comp ?_)
    (continuous_choi.comp ((continuous_frameChan _).comp ((continuous_apply k).comp continuous_snd)))
  exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)

theorem continuous_h2t (hD : 2 ≤ Fintype.card D) :
    Continuous fun N : Chan (Fin 2) D => binaryEntropy (chanTail N) :=
  h2_continuousOn.comp_continuous (continuous_chanTail hD) fun N =>
    ⟨chanTail_nonneg N, by linarith [chanTail_le_half hD N]⟩

theorem continuous_mixVal (hD : 2 ≤ Fintype.card D) : Continuous (mixVal : Mixes D → ℝ) := by
  refine continuous_finsetSum _ fun k _ => Continuous.mul ?_ ?_
  · exact (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
  · exact (continuous_h2t hD).comp
      ((continuous_frameChan _).comp ((continuous_apply k).comp continuous_snd))

/-- Carathéodory: every decomposition can be replaced by one of uniform length and equal value. -/
theorem exists_mixes (hD : 2 ≤ Fintype.card D) {N : Chan (Fin 2) D} {m : ℕ} {p : Fin m → ℝ}
    {C : Fin m → Chan (Fin 2) D} (h : IsMix N p C) :
    ∃ x : Mixes D, mixChoi x = N.choi ∧
      mixVal x = ∑ k, p k * binaryEntropy (chanTail (C k)) := by
  classical
  let pt : Frames D (len D) → Matrix (Fin 2 × D) (Fin 2 × D) ℂ × ℝ := fun w =>
    ((frameChan w).choi, binaryEntropy (chanTail (frameChan w)))
  choose w hw using fun k => exists_frameChan hD (C k)
  have hpt : ∀ k, pt (w k) = ((C k).choi, binaryEntropy (chanTail (C k))) := fun k => by
    simp only [pt]; rw [chanTail_congr hD (hw k), hw k]
  let y : Matrix (Fin 2 × D) (Fin 2 × D) ℂ × ℝ :=
    (N.choi, ∑ k, p k * binaryEntropy (chanTail (C k)))
  have hy : ∑ k, p k • pt (w k) = y := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      simp only [Prod.smul_fst, hpt, y]
      rw [h.eq]
      exact Finset.sum_congr rfl fun k _ => by ext i j; simp
    · rw [Prod.snd_sum]; simp [hpt, y]
  have hmem : y ∈ convexHull ℝ (Set.range pt) := by
    rw [← hy]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => h.nonneg k) h.sum_one
      fun k _ => subset_convexHull ℝ _ ⟨w k, rfl⟩
  obtain ⟨κ, _, z, c, hr, ha, hc, hc1, hcz⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hcard : Fintype.card κ ≤ mixLen D :=
    ha.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (mixLen D)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcard)
  choose f hf using fun k => hr ⟨k, rfl⟩
  obtain ⟨w₀, -⟩ := exists_frameChan hD N
  let c' : Fin (mixLen D) → ℝ := Function.extend e c 0
  let f' : Fin (mixLen D) → Frames D (len D) := Function.extend e f fun _ => w₀
  have hsum : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (g : Frames D (len D) → E),
      ∑ j, c' j • g (f' j) = ∑ k, c k • g (f k) := fun g => by
    refine (Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) fun i => ?_).symm
    · simp only [c']; rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
    · simp only [c', f']; rw [e.injective.extend_apply, e.injective.extend_apply]
  have hc'1 : ∑ j, c' j = 1 := by
    have := hsum (fun _ => (1 : ℝ))
    simpa [hc1] using this
  have hc'0 : ∀ j, 0 ≤ c' j := fun j => by
    by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      simp only [c']; rw [e.injective.extend_apply]; exact (hc k).le
    · simp only [c']; rw [Function.extend_apply' _ _ _ hj]; rfl
  have hall := hsum pt
  simp only [hf, hcz] at hall
  refine ⟨(⟨c', hc'0, hc'1⟩, f'), ?_, ?_⟩
  · have := congrArg Prod.fst hall
    rw [Prod.fst_sum] at this
    rw [mixChoi]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) this
    ext a b; simp [pt]
  · have := congrArg Prod.snd hall
    rw [Prod.snd_sum] at this
    exact this

/-- The envelope is attained by a finite convex combination. -/
theorem envelope_attained (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    ∃ x : Mixes D, mixChoi x = N.choi ∧ mixVal x = envelope N := by
  have hc : IsCompact {x : Mixes D | mixChoi x = N.choi} :=
    (isClosed_eq continuous_mixChoi continuous_const).isCompact
  obtain ⟨x₁, hx₁, -⟩ := exists_mixes hD (trivial_mix N)
  obtain ⟨x, hx, hmin⟩ := hc.exists_isMinOn ⟨x₁, hx₁⟩ (continuous_mixVal hD).continuousOn
  refine ⟨x, hx, le_antisymm ?_ (envelope_le hD (Mixes.isMix hx))⟩
  refine le_csInf ⟨_, 1, _, _, trivial_mix N, rfl⟩ ?_
  rintro r ⟨m, p, C, h, rfl⟩
  obtain ⟨y, hy, hv⟩ := exists_mixes hD h
  rw [← hv]; exact hmin hy

/-- The envelope is lower semicontinuous. -/
theorem envelope_lsc (hD : 2 ≤ Fintype.card D) :
    LowerSemicontinuous (envelope : Chan (Fin 2) D → ℝ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  have hc : IsClosed (mixChoi '' {x : Mixes D | mixVal x ≤ y}) :=
    ((isClosed_le (continuous_mixVal hD) continuous_const).isCompact.image
      continuous_mixChoi).isClosed
  have : envelope ⁻¹' Set.Iic y =
      Chan.choi ⁻¹' (mixChoi '' {x : Mixes D | mixVal x ≤ y}) := by
    ext N
    constructor
    · intro h
      obtain ⟨x, hx, hv⟩ := envelope_attained hD N
      exact ⟨x, by rw [Set.mem_setOf_eq, hv]; exact h, hx⟩
    · rintro ⟨x, hx, hc⟩
      exact (envelope_le hD (Mixes.isMix hc)).trans hx
  rw [this]
  exact hc.preimage continuous_choi

/-! ### Mixed resources -/

section mixres
variable {A A₀ B₀ : Type} [Fintype A] [DecidableEq A] [Fintype A₀] [DecidableEq A₀]
  [Fintype B₀] [DecidableEq B₀]

theorem app_mix (P : Locc Unit D (A × A₀) B₀) {m : ℕ} (c : Fin m → ℂ)
    (φ : Fin m → Matrix A₀ B₀ ℂ) (σ : Matrix A A ℂ) (d d' : D) :
    P.app (withResource σ (∑ k, c k • proj (φ k))) ((), d) ((), d') =
      ∑ k, c k * (∑ l, P.eff (φ k) l * σ * (P.eff (φ k) l)ᴴ) d d' := by
  have h1 : withResource σ (∑ k, c k • proj (φ k)) = ∑ k, c k • withResource σ (proj (φ k)) := by
    ext p q
    simp only [withResource, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : P.app (∑ k, c k • withResource σ (proj (φ k))) =
      ∑ k, c k • P.app (withResource σ (proj (φ k))) := by
    unfold Locc.app
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [h1, h2, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Matrix.smul_apply, Locc.app_withResource, smul_eq_mul]

section order
open scoped MatrixOrder

theorem eq_one_of_quad {M : Matrix A A ℂ} (hM : M.IsHermitian)
    (h : ∀ x : A → ℂ, star x ⬝ᵥ (M *ᵥ x) = star x ⬝ᵥ x) : M = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hM) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, h, Matrix.one_mulVec, sub_self]
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hM.sub Matrix.isHermitian_one) fun x => ?_
    rw [Matrix.sub_mulVec, dotProduct_sub, h, Matrix.one_mulVec, sub_self]

end order

/-- The channel implemented by a protocol from a pure resource. -/
noncomputable def effChan (P : Locc Unit D (A × A₀) B₀) (φ : Matrix A₀ B₀ ℂ) (hφ : hs φ = 1) :
    Chan A D where
  κ := P.Leaf
  K := P.eff φ
  tp := by
    refine eq_one_of_quad ?_ fun x => ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun l _ => by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    · have h := P.sum_hs_eff φ (Matrix.of fun (_ : Unit) a => x a)
      have h1 : ∀ K : Matrix D A ℂ, hs ((Matrix.of fun (_ : Unit) a => x a) * Kᵀ) =
          hv (K *ᵥ x) := fun K => by
        simp [hs, hv, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
      have h2 : hs (Matrix.of fun (_ : Unit) a => x a) = hv x := by simp [hs, hv]
      simp only [h1, h2, hφ, mul_one] at h
      rw [star_dot_self, ← h, Matrix.sum_mulVec, dotProduct_sum]
      push_cast
      exact Finset.sum_congr rfl fun l _ => (hv_mulVec _ x).symm

end mixres

/-- Every mixed resource that simulates `N` costs at least the envelope. -/
theorem envelope_le_EF (hD : 2 ≤ Fintype.card D) {N : Chan (Fin 2) D} {A₀ B₀ : Type} [Fintype A₀]
    [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀] {ω : Matrix (A₀ × B₀) (A₀ × B₀) ℂ}
    (hω : IsState ω) {P : Locc Unit D (Fin 2 × A₀) B₀} (hP : Simulates P ω N) :
    envelope N ≤ EF ω := by
  refine le_EF hω fun m p φ hp hp1 hφ hω' => ?_
  have hmix : IsMix N p fun k => effChan P (φ k) (hφ k) := by
    refine ⟨hp, hp1, ?_⟩
    let F : Fin m × P.Leaf → Matrix D (Fin 2) ℂ := fun x =>
      ((Real.sqrt (p x.1) : ℝ) : ℂ) • P.eff (φ x.1) x.2
    have hn : ∀ k, ‖((Real.sqrt (p k) : ℝ) : ℂ)‖ ^ 2 = p k := fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp k)]
    have hF : SameFam N.K F := by
      rw [sameFam_iff]
      intro σ
      ext d d'
      have h1 := hP σ d d'
      rw [hω', app_mix] at h1
      change N.app σ d d' = _
      rw [← h1, Fintype.sum_prod_type, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.sum_apply, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [F]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.smul_apply, smul_eq_mul]
      congr 1
      rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hn]
    rw [N.choi_eq]
    unfold SameFam at hF
    rw [hF, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Chan.choi_eq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [F]
    rw [Matrix.transpose_smul, proj_smul, hn]; rfl
  refine (envelope_le hD hmix).trans (Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left ?_ (hp k))
  refine h2_le_vN (hφ k) (chanTail_nonneg _) (chanTail_le_half hD _) ?_
  have hsim : ∃ P' : Locc Unit D (Fin 2 × A₀) B₀,
      Simulates P' (proj (φ k)) (effChan P (φ k) (hφ k)) :=
    ⟨P, (Locc.simulates_iff P (φ k) _).2 rfl⟩
  exact ((one_shot_tfae hD (effChan P (φ k) (hφ k)) (φ k) (hφ k)).out 2 4).1 hsim

/-- The flagged resource: Alice's flag tells which pure resource is shared. -/
noncomputable def flagged {m : ℕ} (s : Fin m → ℝ) (k : Fin m) :
    Matrix (Fin m × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x b => if x.1 = k then stdRes (s k) x.2 b else 0

theorem hs_flagged {m : ℕ} (s : Fin m → ℝ) (k : Fin m) : hs (flagged s k) = hs (stdRes (s k)) := by
  simp only [hs, flagged, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem vN_flagged {m : ℕ} (s : Fin m → ℝ) (k : Fin m) :
    vN (flagged s k * (flagged s k)ᴴ) = vN (stdRes (s k) * (stdRes (s k))ᴴ) := by
  rw [vN_gram_comm, vN_gram_comm (stdRes (s k))]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, flagged, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- Every convex decomposition is realized by a mixed resource of at most its average cost. -/
theorem exists_mixed_simulator (hD : 2 ≤ Fintype.card D) {N : Chan (Fin 2) D} {m : ℕ}
    {p : Fin m → ℝ} {C : Fin m → Chan (Fin 2) D} (h : IsMix N p C) :
    ∃ ω : Matrix ((Fin m × Fin 2) × Fin 2) ((Fin m × Fin 2) × Fin 2) ℂ, IsState ω ∧
      (∃ P : Locc Unit D (Fin 2 × (Fin m × Fin 2)) (Fin 2), Simulates P ω N) ∧
      EF ω ≤ ∑ k, p k * binaryEntropy (chanTail (C k)) := by
  have ht : ∀ k, 0 ≤ chanTail (C k) ∧ chanTail (C k) ≤ 1 := fun k =>
    ⟨chanTail_nonneg _, by linarith [chanTail_le_half hD (C k)]⟩
  let s : Fin m → ℝ := fun k => chanTail (C k)
  have hu : ∀ k, hs (flagged s k) = 1 := fun k => by
    rw [hs_flagged, hs_stdRes (ht k).1 (ht k).2]
  let ω := ∑ k, (p k : ℂ) • proj (flagged s k)
  have hω : ω = ∑ k, proj (((Real.sqrt (p k) : ℝ) : ℂ) • flagged s k) :=
    Finset.sum_congr rfl fun k _ => by
      rw [proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h.nonneg k)]
  have hst : IsState ω := by
    rw [hω]
    refine isState_sum ?_
    rw [← h.sum_one]
    exact Finset.sum_congr rfl fun k _ => by
      rw [hs_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h.nonneg k), hu,
        mul_one]
  choose Q _ hQ using fun k => stdRes_simulates hD (C k)
  let K : ∀ _ : Fin m, Matrix (Fin 2 × Fin 2) (Fin 2 × (Fin m × Fin 2)) ℂ := fun k =>
    Matrix.of fun x y => if x.1 = y.1 ∧ y.2.1 = k ∧ x.2 = y.2.2 then 1 else 0
  have hK : ∑ k, (K k)ᴴ * K k = 1 := by
    ext ⟨a, k, b⟩ ⟨a', k', b'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · by_cases h1 : a = a' <;> by_cases h2 : k = k' <;> by_cases h3 : b = b' <;>
            simp [h1, h2, h3, eq_comm]
        · intro x _ hx; simp [hx]
        · simp
      · intro x _ hx; simp [hx]
      · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  let P : Locc Unit D (Fin 2 × (Fin m × Fin 2)) (Fin 2) :=
    .alice m (fun _ => Fin 2 × Fin 2) K hK Q
  refine ⟨ω, hst, ⟨P, fun σ d d' => ?_⟩, ?_⟩
  · rw [app_mix]
    have hcomp : ∀ k, (∑ l, P.eff (flagged s k) l * σ * (P.eff (flagged s k) l)ᴴ) =
        (C k).app σ := fun k => by
      have h0 := (sameFam_iff _ _).1 ((Locc.simulates_iff (Q k) _ _).1 (hQ k)) σ
      rw [Locc.sum_leaf_alice, Finset.sum_eq_single k]
      · rw [show (C k).app σ = _ from h0]
        refine Finset.sum_congr rfl fun l _ => ?_
        have : P.eff (flagged s k) ⟨k, l⟩ = (Q k).eff (stdRes (s k)) l := by
          ext e a
          simp only [Locc.eff, P, Locc.opA, Locc.opB, Matrix.of_apply, Matrix.mul_apply, K, flagged,
            Fintype.sum_prod_type]
          rw [Finset.sum_eq_single k]
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
            congr 2
            rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hy; simp [hy]
              · simp
            · intro y _ hy; simp [hy]
            · simp
            · exact if_pos rfl
          · intro j _ hj; simp [hj]
          · simp
        rw [this]
      · intro j _ hj
        refine Finset.sum_eq_zero fun l _ => ?_
        have : P.eff (flagged s k) ⟨j, l⟩ = 0 := by
          ext e a
          simp only [Locc.eff, P, Locc.opA, Locc.opB, Matrix.of_apply, Matrix.mul_apply, K, flagged,
            Fintype.sum_prod_type, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ =>
            Finset.sum_eq_zero fun b _ => ?_
          by_cases hi : i = k
          · have : i ≠ j := fun h => hj (h.symm.trans hi)
            simp [this]
          · simp [hi]
        rw [this]; simp
      · simp
    simp only [hcomp]
    have h1 : N.app σ = ∑ k, (p k : ℂ) • (C k).app σ := by
      have hc := h.eq
      have hac : ∀ M : Chan (Fin 2) D, ∀ e e', M.app σ e e' =
          ∑ a, ∑ a', M.choi (a, e) (a', e') * σ a a' := fun M e e' => by
        simp only [Chan.app, Chan.choi, Matrix.sum_apply, Matrix.mul_apply, Matrix.of_apply,
          Matrix.conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        symm
        rw [Finset.sum_comm]
        symm
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_congr rfl fun i _ => by ring
      ext e e'
      rw [hac, hc, Matrix.sum_apply]
      simp only [Matrix.smul_apply, hac, Matrix.sum_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum]
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, Matrix.sum_apply]
    rfl
  · refine (EF_le p (fun k => flagged s k) h.nonneg h.sum_one hu rfl).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun k _ => by rw [vN_flagged, vN_stdRes (ht k).1 (ht k).2]

/-- **Theorem 1, part 3.** The exact one-use formation cost over mixed resources is the lower convex
envelope of the pure cost. -/
theorem mixedCost_eq (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    mixedCost N = envelope N := by
  obtain ⟨x, hx, hv⟩ := envelope_attained hD N
  obtain ⟨ω, hω, hP, hle⟩ := exists_mixed_simulator hD (Mixes.isMix hx)
  have hle' : EF ω ≤ envelope N := by rw [← hv]; exact hle
  unfold mixedCost
  refine le_antisymm ((csInf_le ?_ ?_).trans hle') (le_csInf ?_ ?_)
  · refine ⟨envelope N, ?_⟩
    rintro r ⟨A₀, B₀, _, _, _, _, ω', hω', ⟨P, hP'⟩, rfl⟩
    exact envelope_le_EF hD hω' hP'
  · exact ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, ω, hω, hP, rfl⟩
  · exact ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, ω, hω, hP, rfl⟩
  · rintro r ⟨A₀, B₀, _, _, _, _, ω', hω', ⟨P, hP'⟩, rfl⟩
    exact envelope_le_EF hD hω' hP'

theorem mixedCost_attained (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    ∃ (m : ℕ) (p : Fin m → ℝ) (C : Fin m → Chan (Fin 2) D), IsMix N p C ∧
      mixedCost N = ∑ k, p k * pureCost (C k) := by
  obtain ⟨x, hx, hv⟩ := envelope_attained hD N
  refine ⟨_, _, _, Mixes.isMix hx, ?_⟩
  rw [mixedCost_eq hD, ← hv]
  exact Finset.sum_congr rfl fun k _ => by rw [pureCost_eq hD]

theorem mixedCost_lsc (hD : 2 ≤ Fintype.card D) :
    LowerSemicontinuous (mixedCost : Chan (Fin 2) D → ℝ) := by
  have : (mixedCost : Chan (Fin 2) D → ℝ) = envelope := funext (mixedCost_eq hD)
  rw [this]; exact envelope_lsc hD

/-! ### Entanglement of formation -/

/-- `E_F` of an output is at most the average of `h₂(t)` over any convex decomposition. -/
theorem EF_ext_le_mix (hD : 2 ≤ Fintype.card D) {R : Type} [Fintype R] [DecidableEq R]
    {N : Chan (Fin 2) D} {m : ℕ} {p : Fin m → ℝ} {C : Fin m → Chan (Fin 2) D} (h : IsMix N p C)
    {ρ : Matrix (R × Fin 2) (R × Fin 2) ℂ} (hρ : IsState ρ) :
    EF (N.ext ρ) ≤ ∑ k, p k * binaryEntropy (chanTail (C k)) := by
  choose w hw hc hY using fun k => exists_optimal_frames hD (C k)
  obtain ⟨X, hX, hX1⟩ := hρ.ensemble
  have hn : ∀ k, ‖((Real.sqrt (p k) : ℝ) : ℂ)‖ ^ 2 = p k := fun k => by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (h.nonneg k)]
  let F : Fin m × Fin (len D) → Matrix D (Fin 2) ℂ := fun x =>
    ((Real.sqrt (p x.1) : ℝ) : ℂ) • op (w x.1 x.2)
  have hF : SameFam N.K F := by
    unfold SameFam
    rw [← N.choi_eq, h.eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hc, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [F]
    rw [Matrix.transpose_smul, proj_smul, hn]
  have e : N.ext ρ = ∑ x : (R × Fin 2) × (Fin m × Fin (len D)), proj (X x.1 * (F x.2)ᵀ) := by
    rw [hX, ext_sum_proj]
    symm
    rw [Fintype.sum_prod_type]
    symm
    exact Finset.sum_congr rfl fun j _ => hF.mul (X j)
  have h1 : ∑ x : (R × Fin 2) × (Fin m × Fin (len D)), hs (X x.1 * (F x.2)ᵀ) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_hs_kraus (hF.complete N.tp)]; exact hX1
  rw [e]
  refine (roof_le ent_homog _ h1).trans ?_
  have hent : ∀ x : (R × Fin 2) × (Fin m × Fin (len D)), ent (X x.1 * (F x.2)ᵀ) =
      p x.2.1 * ent (X x.1 * (op (w x.2.1 x.2.2))ᵀ) := fun x => by
    simp only [F]
    rw [Matrix.transpose_smul, Matrix.mul_smul, ent_homog.smul, hn]
  simp only [hent]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hcomm : ∀ f : (R × Fin 2) → Fin m → ℝ, ∑ j, ∑ k, f j k = ∑ k, ∑ j, f j k :=
    fun f => Finset.sum_comm
  have hswap : ∑ r : R, ∑ a : Fin 2, ∑ k : Fin m, ∑ i : Fin (len D),
      p k * ent (X (r, a) * (op (w k i))ᵀ) =
      ∑ k, p k * ∑ x : (R × Fin 2) × Fin (len D), ent (X x.1 * (op (w k x.2))ᵀ) := by
    have := hcomm fun j k => ∑ i : Fin (len D), p k * ent (X j * (op (w k i))ᵀ)
    rw [Fintype.sum_prod_type] at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => ?_
    symm
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (h.nonneg k)
  -- one member of the decomposition
  let W : (R × Fin 2) × Fin (len D) → ℝ := fun x => hs (X x.1 * (op (w k x.2))ᵀ)
  let T : (R × Fin 2) × Fin (len D) → ℝ := fun x => tail (X x.1 * (op (w k x.2))ᵀ)
  have hfam : SameFam (C k).K fun i => op (w k i) := by
    unfold SameFam; rw [← Chan.choi_eq]; exact hc k
  have hW1 : ∑ x, W x = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [W]
    simp_rw [sum_hs_kraus (hfam.complete (C k).tp)]; exact hX1
  have hTt : ∑ x, T x ≤ chanTail (C k) := by
    rw [Fintype.sum_prod_type]
    calc ∑ j, ∑ i, T (j, i) ≤ ∑ j, ∑ i, val (X j) (out (w k i).2.2.2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => tail_op_le ((hw k).1 i) _
      _ = ∑ j, chanTail (C k) * hs (X j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← val_sum, ← hY, val_smul_one]
      _ = chanTail (C k) := by rw [← Finset.mul_sum, hX1, mul_one]
  have hT0 : 0 ≤ ∑ x, T x := Finset.sum_nonneg fun x _ => tail_nonneg _
  calc ∑ x : (R × Fin 2) × Fin (len D), ent (X x.1 * (op (w k x.2))ᵀ)
      = ∑ x, W x * binaryEntropy (T x / W x) :=
        Finset.sum_congr rfl fun x _ => (ent_kraus hD _ _).1
    _ ≤ binaryEntropy (∑ x, T x) := h2_jensen (fun x => hs_nonneg _) hW1 (fun x => tail_nonneg _)
        fun x => sub_le_self _ (lamMax_nonneg _)
    _ ≤ binaryEntropy (chanTail (C k)) := by
        have h2 := chanTail_le_half hD (C k)
        exact h2_strictMono.monotoneOn ⟨hT0, hTt.trans h2⟩ ⟨chanTail_nonneg _, h2⟩ hTt

theorem chanEF_bddAbove (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (ρ : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℂ),
      IsState ρ ∧ r = EF (N.ext ρ)} := by
  refine ⟨mixedCost N, ?_⟩
  rintro r ⟨n, ρ, hρ, rfl⟩
  obtain ⟨m, p, C, h, he⟩ := mixedCost_attained hD N
  rw [he]
  simp only [pureCost_eq hD]
  exact EF_ext_le_mix hD h hρ

theorem chanEF_le_mixedCost (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    chanEF N ≤ mixedCost N := by
  obtain ⟨ρ, hρ⟩ := exists_state (Fin 2)
  refine csSup_le ⟨_, 1, ρ, hρ, rfl⟩ ?_
  rintro r ⟨n, ρ, hρ, rfl⟩
  obtain ⟨m, p, C, h, he⟩ := mixedCost_attained hD N
  rw [he]
  simp only [pureCost_eq hD]
  exact EF_ext_le_mix hD h hρ

theorem mixedCost_le_pureCost (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    mixedCost N ≤ pureCost N := by
  rw [mixedCost_eq hD, pureCost_eq hD]
  have := envelope_le hD (trivial_mix N)
  simpa using this

/-- On two-qubit-type states, twice the tail roof is at most `E_F`. -/
theorem two_tailRoof_le_EF (hD : 2 ≤ Fintype.card D) {σ : Matrix (Fin 2 × D) (Fin 2 × D) ℂ}
    (hσ : IsState σ) : 2 * tailRoof σ ≤ EF σ := by
  refine le_EF hσ fun m p ψ hp hp1 hψ hσ' => ?_
  have h1 : tailRoof σ ≤ ∑ k, p k * (1 - lamMax (ψ k)) := by
    unfold tailRoof roof
    exact csInf_le (roof_bddBelow tail_homog σ) ⟨m, p, ψ, hp, hp1, hψ, hσ', rfl⟩
  have h2 : ∀ k, 2 * (1 - lamMax (ψ k)) ≤ vN (ψ k * (ψ k)ᴴ) := fun k => by
    have e : (1 : Matrix (Fin 2) (Fin 2) ℂ) * ((ψ k)ᵀ)ᵀ = ψ k := by simp
    obtain ⟨a, b⟩ := vN_kraus hD (1 : Matrix (Fin 2) (Fin 2) ℂ) (ψ k)ᵀ (by rw [e]; exact hψ k)
    rw [e] at a b
    rw [a]
    have := two_mul_le_h2 (tail_nonneg (ψ k)) b
    rwa [tail, hψ k] at this ⊢
  calc 2 * tailRoof σ ≤ 2 * ∑ k, p k * (1 - lamMax (ψ k)) := by linarith
    _ = ∑ k, p k * (2 * (1 - lamMax (ψ k))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h2 k) (hp k)

theorem two_chanTail_le_chanEF (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    2 * chanTail N ≤ chanEF N := by
  have hX : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 →
      tailRoof (N.ext (proj X)) ≤ chanEF N / 2 := fun X hX => by
    have h1 := two_tailRoof_le_EF hD (ext_isState N (isState_proj hX))
    have h2 : EF (N.ext (proj X)) ≤ chanEF N :=
      le_csSup (chanEF_bddAbove hD N) ⟨2, proj X, isState_proj hX, rfl⟩
    linarith
  rcases le_total (chanEF N / 2) (1 / 2) with h | h
  · have h0 : 0 ≤ chanEF N / 2 := by
      have : (0 : ℝ) ≤ chanEF N := Real.sSup_nonneg (by
        rintro r ⟨n, ρ, -, rfl⟩; exact roof_nonneg ent_homog _)
      linarith
    have := chanTail_le (mem_effSet_of_forall_le hD N h0 h hX)
    linarith
  · have := chanTail_le_half hD N
    linarith

/-- **Theorem 3, part 1.** The universal chain. -/
theorem universal_chain (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    2 * chanTail N ≤ chanEF N ∧ chanEF N ≤ mixedCost N ∧ mixedCost N ≤ pureCost N ∧
      pureCost N = binaryEntropy (chanTail N) :=
  ⟨two_chanTail_le_chanEF hD N, chanEF_le_mixedCost hD N, mixedCost_le_pureCost hD N,
    pureCost_eq hD N⟩

/-- **Theorem 3, part 1.** The overhead of exact one-use simulation is at most `log₂(5/4)`. -/
theorem universal_gap (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    mixedCost N - chanEF N ≤ pureCost N - chanEF N ∧
      pureCost N - chanEF N ≤ log2 (5 / 4) := by
  obtain ⟨h1, -, h3, h4⟩ := universal_chain hD N
  have h5 := h2_sub_le (chanTail_nonneg N) (by linarith [chanTail_le_half hD N])
  exact ⟨by linarith, by linarith⟩

/-- **Theorem 3, part 1.** The upward jump of `M` along a convergent sequence is at most
`log₂(5/4)`. -/
theorem universal_jump (hD : 2 ≤ Fintype.card D) {N : ℕ → Chan (Fin 2) D} {M : Chan (Fin 2) D}
    (h : Tendsto N atTop (𝓝 M)) :
    0 ≤ limsup (fun k => mixedCost (N k)) atTop - mixedCost M ∧
      limsup (fun k => mixedCost (N k)) atTop - mixedCost M ≤ log2 (5 / 4) := by
  have hP : Tendsto (fun k => pureCost (N k)) atTop (𝓝 (pureCost M)) := by
    simp only [pureCost_eq hD]
    exact ((continuous_h2t hD).tendsto M).comp h
  have hb1 : ∀ k, mixedCost (N k) ≤ 1 := fun k => by
    refine (mixedCost_le_pureCost hD _).trans ?_
    rw [pureCost_eq hD]
    exact Known.binaryEntropy_le_one (chanTail_nonneg _) (by linarith [chanTail_le_half hD (N k)])
  have hb0 : ∀ k, 0 ≤ mixedCost (N k) := fun k => by
    have h1 := universal_chain hD (N k)
    linarith [h1.1, h1.2.1, chanTail_nonneg (N k)]
  have bA : IsBoundedUnder (· ≤ ·) atTop fun k => mixedCost (N k) :=
    isBoundedUnder_of ⟨1, hb1⟩
  have bB : IsBoundedUnder (· ≥ ·) atTop fun k => mixedCost (N k) :=
    isBoundedUnder_of ⟨0, hb0⟩
  constructor
  · rw [sub_nonneg]
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨c', hc1, hc2⟩ := exists_between hc
    have hev := h.eventually (mixedCost_lsc hD M c' hc2)
    refine lt_of_lt_of_le hc1 (le_limsup_of_frequently_le ?_ bA)
    exact (hev.mono fun k hk => hk.le).frequently
  · have h1 : limsup (fun k => mixedCost (N k)) atTop ≤ pureCost M := by
      rw [← hP.limsup_eq]
      exact limsup_le_limsup (Eventually.of_forall fun k => mixedCost_le_pureCost hD _)
        bB.isCoboundedUnder_le hP.isBoundedUnder_le
    have h2 := universal_chain hD M
    have h3 := (universal_gap hD M).2
    have h5 := h2_sub_le (chanTail_nonneg M) (by linarith [chanTail_le_half hD M])
    linarith [h2.1, h2.2.1, h2.2.2.2]

end

end InfoTheory.PaperProofs.QubitLocc
