module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Stabilizer
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section

/-!Left-ideal contraction. We use precomposition on the right to avoid assuming
the algebra is closed under taking ambient inverses. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module Finset Submodule

variable {F V J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {s : ℕ}

omit [FiniteDimensional F V] in
theorem sum_indep_zero [Fintype J] {U : J → Submodule F V}
    (hu : iSupIndep U) (v : J → V) (hv : ∀ t, v t ∈ U t) (hz : ∑ t, v t = 0) (j : J) :
    v j = 0 := by
  classical
  rw [← add_sum_erase _ _ (mem_univ j)] at hz
  have h := hu.sup_indep_univ (erase_subset j univ) (mem_univ j) (notMem_erase j univ)
  have hm : v j ∈ U j ⊓ (univ.erase j).sup U := by
    refine ⟨hv j, ?_⟩
    rw [eq_neg_of_add_eq_zero_left hz]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun t ht => (Finset.le_sup (f := U) ht) (hv t))
  rw [h.eq_bot] at hm
  exact hm

def restrictTo (H : Submodule F V) : (V →ₗ[F] V) →ₗ[F] (H →ₗ[F] V) where
  toFun M := M.comp H.subtype
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

omit [FiniteDimensional F V] in
theorem restrict_ker (H : Submodule F V) : LinearMap.ker (restrictTo H) = sends H ⊥ := by
  ext M
  rw [LinearMap.mem_ker]
  exact ⟨fun h x hx => LinearMap.congr_fun h ⟨x,hx⟩, fun h => LinearMap.ext fun x => h x x.property⟩

variable (A : Submodule F (V →ₗ[F] V)) (H : Submodule F V) (T : Fin s → V ≃ₗ[F] V)

/-- Restrict the sum of translated maps to H. -/
theorem restriction_packing
    (hL : ∀ t, ∀ M ∈ A, (T t).toLinearMap.comp M ∈ A)
    (hsplit : iSupIndep fun t => H.map (T t).toLinearMap) :
    s * finrank F ((A ⊓ sends H H : Submodule F (V →ₗ[F] V)).map (restrictTo H)) ≤
      finrank F (A.map (restrictTo H)) := by
  let R := A.map (restrictTo H)
  let B := (A ⊓ sends H H : Submodule F (V →ₗ[F] V)).map (restrictTo H)
  have hmem (t : Fin s) (M : B) : (T t).toLinearMap.comp M.val ∈ R := by
    obtain ⟨N, hn, he⟩ := M.property
    rw [← he]
    exact ⟨_, hL t _ hn.1, rfl⟩
  let f : (Fin s → B) →ₗ[F] R :=
    { toFun := fun M => ⟨∑ t, (T t).toLinearMap.comp (M t).val, R.sum_mem fun t _ => hmem t _⟩
      map_add' := by intros; apply Subtype.ext; simp [LinearMap.comp_add, Finset.sum_add_distrib]
      map_smul' := by intros; apply Subtype.ext; simp [LinearMap.comp_smul, Finset.smul_sum] }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro M hM
    ext t x
    let v := fun t => T t ((M t).val x)
    have hv (t : Fin s) : v t ∈ H.map (T t).toLinearMap := by
      refine ⟨(M t).val x, ?_, rfl⟩
      obtain ⟨N, hn, he⟩ := (M t).property
      rw [← he]
      exact hn.2 x x.property
    have hz : ∑ t, v t = 0 := by
      have he := LinearMap.congr_fun (congrArg Subtype.val hM) x
      simpa [v, f, LinearMap.sum_apply] using he
    apply (T t).injective
    change v t = T t 0
    rw [map_zero]
    exact sum_indep_zero hsplit v hv hz t
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa only [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h

theorem restriction_cover
    (hR : ∀ t, ∀ M ∈ A, M.comp (T t).toLinearMap ∈ A)
    (hfull : (⨆ t, H.map (T t).toLinearMap) = ⊤) :
    finrank F A ≤ s * finrank F (A.map (restrictTo H)) := by
  let R := A.map (restrictTo H)
  let f : A →ₗ[F] (Fin s → R) :=
    { toFun := fun M t => ⟨_, _, hR t _ M.property, rfl⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro M hM
    have he : (⊤ : Submodule F V) ≤ LinearMap.ker M.val := by
      rw [← hfull]
      apply iSup_le
      intro t
      rintro _ ⟨x,hx,rfl⟩
      exact LinearMap.congr_fun (congrArg Subtype.val (congrFun hM t)) ⟨x,hx⟩
    exact Subtype.ext (LinearMap.ext fun x => he (mem_top : x ∈ (⊤ : Submodule F V)))
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa only [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h

/-- Theorem 1(a) in homogeneous integral form. Only left and right closure
under the prescribed repair maps are used. -/
theorem leftIdeal
    (hL : ∀ t, ∀ M ∈ A, (T t).toLinearMap.comp M ∈ A)
    (hR : ∀ t, ∀ M ∈ A, M.comp (T t).toLinearMap ∈ A)
    (hsplit : iSupIndep fun t => H.map (T t).toLinearMap)
    (hfull : (⨆ t, H.map (T t).toLinearMap) = ⊤) :
    let I := A ⊓ sends H ⊥
    let B := A ⊓ sends H H
    s * finrank F ↥B + finrank F ↥I ≤ finrank F A + s * finrank F ↥I ∧
    finrank F A + s * finrank F ↥I ≤ s * finrank F A := by
  have h1 := restriction_packing A H T hL hsplit
  have h2 := restriction_cover A H T hR hfull
  have ha := rank_image (restrictTo H) A
  have hb := rank_image (restrictTo H) (A ⊓ sends H H)
  rw [restrict_ker] at ha
  rw [restrict_ker, inf_assoc, inf_eq_right.mpr (sends_mono le_rfl bot_le)] at hb
  dsimp only
  constructor
  · linarith only [h1, ha, congrArg (s * ·) hb]
  · linarith only [h2, congrArg (s * ·) ha]

theorem contraction_caps (s a i d : ℕ) (hs : 2 ≤ s) (h1 : s*d+i ≤ a+s*i) (h2 : a+s*i ≤ s*a) :
    s*d ≤ a+(s-1)*i ∧ s*(a+(s-1)*i) ≤ (s^2-s+1)*a := by
  have he : s-1+1 = s := by omega
  have he' : s^2-s+s = s^2 := Nat.sub_add_cancel (by nlinarith)
  constructor
  · linarith only [h1, congrArg (· * i) he]
  · linarith only [Nat.mul_le_mul_left (s-1) h2, congrArg (· * a) he,
      congrArg (· * a*s) he, congrArg (· * a) he']

/-- The dimension of any subspace of endomorphisms preserving P is bounded
by the dimension drop across a subspace it avoids. -/
theorem rank_avoiding (B K : Submodule F (V →ₗ[F] V)) (h : A ≤ B) (hk : K ≤ B)
    (hd : Disjoint A K) :
    finrank F A + finrank F K ≤ finrank F B := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq A K
  rw [hd.eq_bot, finrank_bot, Nat.add_zero] at hr
  rw [← hr]
  exact Submodule.finrank_mono (sup_le h hk)

theorem rank_faithful_subspace (hle : A ≤ sends H H) (hd : Disjoint A (sends H ⊥)) :
    finrank F A ≤ finrank F H ^ 2 := by
  have hr := rank_avoiding A _ _ hle (sends_mono le_rfl bot_le) hd
  have hb := sends_rank H ⊥
  rw [finrank_bot] at hb
  linarith only [hr, hb, sends_rank H H]

theorem rank_faithful_quotient (hle : A ≤ sends H H) (hd : Disjoint A (sends ⊤ H)) :
    finrank F A ≤ finrank F (V ⧸ H) ^ 2 := by
  have hr := rank_avoiding A _ _ hle (sends_mono le_top le_rfl) hd
  have hb := sends_rank ⊤ H
  rw [finrank_top] at hb
  have he := congrArg (· ^ 2) H.finrank_quotient_add_finrank
  linarith only [hr, hb, sends_rank H H, he,
    congrArg (· * finrank F H) H.finrank_quotient_add_finrank]

namespace Family
variable {ι : Type} {b : ℕ} (C : Family F V ι s b)
open scoped Classical

def stab (S : Finset ι) : Submodule F (V →ₗ[F] V) :=
  S.inf fun j => sends (C.H j) (C.H j)

theorem mem_stab (S : Finset ι) (M : V →ₗ[F] V) :
    M ∈ C.stab S ↔ ∀ j ∈ S, M ∈ sends (C.H j) (C.H j) := by
  simp [stab, Finset.inf_eq_iInf, Submodule.mem_iInf]

theorem stab_anti {S T : Finset ι} (h : S ⊆ T) : C.stab T ≤ C.stab S :=
  fun M hm => (C.mem_stab S M).mpr fun j hj => (C.mem_stab T M).mp hm j (h hj)

theorem stab_at {S : Finset ι} {i : ι} (hi : i ∈ S) :
    C.stab S ≤ sends (C.H i) (C.H i) := Finset.inf_le hi

theorem stab_pos (S : Finset ι) : 1 ≤ finrank F (C.stab S) := by
  have h : LinearMap.id ∈ C.stab S := (C.mem_stab _ _).mpr fun _ _ _ hx => hx
  by_contra! hn
  have hb : C.stab S = ⊥ := (Submodule.finrank_eq_zero (R := F)).mp (by omega)
  rw [hb, mem_bot] at h
  have hs := C.hs
  have hb' := C.hb
  have h0 : (⊤ : Submodule F V) = ⊥ :=
    le_bot_iff.mp fun x _ => LinearMap.congr_fun h x
  have hr := congrArg (fun P : Submodule F V => finrank F P) h0
  simp only [finrank_top, finrank_bot, C.ambient] at hr
  simp only [Nat.mul_eq_zero] at hr
  omega

theorem stab_leftIdeal {S : Finset ι} {i : ι} (hi : i ∉ S) :
    let I := C.stab S ⊓ sends (C.H i) ⊥
    s * finrank F (C.stab (insert i S)) ≤ finrank F (C.stab S) + (s-1) * finrank F ↥I ∧
    s * (finrank F (C.stab S) + (s-1) * finrank F ↥I) ≤ (s^2-s+1) * finrank F (C.stab S) := by
  have hf (j : ι) (hj : j ∈ S) (t : Fin s) : (C.A i t).toLinearMap ∈ sends (C.H j) (C.H j) :=
    (sends_iff _ _ _).mpr (C.fix i j (fun e => hi (e.symm ▸ hj)) t).le
  have h := leftIdeal (C.stab S) (C.H i) (C.A i)
    (fun t M hm => (C.mem_stab _ _).mpr fun j hj x hx =>
      hf j hj t _ (C.stab_at hj hm x hx))
    (fun t M hm => (C.mem_stab _ _).mpr fun j hj x hx =>
      C.stab_at hj hm _ (hf j hj t x hx)) (C.split i) (C.full i)
  have he : C.stab (insert i S) = C.stab S ⊓ sends (C.H i) (C.H i) := by
    simp [stab, inf_comm]
  rw [he]
  exact contraction_caps _ _ _ _ C.hs h.1 h.2

theorem stab_drop {S : Finset ι} {i : ι} (hi : i ∉ S)
    (h : Disjoint (C.stab (insert i S)) (sends (C.H i) ⊥)) :
    s * finrank F (C.stab (insert i S)) ≤ finrank F (C.stab S) := by
  have hd : C.stab S ⊓ sends (C.H i) ⊥ = ⊥ := by
    rw [← h.eq_bot]
    unfold stab
    rw [Finset.inf_insert, inf_comm _ (Finset.inf _ _), inf_assoc,
      inf_eq_right.mpr (sends_mono le_rfl bot_le)]
  have hh := (C.stab_leftIdeal hi).1
  rw [hd, finrank_bot, Nat.mul_zero, Nat.add_zero] at hh
  exact hh

theorem stab_iterate (S D : Finset ι) (hD : Disjoint S D)
    (h : ∀ i ∈ D, Disjoint (C.stab S) (sends (C.H i) ⊥)) :
    s ^ D.card * finrank F (C.stab (S ∪ D)) ≤ finrank F (C.stab S) := by
  induction D using Finset.induction_on with
  | empty => rw [Finset.union_empty, Finset.card_empty, pow_zero, one_mul]
  | @insert i D hi ih =>
    rw [Finset.disjoint_insert_right] at hD
    have h' := C.stab_drop (S := S ∪ D) (i := i) (by simp [hD.1, hi])
      ((h i (mem_insert_self ..)).mono_left (C.stab_anti
        (Finset.subset_union_left.trans (Finset.subset_insert ..))))
    rw [Finset.card_insert_of_notMem hi, pow_succ, Nat.mul_assoc, union_insert]
    exact (Nat.mul_le_mul_left _ h').trans (ih hD.2 fun j hj => h j (mem_insert_of_mem hj))

end Family
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers

/-!A coordinate-free form of full projection-span. For a frame with diagonal
D and axis-complements W_t, the t-th projected image of U, identified with
a subspace of D, is D ∩ (U + W_t). -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Family
open Module Finset Submodule
open scoped Classical
variable {F V ι κ : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {s b : ℕ}
variable (C : Family F V ι s b)

structure Frame where
  axes : Finset ι
  diag : ι
  distinct : diag ∉ axes
  card : axes.card = s
  full : axes.sup C.H = ⊤
  direct : axes.SupIndep C.H
  transverse : ∀ t ∈ axes, Disjoint (C.H diag) ((axes.erase t).sup C.H)

variable {C}
namespace Frame
variable (B : C.Frame)

def indices := insert B.diag B.axes
def rest (t : ι) := (B.axes.erase t).sup C.H
def projected (U : Submodule F V) (t : ι) := C.H B.diag ⊓ (U ⊔ B.rest t)
def Spans (U : Submodule F V) : Prop := B.axes.sup (B.projected U) = C.H B.diag

theorem covers {t : ι} (ht : t ∈ B.axes) : C.H B.diag ⊔ B.rest t = ⊤ := by
  have hd := Finset.supIndep_iff_disjoint_erase.mp B.direct t ht
  have he : C.H t ⊔ B.rest t = ⊤ := by
    unfold rest
    rw [← Finset.sup_insert, insert_erase ht, B.full]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (C.H t) (B.rest t)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (C.H B.diag) (B.rest t)
  change Disjoint (C.H t) (B.rest t) at hd
  have hd' : Disjoint (C.H B.diag) (B.rest t) := B.transverse t ht
  rw [he, finrank_top, hd.eq_bot, finrank_bot, C.dimH] at h1
  rw [hd'.eq_bot, finrank_bot, C.dimH] at h2
  exact Submodule.eq_top_of_finrank_eq (by omega)

theorem rest_invariant (M : V →ₗ[F] V) (hm : M ∈ C.stab B.indices) (t : ι) :
    (B.rest t).map M ≤ B.rest t := by
  rw [Submodule.map_le_iff_le_comap]
  apply Finset.sup_le
  intro j hj
  exact Submodule.map_le_iff_le_comap.mp (((sends_iff _ _ _).mp
    (C.stab_at (mem_insert_of_mem (mem_of_mem_erase hj)) hm)).trans (Finset.le_sup hj))

theorem faithful : Disjoint (C.stab B.indices) (sends (C.H B.diag) ⊥) := by
  rw [Submodule.disjoint_def]
  intro M hm hd
  have hz : (⊤ : Submodule F V) ≤ LinearMap.ker M := by
    rw [← B.full]
    apply Finset.sup_le
    intro j hj
    have hi : (⊤ : Submodule F V).map M ≤ B.rest j := by
      rw [← B.covers hj, Submodule.map_sup]
      exact sup_le (((sends_iff _ _ _).mp hd).trans bot_le) (B.rest_invariant M hm j)
    intro x hx
    exact Submodule.disjoint_def.mp (Finset.supIndep_iff_disjoint_erase.mp B.direct j hj)
      (M x) (C.stab_at (mem_insert_of_mem hj) hm x hx)
      (hi ⟨x, mem_top, rfl⟩)
  exact LinearMap.ext fun x => hz (mem_top : x ∈ (⊤ : Submodule F V))

theorem extension {U : Submodule F V} (hu : B.Spans U) :
    Disjoint (C.stab B.indices) (sends U ⊥) := by
  rw [Submodule.disjoint_def]
  intro M hm hd
  apply Submodule.disjoint_def.mp B.faithful M hm
  change C.H B.diag ≤ LinearMap.ker M
  rw [← show B.axes.sup (B.projected U) = C.H B.diag from hu]
  apply Finset.sup_le
  intro t ht x hx
  have hmap : (U ⊔ B.rest t : Submodule F V).map M ≤ B.rest t := by
    rw [Submodule.map_sup]
    exact sup_le (((sends_iff _ _ _).mp hd).trans bot_le) (B.rest_invariant M hm t)
  exact Submodule.disjoint_def.mp (B.transverse t ht) (M x)
    (C.stab_at (mem_insert_self ..) hm x hx.1) (hmap ⟨x, hx.2, rfl⟩)

theorem rank : finrank F (C.stab B.indices) ≤ b ^ 2 := by
  have h := rank_faithful_subspace _ _ (C.stab_at (mem_insert_self ..)) B.faithful
  rwa [C.dimH] at h

theorem drop (S : Finset ι) (h : Disjoint S B.indices) :
    s * finrank F (C.stab (S ∪ B.indices)) ≤ finrank F (C.stab S) := by
  have he : S ∪ B.indices = insert B.diag (S ∪ B.axes) := union_insert ..
  have hd : B.diag ∉ S ∪ B.axes := by
    rw [mem_union, not_or]
    exact ⟨fun hs => Finset.disjoint_left.mp h hs (mem_insert_self ..), B.distinct⟩
  have ha := B.faithful.mono_left (C.stab_anti (Finset.subset_union_right (s₁ := S)))
  rw [he] at ha ⊢
  exact (C.stab_drop hd ha).trans (Submodule.finrank_mono (C.stab_anti Finset.subset_union_left))

end Frame

structure Block (C : Family F V ι s b) where
  frame : C.Frame
  extra : Finset ι
  separate : Disjoint frame.indices extra
  spans : ∀ j ∈ extra, frame.Spans (C.H j)

namespace Block
variable (B : C.Block)
def indices := B.frame.indices ∪ B.extra

theorem card : B.indices.card = s + 1 + B.extra.card := by
  rw [indices, Finset.card_union_of_disjoint B.separate, Frame.indices,
    Finset.card_insert_of_notMem B.frame.distinct, B.frame.card]

theorem extra_drop (S : Finset ι) (h : Disjoint S B.indices) :
    s ^ B.extra.card * finrank F (C.stab (S ∪ B.indices)) ≤
    finrank F (C.stab (S ∪ B.frame.indices)) := by
  have hd : Disjoint (S ∪ B.frame.indices) B.extra :=
    Finset.disjoint_union_left.mpr ⟨h.mono_right Finset.subset_union_right, B.separate⟩
  rw [indices, ← union_assoc]
  exact C.stab_iterate _ _ hd fun j hj =>
    (B.frame.extension (B.spans j hj)).mono_left (C.stab_anti Finset.subset_union_right)

theorem first :
    s ^ (1 + (1 + B.extra.card)) * finrank F (C.stab B.indices) ≤ finrank F V ^ 2 := by
  have h := B.extra_drop ∅ (by simp)
  rw [empty_union, empty_union] at h
  rw [← Nat.add_assoc, pow_add, Nat.mul_assoc, C.ambient, mul_pow, Nat.mul_comm (b^2)]
  exact Nat.mul_le_mul_left _ (h.trans B.frame.rank)

theorem drop (S : Finset ι) (h : Disjoint S B.indices) :
    s ^ (1 + B.extra.card) * finrank F (C.stab (S ∪ B.indices)) ≤ finrank F (C.stab S) := by
  rw [pow_add, pow_one, Nat.mul_assoc]
  exact (Nat.mul_le_mul_left _ (B.extra_drop S h)).trans
    (B.frame.drop S (h.mono_right Finset.subset_union_left))

end Block

theorem hybrid_rank (B : κ → C.Block) (R : Finset κ)
    (hd : (R : Set κ).PairwiseDisjoint fun i => (B i).indices) (hn : R.Nonempty) :
    s ^ (1 + (R.card + ∑ q ∈ R, (B q).extra.card)) *
      finrank F (C.stab (R.biUnion fun q => (B q).indices)) ≤ finrank F V ^ 2 := by
  induction R using Finset.induction_on with
  | empty => simp at hn
  | @insert i R hi ih =>
    rw [Finset.biUnion_insert, card_insert_of_notMem hi, sum_insert hi]
    by_cases hR : R.Nonempty
    · have hdis : Disjoint (R.biUnion fun q => (B q).indices) (B i).indices := by
        rw [Finset.disjoint_biUnion_left]
        intro j hj
        exact hd (mem_insert_of_mem hj) (mem_insert_self ..) (ne_of_mem_of_not_mem hj hi)
      have he : 1 + (R.card + 1 + ((B i).extra.card + ∑ q ∈ R, (B q).extra.card)) =
          1 + (R.card + ∑ q ∈ R, (B q).extra.card) + (1 + (B i).extra.card) := by omega
      rw [he, pow_add, union_comm, Nat.mul_assoc]
      apply (Nat.mul_le_mul_left _ ((B i).drop _ hdis)).trans
      exact ih (fun _ hj _ hk => hd (mem_insert_of_mem hj) (mem_insert_of_mem hk)) hR
    · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
      rw [Finset.biUnion_empty, Finset.union_empty]
      simpa using (B i).first

/-- Theorem 1(b): exponentiated form and exact count of the union. -/
theorem hybrid (B : κ → C.Block) (R : Finset κ)
    (hd : (R : Set κ).PairwiseDisjoint fun i => (B i).indices) (hn : R.Nonempty) :
    s ^ (1 + (R.card + ∑ q ∈ R, (B q).extra.card)) ≤ finrank F V ^ 2 ∧
    (R.biUnion fun q => (B q).indices).card =
      R.card * s + (R.card + ∑ q ∈ R, (B q).extra.card) := by
  constructor
  · have hp := Nat.mul_le_mul_left (s ^ (1 + (R.card + ∑ q ∈ R, (B q).extra.card)))
      (C.stab_pos (R.biUnion fun q => (B q).indices))
    rw [Nat.mul_one] at hp
    exact hp.trans (hybrid_rank B R hd hn)
  · rw [Finset.card_biUnion hd]
    simp only [Block.card, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    ring

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Family

/-!For s=2, as soon as a subfamily of the neighbors spans, the
action of the stabilizer on the quotient by the central space is faithful. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Family
open Module Finset Submodule
open scoped Classical
variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {b : ℕ}
variable (C : Family F V ι 2 b)

theorem is_complement {i j : ι} (h : Disjoint (C.H i) (C.H j)) :
    C.H i ⊔ C.H j = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) (C.H j)
  rw [h.eq_bot, finrank_bot, C.dimH, C.dimH] at hr
  rw [C.ambient]
  omega

theorem sum_codim (S : Finset ι) :
    2 ^ S.card * (finrank F V - finrank F ↥(S.sup C.H)) ≤ finrank F V := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hstable : C.Stable i (S.sup C.H) := by
      intro t
      rw [Submodule.map_le_iff_le_comap]
      refine Finset.sup_le fun j hj => ?_
      rw [← Submodule.map_le_iff_le_comap, C.fix _ _ (show i ≠ j from fun e => hi (e.symm ▸ hj))]
      exact Finset.le_sup hj
    have h := C.codim_contraction hstable
    rw [show 2-1 = 1 by decide, one_mul] at h
    rw [Finset.card_insert_of_notMem hi, pow_succ, Nat.mul_assoc, Finset.sup_insert]
    exact (Nat.mul_le_mul_left _ h).trans ih

theorem faithful_anchor {i : ι} {S : Finset ι}
    (hs : ∀ j ∈ S, Disjoint (C.H i) (C.H j)) (h : S.sup C.H = ⊤) :
    Disjoint (C.stab (insert i S)) (sends ⊤ (C.H i)) := by
  rw [Submodule.disjoint_def]
  intro M hm him
  have hz : (⊤ : Submodule F V) ≤ LinearMap.ker M := by
    rw [← h]
    apply Finset.sup_le
    intro j hj x hx
    exact Submodule.disjoint_def.mp (hs j hj) (M x) (him x (mem_top : x ∈ (⊤ : Submodule F V)))
      (C.stab_at (mem_insert_of_mem hj) hm x hx)
  exact LinearMap.ext fun x => hz (mem_top : x ∈ (⊤ : Submodule F V))

theorem anchor_bound {i : ι} {S D : Finset ι} (hD : ∀ j ∈ D, Disjoint (C.H i) (C.H j))
    (hi : i ∉ D) (hs : S ⊆ D) (h : S.sup C.H = ⊤) :
    2 ^ D.card ≤ 2 ^ S.card * b ^ 2 := by
  have hf := C.faithful_anchor (i := i) (fun j hj => hD j (hs hj)) h
  have hb := rank_faithful_quotient _ _ (C.stab_at (mem_insert_self ..)) hf
  have hq := (C.H i).finrank_quotient_add_finrank
  rw [C.ambient, C.dimH] at hq
  rw [show finrank F (V ⧸ C.H i) = b by omega] at hb
  have hdis : Disjoint (insert i S) (D \ S) := by
    rw [Finset.disjoint_insert_left]
    exact ⟨fun h' => hi (mem_sdiff.mp h').1, disjoint_sdiff_self_left.symm⟩
  have hdrop : ∀ j ∈ D \ S, Disjoint (C.stab (insert i S)) (sends (C.H j) ⊥) := by
    intro j hj
    rw [Submodule.disjoint_def]
    intro M hm hkill
    apply Submodule.disjoint_def.mp hf M hm
    rw [sends_iff, ← C.is_complement (hD j (mem_sdiff.mp hj).1), Submodule.map_sup]
    exact sup_le ((sends_iff _ _ M).mp (C.stab_at (mem_insert_self ..) hm))
      (((sends_iff _ _ M).mp hkill).trans bot_le)
  have h' := (C.stab_iterate _ _ hdis hdrop).trans hb
  have hp := Nat.mul_le_mul_left (2 ^ (D \ S).card) (C.stab_pos (insert i S ∪ (D \ S)))
  rw [Nat.mul_one] at hp
  have hcard : D.card = S.card + (D \ S).card := by
    rw [Finset.card_sdiff_of_subset hs]
    have := card_le_card hs
    omega
  rw [hcard, pow_add]
  exact Nat.mul_le_mul_left _ (hp.trans h')

/-- Theorem 1(c), unconditional bound, equivalently |D|+1 ≤ floor(log₂(L³)). -/
theorem neighborhood_bound {i : ι} (D : Finset ι) (hi : i ∉ D)
    (hD : ∀ j ∈ D, Disjoint (C.H i) (C.H j)) :
    2 ^ (D.card + 1) ≤ finrank F V ^ 3 := by
  let r := Nat.log 2 (finrank F V) + 1
  have hL : 2 ≤ finrank F V := by rw [C.ambient]; have := C.hb; omega
  have hr : 2^r ≤ 2 * finrank F V := by
    unfold r
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  by_cases hd : r ≤ D.card
  · obtain ⟨S, hs, he⟩ := exists_subset_card_eq hd
    have ht : S.sup C.H = ⊤ := by
      have h := C.sum_codim S
      have hu : finrank F V < 2^r := Nat.lt_pow_succ_log_self (by decide) _
      rw [he] at h
      apply Submodule.eq_top_of_finrank_eq
      apply (Submodule.finrank_le _).antisymm
      by_contra! hn
      have hm := Nat.mul_le_mul_left (2^r) (show 1 ≤ finrank F V - finrank F ↥(S.sup C.H) by omega)
      omega
    have h := C.anchor_bound hD hi hs ht
    rw [he] at h
    rw [pow_succ]
    apply (Nat.mul_le_mul_right 2 (h.trans (Nat.mul_le_mul_right _ hr))).trans
    rw [C.ambient]
    exact le_of_eq (by ring)
  · apply (Nat.pow_le_pow_right (by decide : 0 < 2) (show D.card+1 ≤ r by omega)).trans
    apply hr.trans
    calc
      _ ≤ finrank F V * finrank F V := Nat.mul_le_mul_right _ hL
      _ ≤ finrank F V ^ 3 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by decide)

/-- Theorem 1(c), the stronger conclusion from a disjoint pair. -/
theorem neighborhood_pair {i : ι} (D : Finset ι) (hi : i ∉ D)
    (hD : ∀ j ∈ D, Disjoint (C.H i) (C.H j)) {j k : ι}
    (hj : j ∈ D) (hk : k ∈ D) (hjk : j ≠ k) (hd : Disjoint (C.H j) (C.H k)) :
    2 ^ D.card ≤ finrank F V ^ 2 := by
  have hs : ({j,k} : Finset ι) ⊆ D := by intro x hx; simp at hx; grind
  have ht : ({j,k} : Finset ι).sup C.H = ⊤ := by
    rw [Finset.sup_insert, Finset.sup_singleton, C.is_complement hd]
  have h := C.anchor_bound hD hi hs ht
  rw [Finset.card_pair hjk] at h
  rw [C.ambient, mul_pow, Nat.mul_comm]
  exact h

theorem pairwise_bound (S : Finset ι)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C.H i) (C.H j)) :
    2 ^ S.card ≤ 2 * finrank F V ^ 2 := by
  by_cases hn : S.card ≤ 2
  · have hL : 2 ≤ finrank F V := by rw [C.ambient]; have := C.hb; omega
    have h2 := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have h3 := Nat.pow_le_pow_left hL 2
    omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let D := S.erase i
  have hd : D.card = S.card - 1 := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < (D.erase j).card by rw [card_erase_of_mem hj]; omega)
  have hD : ∀ j ∈ D, Disjoint (C.H i) (C.H j) := fun j hj' =>
    h i hi j (mem_of_mem_erase hj') (mem_erase.mp hj').1.symm
  have hp := C.neighborhood_pair D (Finset.notMem_erase i S) hD hj (mem_of_mem_erase hk)
    (mem_erase.mp hk).1.symm
    (h _ (mem_of_mem_erase hj) _ (mem_of_mem_erase (mem_of_mem_erase hk)) (mem_erase.mp hk).1.symm)
  rw [show S.card = D.card+1 by omega, pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ hp

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Family
