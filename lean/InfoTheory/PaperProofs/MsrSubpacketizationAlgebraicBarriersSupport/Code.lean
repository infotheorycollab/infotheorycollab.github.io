module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Slice

@[expose] public section
noncomputable section
/-! The code is the dual of a block Vandermonde system. Its symbols are linear
forms. Each helper restricts its form to the same failed-node subspace. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Module Finset
variable {F W N : Type} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Fintype N] [DecidableEq N] {r s : ℕ}

def puncture (C : Submodule F (N → W →ₗ[F] F)) (T : Finset N) :
    C →ₗ[F] (T → W →ₗ[F] F) where
  toFun c j := c.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

structure Code (F W N : Type) [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [Fintype N] (r s : ℕ) where
  words : Submodule F (N → W →ₗ[F] F)
  mds : ∀ T : Finset N, T.card + r = Fintype.card N → Function.Bijective (puncture words T)
  space : N → Submodule F W
  access : ∀ i, s * finrank F (space i) = finrank F W
  repair : ∀ i (D : Finset N), i ∉ D → D.card + r + 1 = Fintype.card N + s →
    ∃ decode : (D → space i →ₗ[F] F) →ₗ[F] (W →ₗ[F] F), ∀ c ∈ words,
      decode (fun j => (c j.val).comp (space i).subtype) = c i

variable (A : N → Module.End F W)

def checks (r : ℕ) : (N → W →ₗ[F] F) →ₗ[F] (Fin r → W →ₗ[F] F) where
  toFun c t := ∑ i, (c i).comp (A i ^ t.val)
  map_add' := by intros;funext t;simp [LinearMap.add_comp,sum_add_distrib]
  map_smul' := by intros;funext t;simp [LinearMap.smul_comp,smul_sum]

omit [FiniteDimensional F W] [DecidableEq N] in
theorem test (c : N → W →ₗ[F] F) (hc : c ∈ LinearMap.ker (checks A r))
    (p : ℕ → Module.End F W) :
    ∑ j, (c j).comp (value (A j) r p) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,value,mul_apply_eq_comp,map_sum]
  rw [sum_comm,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_eq_zero
  intro t _
  have h := LinearMap.congr_fun (congrFun (show checks A r c = 0 from hc) t) (p t.val x)
  simpa [checks,LinearMap.sum_apply] using h

omit [FiniteDimensional F W] in
theorem recover (i : N) (D : Finset N) (hi : i ∉ D)
    (p : ℕ → Module.End F W) (hi' : value (A i) r p = 1)
    (hz : ∀ j ∈ Dᶜ, j ≠ i → value (A j) r p = 0)
    (c : N → W →ₗ[F] F) (hc : c ∈ LinearMap.ker (checks A r)) :
    -(∑ j ∈ D, (c j).comp (value (A j) r p)) = c i := by
  have ht := test A c hc p
  rw [← Finset.sum_add_sum_compl D,Finset.sum_eq_single_of_mem i (mem_compl.mpr hi)
    (fun j hj hji => by rw [hz j hj hji,LinearMap.comp_zero]),hi'] at ht
  exact (neg_eq_of_add_eq_zero_right ht)

theorem mds (h : ∀ i T, i ∈ T → T.card = r → Select A T i r 1)
    (T : Finset N) (ht : T.card + r = Fintype.card N) :
    Function.Bijective (puncture (LinearMap.ker (checks A r)) T) := by
  let f := puncture (LinearMap.ker (checks A r)) T
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    have hz (j : N) (hj : j ∈ T) : c.val j = 0 := congrFun hc ⟨j,hj⟩
    apply Subtype.ext
    funext i
    by_cases hit : i ∈ T
    · exact hz i hit
    obtain ⟨p,_,hp,he⟩ := h i Tᶜ (mem_compl.mpr hit) (by rw [card_compl];omega)
    have hr := recover A i T hit p hp he c.val c.property
    rw [sum_eq_zero (fun j hj => by rw [hz j hj,LinearMap.zero_comp]),neg_zero] at hr
    exact hr.symm
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  have hbound := (LinearMap.range (checks A r)).finrank_le
  have he := (checks A r).finrank_range_add_finrank_ker
  have hd : finrank F (LinearMap.ker (checks A r)) = finrank F (T → W →ₗ[F] F) := by
    apply le_antisymm hle
    simp only [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,Fintype.card_coe,
      smul_eq_mul] at he hbound ⊢
    rw [← ht,add_mul] at he
    omega
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V := LinearMap.ker (checks A r)) (V₂ := T → W →ₗ[F] F) (K := F) (f := f) hd).mp hi⟩

theorem construct (P : N → Module.End F W)
    (h : ∀ i T, i ∈ T → T.card = r → Select A T i r 1)
    (hp : ∀ i, s * finrank F (LinearMap.range (P i)) = finrank F W)
    (hproj : ∀ i, Fits (P i) (P i))
    (ha : ∀ i j, i ≠ j → Preserves (P i) (A j))
    (hr : ∀ i T, i ∈ T → T.card-1+s = r → Select A T i r (P i)) :
    Nonempty (Code F W N r s) := by
  refine ⟨⟨LinearMap.ker (checks A r),mds A h,fun i => LinearMap.range (P i),hp,?_⟩⟩
  intro i D hi hd
  have ht := card_le_univ D
  obtain ⟨p,hp',he,hz⟩ := hr i Dᶜ (mem_compl.mpr hi) (by
    rw [card_compl]
    have hpos := card_pos.mpr (show Dᶜ.Nonempty from ⟨i,mem_compl.mpr hi⟩)
    rw [card_compl] at hpos
    omega)
  let H := LinearMap.range (P i)
  have hm (j : D) (x : W) : value (A j) r p x ∈ H := by
    have hij : i ≠ j.val := fun hh => hi (hh.symm ▸ j.property)
    exact ⟨_,LinearMap.congr_fun ((hproj i).value (ha i j hij) r hp') x⟩
  let B (j : D) := (value (A j) r p).codRestrict H (hm j)
  let f : (D → H →ₗ[F] F) →ₗ[F] (W →ₗ[F] F) :=
    { toFun := fun y => -(∑ j : D, (y j).comp (B j))
      map_add' := by intros;simp [LinearMap.add_comp,sum_add_distrib,add_comm]
      map_smul' := by intros;simp [LinearMap.smul_comp,smul_sum] }
  refine ⟨f,fun c hc => ?_⟩
  have hh := recover A i D hi p he hz c hc
  rw [← Finset.sum_attach] at hh
  exact hh

variable {V I J : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [DecidableEq I] {b : ℕ}

theorem buildCode (C : Power F V I s b) (X : I → Module.End F V)
    (h0 : ∀ T : Finset I, Interp X T T.card 1 (fun _ => 1))
    (h1 : ∀ i (T : Finset I), i ∈ T → Interp X T (T.card-1+s) (C.slice i).P (C.failed i).Q)
    (h2 : ∀ i j, i ≠ j → Preserves (C.slice i).P (X j))
    (G : Plan F I J (Module.End F V) X) (B : Copies F J (Module.End F V) (Module.End F W))
    (e : Assignment N J I) (r : ℕ) :
    Nonempty (Code F W N r s) := by
  let P := fun i => B.φ (e.group i) (C.slice (e.index i)).P
  refine construct (G.op B e) P ?_ ?_ ?_ ?_ ?_
  · intro i T hi ht
    have h0' (U : Finset I) (hu : e.index i ∈ U) : Interp X U (U.card-1+1) 1 (fun _ => 1) := by
      rw [Nat.sub_add_cancel (card_pos.mpr ⟨_,hu⟩)]
      exact h0 _
    have h := G.select B e i T hi 1 _ 1 rfl h0'
    rw [Nat.sub_add_cancel (card_pos.mpr ⟨_,hi⟩),ht,map_one] at h
    exact h
  · intro i
    exact ((C.slice (e.index i)).lift (B.φ (e.group i))).rank
  · intro i
    exact ((C.slice (e.index i)).lift (B.φ (e.group i))).proj
  · intro i j hij Y hY
    rw [Plan.op,smul_mul_assoc]
    apply Fits.smul
    unfold Fits
    by_cases he : e.group i = e.group j
    · have hne : e.index i ≠ e.index j := fun hn => hij (e.inj _ _ he hn)
      have hm := h2 _ _ hne _ (C.slice (e.index i)).proj
      unfold Fits at hm
      have hp : P i * (B.φ (e.group j) (X (e.index j)) * P i) = B.φ (e.group j) (X (e.index j)) * P i := by
        unfold P
        rw [he,← map_mul,← map_mul,hm]
      unfold Fits at hY
      simpa only [mul_assoc,hY] using congrArg (· * Y) hp
    rw [← mul_assoc,(B.separate _ _ he _ _).eq,mul_assoc,hY]
  intro i T hi ht
  have hq : (C.failed (e.index i)).Q (e.index i) = 1 := by simp [Power.failed]
  have h := G.select B e i T hi _ _ s hq (h1 _)
  rw [ht] at h
  exact h

def groups (n m : ℕ) := (n+m-1)/m

theorem groups_spec (n m : ℕ) (hm : 0 < m) :
    n ≤ groups n m * m ∧ groups n m ≤ n := by
  have ht := Nat.div_add_mod (n+m-1) m
  have he := Nat.mod_lt (n+m-1) hm
  unfold groups
  constructor
  · rw [mul_comm];omega
  have h := Nat.mul_le_mul_right n hm
  have hr := Nat.mul_div_le (n+m-1) m
  by_contra! hd
  have hz := Nat.mul_le_mul_left m (show n+1 ≤ _ from hd)
  rw [mul_add,mul_one] at hz
  omega

def threshold (m s L n : ℕ) :=
  (m+1) * 2^m * (m*s*(L*L)) + n * (expense m (L*L) * 2) + 1

def Achieves (F : Type) [Field F] (n r s l : ℕ) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W) (_ : FiniteDimensional F W),
    finrank F W = l ∧ Nonempty (Code F W (Fin n) r s)

omit [DecidableEq I] in
theorem transfer [Fintype F] [Fintype I] (C : Power F V I s b)
    (n r : ℕ) (hm : 0 < Fintype.card I)
    (hq : threshold (Fintype.card I) s (b*s) n < Fintype.card F) :
    Achieves F n r s ((b*s)^groups n (Fintype.card I)) := by
  classical
  let h := groups n (Fintype.card I)
  have hspec := groups_spec n _ hm
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card (Fin h × I) by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];exact hspec.1)
  let e : Assignment (Fin n) (Fin h) I :=
    ⟨fun i => (x i).1,fun i => (x i).2,fun i j h1 h2 => x.injective (Prod.ext h1 h2)⟩
  unfold threshold at hq
  obtain ⟨X,hu,h0,h1,h2⟩ := C.ready (by rw [C.ambient];omega)
  obtain ⟨G⟩ := plan (J := Fin h) (F := F) X hu h0 (by
    rw [Fintype.card_fin,show finrank F (Module.End F V) = b*s*(b*s) by
      unfold Module.End;rw [finrank_linearMap,C.ambient]]
    have hh := Nat.mul_le_mul_right (expense (Fintype.card I) (b*s*(b*s)) * 2) hspec.2
    unfold h;omega)
  obtain ⟨U,_,_,_,hd,⟨B⟩⟩ := copies F V h
  exact ⟨U,_,_,_,by rw [hd,C.ambient],buildCode C X h0 h1 h2 G B e r⟩

