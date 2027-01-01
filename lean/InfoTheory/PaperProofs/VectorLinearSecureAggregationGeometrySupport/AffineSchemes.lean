import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Foundations
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.FoundationsLinear

/-! Operational meaning of the linear rate region. A fixed supported
transcript witnesses all syndromes. Affine encoders turn that assertion
into the primal subspace condition without increasing any key rate. -/
namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.AffineSchemes
open VLSAInstance InfoTheory.Bridge
open scoped BigOperators Matrix
set_option maxHeartbeats 1800000
noncomputable section

lemma positive_map {A B : Type} [Fintype A] [Fintype B] (P : ProbDist A) (f : A → B) (b : B) :
    0 < (P.map f).pmf b ↔ ∃ a, 0 < P.pmf a ∧ f a = b := by
  classical
  simp only [ProbDist.map]
  constructor
  · intro h
    by_contra! hn
    apply h.not_ge
    apply Finset.sum_nonpos
    intro a _
    split
    · rename_i ha
      exact le_of_not_gt (fun hp => hn a hp ha)
    exact le_rfl
  rintro ⟨a,h,rfl⟩
  exact lt_of_lt_of_le (by simpa using h : 0 < if f a = f a then P.pmf a else 0)
    (Finset.single_le_sum (f:=fun a' => if f a' = f a then P.pmf a' else 0)
      (fun a' _ => by split <;> first | exact P.nonneg _ | exact le_rfl) (Finset.mem_univ a))

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M N K L : ℕ}
  {I : VLSAInstance F M N K} (S : ValidVLSAScheme I L)

theorem transcript (z : ∀ k,S.KeyAlph k) (hz : 0 < S.keyDist.pmf z)
    (U : Matrix (Fin N) (Fin L) F) :
    ∃ (W : Matrix (Fin K) (Fin L) F) (z' : ∀ k,S.KeyAlph k), 0 < S.keyDist.pmf z' ∧
      I.F * W = 0 ∧ I.G * W = U ∧ ∀ k,S.enc k (W k) (z' k) = S.enc k 0 (z k) := by
  classical
  let P := S.jointDist
  let Xfn (wz : Matrix (Fin K) (Fin L) F × (∀ k,S.KeyAlph k)) (k) := S.enc k (wz.1 k) (wz.2 k)
  let x := Xfn (0,z)
  let tr (wz : Matrix (Fin K) (Fin L) F × (∀ k,S.KeyAlph k)) :=
    (I.G * wz.1,Xfn wz,I.F * wz.1)
  let P3 := P.map tr
  have hcmi : condMutualInfo P3 = 0 := by
    unfold condMutualInfo
    simp only [P3,map_comp_eq]
    exact S.secure
  have hw (W : Matrix (Fin K) (Fin L) F) : 0 < P3.pmf (tr (W,z)) := by
    apply (positive_map _ _ _).mpr
    refine ⟨(W,z),?_,rfl⟩
    simp only [P,ValidVLSAScheme.jointDist,ProbDist.prod,ProbDist.uniform]
    exact mul_pos (by positivity) hz
  obtain ⟨H⟩ := exists_adaptedBasis I
  have hx : 0 < (P3.map fun t => (t.1,t.2.2)).pmf (U,0) := by
    apply (positive_map _ _ _).mpr
    exact ⟨_,hw (H.H1*U),by simp [tr,← Matrix.mul_assoc,H.GH1,H.FH1]⟩
  have hy : 0 < (P3.map fun t => (t.2.1,t.2.2)).pmf (x,0) := by
    apply (positive_map _ _ _).mpr
    exact ⟨_,hw 0,by simp [tr,x]⟩
  have ht : 0 < (P3.map fun t => t.2.2).pmf 0 :=
    (positive_map _ _ _).mpr ⟨_,hw 0,by simp [tr]⟩
  have h : 0 < P3.pmf (U,x,0) := by
    rw [(condMutualInfo_eq_zero_iff P3).mp hcmi]
    simp only [condIndepDist,if_neg ht.ne']
    exact div_pos (mul_pos hx hy) ht
  obtain ⟨⟨W,z'⟩,hp,he⟩ := (positive_map P tr _).mp h
  simp only [tr,Prod.mk.injEq] at he
  refine ⟨W,z',?_,he.2.2,he.1,fun k => congrFun he.2.1 k⟩
  by_contra! h'
  exact hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (ProbDist.uniform.nonneg W) h')

/-- Vector coordinates on keys and messages may be centered at their
values for the zero seed and the zero input. The two equivalences absorb
the constant terms of the affine maps and any bijective relabeling. -/
structure Data where
  Seed : Type
  [seedFintype : Fintype Seed]
  [seedAdd : AddCommGroup Seed]
  [seedMod : Module F Seed]
  Key : Fin K → Type
  [keyFintype : ∀ k,Fintype (Key k)]
  [keyAdd : ∀ k,AddCommGroup (Key k)]
  [keyMod : ∀ k,Module F (Key k)]
  Msg : Fin K → Type
  [msgAdd : ∀ k,AddCommGroup (Msg k)]
  [msgMod : ∀ k,Module F (Msg k)]
  pk : ∀ k,Key k ≃ S.KeyAlph k
  pm : ∀ k,Msg k ≃ S.MsgAlph k
  T : ∀ k,Seed →ₗ[F] Key k
  A : ∀ k,(Fin L → F) →ₗ[F] Msg k
  B : ∀ k,Key k →ₗ[F] Msg k
  law : S.keyDist = ProbDist.uniform.map (fun u k => pk k (T k u))
  enc : ∀ k w a,S.enc k w (pk k a) = pm k (A k w + B k a)

attribute [instance] Data.seedFintype Data.seedAdd Data.seedMod Data.keyFintype Data.keyAdd Data.keyMod
  Data.msgAdd Data.msgMod

variable {S} (d : Data S)

def key (u : d.Seed) (k : Fin K) := d.pk k (d.T k u)
def feasible (k : Fin K) := (LinearMap.range ((d.B k).comp (d.T k))).comap (d.A k)

lemma anchor : 0 < S.keyDist.pmf (key d 0) := by
  rw [d.law]
  exact (positive_map _ _ _).mpr ⟨0,by simp [ProbDist.uniform];positivity,rfl⟩

lemma entropy (k) : S.keyEntropyRate k = (Module.finrank F (LinearMap.range (d.T k)) : ℝ)/L := by
  unfold ValidVLSAScheme.keyEntropyRate
  rw [← Hq_linearMap_uniform (d.T k)]
  unfold Hq
  rw [← H2_congr_equiv _ (d.T k) (d.pk k),d.law]
  unfold H2;rw [map_comp_eq];rfl
lemma card (k) : S.keySupportCard k =
    (Fintype.card F)^Module.finrank F (LinearMap.range (d.T k)) := by
  classical
  rw [← Module.card_eq_pow_finrank (K := F) (V := LinearMap.range (d.T k)),
    ← Finset.card_univ]
  unfold ValidVLSAScheme.keySupportCard
  rw [d.law,map_comp_eq]
  symm
  refine Finset.card_bij (fun u _ => d.pk k u.val) ?_ ?_ ?_
  · rintro ⟨_,u,rfl⟩ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((positive_map _ _ _).mpr
      ⟨u,by simp [ProbDist.uniform];positivity,rfl⟩).ne'⟩
  · exact fun _ _ _ _ h => Subtype.ext ((d.pk k).injective h)
  intro b hb
  have hp := lt_of_le_of_ne (ProbDist.nonneg _ b) (Finset.mem_filter.mp hb).2.symm
  obtain ⟨u,_,rfl⟩ := (positive_map _ _ _).mp hp
  exact ⟨⟨_,u,rfl⟩,Finset.mem_univ _,rfl⟩


lemma dim (k) : Module.finrank F (feasible d k) ≤ Module.finrank F (LinearMap.range (d.T k)) := by
  have ha : Function.Injective (d.A k) := by
    intro x y h
    apply validScheme_enc_injective I S k _ (anchor d)
    simp [key,d.enc,h]
  let u : feasible d k →ₗ[F] d.Msg k := (d.A k).comp (feasible d k).subtype
  have hu : Function.Injective u := fun _ _ h => Subtype.ext (ha h)
  have hsub : LinearMap.range u ≤ LinearMap.range ((d.B k).domRestrict (LinearMap.range (d.T k))) := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨v,hv⟩ := (show d.A k w.val ∈ LinearMap.range ((d.B k).comp (d.T k)) from w.property)
    exact ⟨⟨d.T k v,⟨v,rfl⟩⟩,hv⟩
  rw [← LinearMap.finrank_range_of_inj hu]
  exact (Submodule.finrank_mono hsub).trans (LinearMap.finrank_range_le _)

lemma primal : PrimalSubspaceCond I (feasible d) := by
  intro U
  obtain ⟨W,z,hz,hF,hG,he⟩ := transcript S _ (anchor d) U
  rw [d.law] at hz
  obtain ⟨u,_,rfl⟩ := (positive_map _ _ _).mp hz
  refine ⟨W,fun k => ?_,hF,hG⟩
  have hk := he k
  simp only [key,d.enc,map_zero,add_zero] at hk
  have ht := (d.pm k).injective hk
  exact ⟨-u,by rw [map_neg,LinearMap.comp_apply];exact (eq_neg_of_add_eq_zero_left ht).symm⟩

include d in
theorem converse : S.keyEntropyRate ∈ I.R_lin_single L := by
  let r (k) := Module.finrank F (feasible d k)
  have hr (k) : r k ≤ L := by simpa [r] using Submodule.finrank_le (feasible d k)
  have hh := (prop_foundations_d_primal_dual I S.hL r hr).1.mpr
    ⟨feasible d,fun _ => le_rfl,primal d⟩
  obtain ⟨x,hx,h⟩ := hh
  refine ⟨x,hx,fun k => (h k).trans ?_⟩
  rw [entropy d]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (dim d k)) (by positivity)

def masking (s : DetSection I L) (hs : s.IsLinear) : Data (sectionToScheme I s) where
  Seed := Matrix (Fin N) (Fin L) F
  Key := fun _ => Fin L → F
  Msg := fun _ => Fin L → F
  pk := fun _ => Equiv.refl _
  pm := fun _ => Equiv.refl _
  T := fun k => { toFun := fun u => s.toFun u k
                  map_add' := fun u v => congrFun (hs.1 u v) k
                  map_smul' := fun c u => congrFun (hs.2 c u) k }
  A := fun _ => LinearMap.id
  B := fun _ => LinearMap.id
  law := rfl
  enc := fun _ _ _ => rfl

theorem operational (I : VLSAInstance F M N K) (L : ℕ) :
    I.R_lin_single L = {R | ∃ S : ValidVLSAScheme I L, Nonempty (Data S) ∧
      ∀ k,S.keyEntropyRate k ≤ R k} := by
  ext R
  constructor
  · rintro ⟨_,⟨s,hs,rfl⟩,h⟩
    exact ⟨_,⟨masking s hs⟩,fun k => (sectionToScheme_keyEntropyRate I s k).trans_le (h k)⟩
  rintro ⟨S,⟨d⟩,h⟩
  obtain ⟨x,hx,hh⟩ := converse d
  exact ⟨x,hx,fun k => (hh k).trans (h k)⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.AffineSchemes
