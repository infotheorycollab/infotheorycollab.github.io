import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.ProjectionValues
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.BinaryFactor
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.RationalArc

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
open MvPolynomial ArcBounds
open scoped BigOperators Matrix IntermediateField
set_option maxHeartbeats 1800000
noncomputable section
variable {F : Type} [Field F] {L d : ℕ}
    {f : Fin 3 → Binary F} {Q : Plane F} {p : Fin 3 → F}

lemma projects_of_chart (e : Equiv.Perm (Fin 3)) (hp : p (e 0) ≠ 0)
    {h : Binary F} (hu : h ∣ difference f p e 1) (hv : h ∣ difference f p e 2) :
    Projects f p h := by
  have hd (i : Fin 3) : h ∣ f i - C (p i / p (e 0))*f (e 0) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    fin_cases j
    · simp [hp]
    · exact hu
    · exact hv
  intro i j
  have he := dvd_sub (dvd_mul_of_dvd_right (hd i) (C (p j))) (dvd_mul_of_dvd_right (hd j) (C (p i)))
  rw [mul_sub,mul_sub,← mul_assoc,← mul_assoc (C (p i)),← C_mul,← C_mul,
    show p j * (p i / p (e 0)) = p i * (p j / p (e 0)) by ring] at he
  simpa only [sub_sub_sub_cancel_right] using he

lemma positive_slope {g : RatFunc F} (hg : Transcendental F g) :
    0 < Module.finrank F⟮g⟯ (RatFunc F) := by
  rw [RatFunc.finrank_eq_max_natDegree]
  by_contra! h
  obtain ⟨c,hc⟩ := g.eq_C_iff.mpr ⟨by omega,by omega⟩
  apply hg
  exact ⟨Polynomial.X-Polynomial.C c,Polynomial.X_sub_C_ne_zero _,by
    rw [map_sub,Polynomial.aeval_X,Polynomial.aeval_C,hc];exact sub_self _⟩

theorem projected_order [IsAlgClosed F] (hQ : Defines f Q L) (hl : 2 ≤ L)
    (hf : ∀ i, (f i).IsHomogeneous L) (hb : Birational f) (hp : p ≠ 0) :
    ∃ h : Binary F, h ≠ 0 ∧ h.IsHomogeneous (mvPolyMult Q p) ∧
      mvPolyMult Q p < L ∧ Projects f p h := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  let e := Equiv.swap (0 : Fin 3) i
  have h0 : p (e 0) ≠ 0 := by simpa [e] using hi
  let U := difference f p e 1
  let V := difference f p e 2
  let g := value V / value U
  let c := algebraMap F (RatFunc F) (p (e 0)) / value (f (e 0))
  let x := c * value U
  let z : F⟮g⟯ := ⟨g,IntermediateField.mem_adjoin_simple_self F g⟩
  have hu := diff_ne hQ hl p e 1 (by decide)
  have hv := diff_ne hQ hl p e 2 (by decide)
  have hU := diff_hom hf p e 1
  have hV := diff_hom hf p e 2
  have hne := value_ne (hf (e 0)) (coordinate_ne hQ hl (e 0))
  have hne' := value_ne hU hu
  have hx : x ≠ 0 := mul_ne_zero (div_ne_zero
    ((map_ne_zero_iff _ (algebraMap F (RatFunc F)).injective).mpr h0) hne) hne'
  have hg : Transcendental F g := slope_transcendental hQ hl hf p e
  have hline := generic_ne hQ.1 hQ.2.1 e h0 hg z rfl
  have hbnd := order_bound hQ.1 hQ.2.1 hline hx (line_root e h0 hne hne' hQ z rfl)
    (generated e h0 hne hne' hb)
  have hpos := positive_slope hg
  obtain ⟨w,hw,hh,hwu,hwv⟩ := shared_factor hU hV hu hv (g := g) rfl
  obtain ⟨a,ha,ha',had⟩ := factor_degree hh hw (m := mvPolyMult Q p) (by omega)
  exact ⟨a,ha,ha',by omega,projects_of_chart e h0 (had.trans hwu) (had.trans hwv)⟩

variable {E : Type} [Field E] [Algebra F E] [IsAlgClosed E]

theorem geometric_orders (hQ : Defines (baseForms f E) (MvPolynomial.map (algebraMap F E) Q) (d+1))
    (hd : 1 ≤ d) (hf : ∀ i, (f i).IsHomogeneous (d+1)) (hb : Birational (baseForms f E)) :
    GeometricOrders E f Q d := by
  intro p hp _
  let φ := algebraMap F E
  have hn : φ ∘ p ≠ 0 := by
    intro hz;apply hp
    ext j; exact φ.injective ((congrFun hz j).trans (map_zero φ).symm)
  obtain ⟨h,hne,hh,hl,hp'⟩ := projected_order hQ (by omega) (fun i => (hf i).map φ) hb hn
  rw [mult_map] at hh hl
  exact ⟨h,hh,hne,by omega,hp'⟩

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.MovingLines
