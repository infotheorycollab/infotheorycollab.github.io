import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.GaussianRotation

/-! Cited inputs for the sparse PCA Herglotz paper.

Each declaration here is a `Prop`-valued *statement* of a well-known published theorem. It is
never asserted: theorems that rely on it take it as an explicit hypothesis. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

/-- **Zero sets of nonzero polynomials are null.** For every nonzero real polynomial `g` in
`d` variables, the standard Gaussian measure of `{z : g(z) = 0}` is zero.  This is the classical
fact that the zero set of a nonzero polynomial has Lebesgue measure zero (see, e.g.,
R. Caron and T. Traynor, "The zero set of a polynomial," WSMR Report 05-02, Univ. Windsor,
2005; B. S. Mityagin, "The zero set of a real analytic function," Math. Notes 107 (2020)),
combined with the absolute continuity of the standard Gaussian law with respect to Lebesgue
measure. -/
def PolynomialZeroSetNull : Prop :=
  ∀ (d : ℕ) (g : MvPolynomial (Fin d) ℝ), g ≠ 0 →
    gaussVec d {z | MvPolynomial.eval z g = 0} = 0

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
