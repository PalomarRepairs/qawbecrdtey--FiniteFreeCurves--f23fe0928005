module

public import FiniteFreeCurves.Convolution.Covariance
public import Walsh.Statement

@[expose] public section

/-!
# Real-rootedness of the output: the consumer of Walsh's theorem

Walsh's theorem, `FiniteFree.RealRooted.conv` in `Walsh/Statement.lean`, says that the
convolution of two real-rooted polynomials of degree `n` is real-rooted. This is the only
file of the main library that imports the subproject's statement (book §3.4.1); it restates
the theorem in the forms the rest of the library uses, for root vectors: `P_α ⊞[n] P_β`
is real-rooted (`realRooted_rootPoly_conv`), so it is `P_γ` for its sorted root vector `γ`
(`rootPoly_sortedRoots_conv`, `exists_rootPoly_conv`). Every consumer of Walsh's theorem
downstream goes through these declarations.
-/

open Polynomial

namespace FiniteFree

variable {n : ℕ}

/-- Root-vector form of Walsh's theorem: `P_α ⊞[n] P_β` is real-rooted. -/
theorem realRooted_rootPoly_conv (α β : Fin n → ℝ) : RealRooted (rootPoly α ⊞[n] rootPoly β) :=
  (realRooted_rootPoly α).conv (realRooted_rootPoly β) (natDegree_rootPoly α)
    (natDegree_rootPoly β)

/-- `P_α ⊞[n] P_β` is the root polynomial of its own sorted root vector. -/
theorem rootPoly_sortedRoots_conv (α β : Fin n → ℝ) :
    rootPoly (sortedRoots n (rootPoly α ⊞[n] rootPoly β)) = rootPoly α ⊞[n] rootPoly β :=
  rootPoly_sortedRoots (monic_rootPoly_conv α β) (natDegree_rootPoly_conv α β)
    (realRooted_rootPoly_conv α β)

/-- Root-vector form of Walsh's theorem: the convolution of two root polynomials is a root
polynomial. -/
theorem exists_rootPoly_conv (α β : Fin n → ℝ) :
    ∃ γ : Fin n → ℝ, rootPoly α ⊞[n] rootPoly β = rootPoly γ :=
  ⟨_, (rootPoly_sortedRoots_conv α β).symm⟩

end FiniteFree
