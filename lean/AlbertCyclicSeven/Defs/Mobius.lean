-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Algebra.Field.Basic

/-!
# The matrices of the transformations in Section 5

`T_s(t) = (s t + d) / (t + s)` has matrix `[[s, d], [1, s]]`, and the dilation `D(t) = c t` has
matrix `[[c, 0], [0, 1]]`.
-/

@[expose] public section

namespace AlbertCyclicSeven

variable {k : Type*} [Field k]

/-- The matrix `[[s, d], [1, s]]` of `T_s(t) = (s t + d) / (t + s)`. -/
def torusMatrix (d s : k) : Matrix (Fin 2) (Fin 2) k := !![s, d; 1, s]

/-- The matrix `[[c, 0], [0, 1]]` of the dilation `D(t) = c t`. -/
def dilationMatrix (c : k) : Matrix (Fin 2) (Fin 2) k := !![c, 0; 0, 1]

end AlbertCyclicSeven
