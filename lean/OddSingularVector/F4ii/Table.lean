/-
Generated positions for `F(4)` with the Borel subalgebra of row (ii) (by
`scripts/exceptional/gen_f4ii_tables.py` of the project). Nothing here is trusted: every property that is
used is checked by the kernel in `F4ii/Struct.lean`.

The structure constants are those of `F4/Table.lean` (indexed by the positions `posNF` of row (i)); only
the order of the positions changes. The 40 basis elements are numbered by decreasing (ii)-height
(`posListFii`), ties broken by the position of row (i); `posTabFii` is the new position of the basis
element at a position of row (i). The (ii)-height of a weight `(x1, x2, x3, h)` (coordinates
`(λ(T 0 0), λ(T 1 1), λ(T 2 2), λ(H))`, `δ = (0, 0, 0, 2)`) is `6 x1 + 2 x2 + x3 + h / 2`, the sum of its
coefficients in the simple roots `½(ε_1 - ε_2 - ε_3 - δ)`, `δ`, `ε_2 - ε_3`, `ε_3`. The positive generators
of row (ii) are the positions `0, …, 17`, the Cartan elements `T 0 0`, `T 1 1`, `T 2 2`, `H` the positions
`18, 19, 20, 21`, the lowering generators the positions `22, …, 39`.
-/
import OddSingularVector.Defs.F4

namespace OddSingularVector

/-- The basis elements in the order of the positions of row (ii). -/
def posListFii : List GenF := [
    .G (.P 0 1 (by decide)), .G (.P 0 2 (by decide)), .G (.Rp 0),
    .V ![true, true, true] false, .G (.T 0 2), .V ![true, true, false] false,
    .G (.T 0 1), .V ![true, true, true] true, .V ![true, false, true] false,
    .G (.P 1 2 (by decide)), .V ![true, true, false] true, .V ![true, false, false] false,
    .G (.Rp 1), .V ![true, false, true] true, .E,
    .G (.T 1 2), .G (.Rp 2), .V ![true, false, false] true,
    .G (.T 0 0), .G (.T 1 1), .G (.T 2 2),
    .H, .V ![false, true, true] false, .G (.T 2 1),
    .G (.Rm 2), .F, .V ![false, true, false] false,
    .G (.Rm 1), .V ![false, true, true] true, .V ![false, false, true] false,
    .G (.Q 1 2 (by decide)), .V ![false, true, false] true, .V ![false, false, false] false,
    .G (.T 1 0), .V ![false, false, true] true, .G (.T 2 0),
    .V ![false, false, false] true, .G (.Rm 0), .G (.Q 0 2 (by decide)),
    .G (.Q 0 1 (by decide))]

/-- The position for row (ii) of the basis element at the position `n` of row (i) (index `n`). -/
def posTabFii : List ℕ := [
    14, 3, 5, 0, 8, 1, 22, 11, 9, 2, 26, 4, 12, 29, 6, 15, 16, 32, 18, 19,
    20, 21, 33, 23, 24, 7, 35, 27, 10, 30, 37, 13, 38, 28, 17, 39, 31, 34, 36, 25]

end OddSingularVector
