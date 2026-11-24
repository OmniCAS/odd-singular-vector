/-
Words in the negative generators of `F(4)` for `Challenge/F4Div.lean`:

* `wordF4Div l`: the product, in `U(F(4))`, of the generators of the list `l`;
* `wordF4Div_mem'`: it lies in `UminusF` when every generator of `l` is negative (`isNegF4Div`, a
  decidable copy of `IsNegF`);
* `wordF4Div_cons_smul`, `wordF4Div_nil_smul`: it acts on a module letter by letter.
-/
import OddSingularVector.Defs.F4Div
import OddSingularVector.F4.Basic

namespace OddSingularVector

universe u v

noncomputable section

variable {K : Type u} [Field K]

variable (K) in
/-- The product of the generators of a list, in `U(F(4))`. -/
def wordF4Div (l : List GenF) : UF4 K := (l.map (genF K)).prod

/-- `IsNegF` as a boolean function. -/
def isNegF4Div : GenF → Bool
  | .G (.T a b) => decide (b < a)
  | .G (.P _ _ _) => false
  | .G (.Q _ _ _) => true
  | .G (.Rp _) => false
  | .G (.Rm _) => true
  | .E => false
  | .F => true
  | .H => false
  | .V _ d => d

theorem isNegF4Div_spec (g : GenF) (h : isNegF4Div g = true) : IsNegF g := by
  rcases g with x | _ | _ | _ | ⟨_, d⟩
  · cases x <;> simp_all [isNegF4Div, IsNegF]
  all_goals simp_all [isNegF4Div, IsNegF]

theorem negF4Div_mem (g : GenF) (hg : IsNegF g) : genF K g ∈ UminusF K :=
  Algebra.subset_adjoin ⟨g, hg, rfl⟩

theorem wordF4Div_mem (l : List GenF) (hl : ∀ g ∈ l, IsNegF g) : wordF4Div K l ∈ UminusF K := by
  induction l with
  | nil => exact Subalgebra.one_mem _
  | cons g l ih =>
    simp only [wordF4Div, List.map_cons, List.prod_cons] at ih ⊢
    exact Subalgebra.mul_mem _ (negF4Div_mem g (hl g List.mem_cons_self))
      (ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))

theorem wordF4Div_mem' (l : List GenF) (hl : l.all isNegF4Div = true) :
    wordF4Div K l ∈ UminusF K :=
  wordF4Div_mem l fun g hg => isNegF4Div_spec g (List.all_eq_true.mp hl g hg)

variable {M : Type v} [AddCommGroup M] [Module (UF4 K) M]

theorem wordF4Div_cons_smul (g : GenF) (l : List GenF) (w : M) :
    wordF4Div K (g :: l) • w = genF K g • wordF4Div K l • w := by
  simp only [wordF4Div, List.map_cons, List.prod_cons, mul_smul]

theorem wordF4Div_nil_smul (w : M) : wordF4Div K [] • w = w := by
  simp only [wordF4Div, List.map_nil, List.prod_nil, one_smul]

end

end OddSingularVector
