import Mathlib.Data.Fintype.Card

/-- A right rack has bijective right translations and is right self-distributive. -/
def KMV524.IsRack {Q : Type} (mul : Q → Q → Q) : Prop :=
  (∀ y, Function.Bijective (fun x => mul x y)) ∧
    ∀ x y z, mul (mul x y) z = mul (mul x z) (mul y z)

/-- On a finite rack, positive words give the orbits of the right multiplication group. -/
def KMV524.Connected {Q : Type} (mul : Q → Q → Q) : Prop :=
  ∀ x y : Q, ∃ word : List Q, word.foldl mul x = y

/-- The right translations indexed by the members of an R-clique commute on Q. -/
def KMV524.IsRClique {Q : Type} (mul : Q → Q → Q) (C : Finset Q) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, ∀ x, mul (mul x a) b = mul (mul x b) a

/-- An inclusion-maximal R-clique. -/
def KMV524.IsMaximalRClique {Q : Type} (mul : Q → Q → Q) (C : Finset Q) : Prop :=
  KMV524.IsRClique mul C ∧
    ∀ D : Finset Q, KMV524.IsRClique mul D → C ⊆ D → D = C

/-- Problem 5.24 of Kauffman, Mukherjee and Vojtěchovský (arXiv:2504.09368v1). -/
def wishpool_target_prop : Prop :=
  ∃ (Q : Type) (finiteQ : Fintype Q) (mul : Q → Q → Q) (C : Finset Q),
    KMV524.IsRack mul ∧ KMV524.Connected mul ∧ KMV524.IsMaximalRClique mul C ∧
      ¬ (C.card ∣ @Fintype.card Q finiteQ)
