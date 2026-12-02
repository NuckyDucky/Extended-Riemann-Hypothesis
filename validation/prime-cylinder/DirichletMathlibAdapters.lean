import CompactDirichletInterface

/-! The released Mathlib revision names these two parent projections. On the field
revision the same homomorphism laws are provided by instances. -/
theorem AddEquivClass.toAddHomClass {F A B : Type*} [Add A] [Add B] [EquivLike F A B]
    [AddEquivClass F A B] : AddHomClass F A B := inferInstance

theorem MulEquivClass.toMulHomClass {F M N : Type*} [Mul M] [Mul N] [EquivLike F M N]
    [MulEquivClass F M N] : MulHomClass F M N := inferInstance
