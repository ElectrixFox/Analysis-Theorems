import Mathlib

structure MyGroup (G : Type u) where
  op : G → G → G
  assoc : ∀ f g h : G, op (op g f) h = op g (op f h)
  exists_identity : ∃ e : G, ∀ g : G, op e g = g ∧ op g e = g
  exists_inverses : ∃ e : G, (∀ g : G, op e g = g ∧ op g e = g) ∧ ∀ g : G, ∃ h : G, op g h = e ∧ op h g = e

structure MyAbelianGroup (G : Type u) extends MyGroup G where
  comm : ∀ g h : G, op g h = op h g

theorem MyGroup.closure {G : Type u} (γ : MyGroup G) (f g : G) : ∃ x : G, x = γ.op f g := ⟨_, rfl⟩

variable {G : Type u} (γ : MyGroup G)
