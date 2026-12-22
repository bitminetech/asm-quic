namespace Crypto

theorem congrArg₂ {α : Sort _} {β : Sort _} {γ : Sort _} (f : α → β → γ) {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : f a b = f a' b' := by cases ha; cases hb; rfl

theorem ite_apply {α : Sort _} {β : Sort _} (p : Prop) [Decidable p] (f g : α → β) (x : α) :
    (if p then f else g) x = (if p then f x else g x) := by split <;> rfl

end Crypto
