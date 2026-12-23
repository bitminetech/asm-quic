namespace Crypto.Function

variable {α β : Type} [DecidableEq α]

def update (f : α → β) (i : α) (x : β) (j : α) := if j = i then x else f j

@[simp] theorem update_self (f : α → β) (i : α) (x : β) : update f i x i = x := by
  simp [update]

@[simp] theorem update_of_ne {j i : α} (h : j ≠ i) (f : α → β) (x : β) :
    update f i x j = f j := by
  simp [update, h]

end Crypto.Function
