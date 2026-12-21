import Proofs.QuicConnTellAllowance

namespace Quic.ConnTell.Registered

variable {q : Request} {c : Cursor} {x : Stream} {xs : List Stream}

theorem Valid.head (h : Valid q c (x :: xs)) :
    StreamTell.Registered.Valid (call q x) (prepare c x) := by
  have sound := h.valid x (by simp)
  have enough := h.accounted
  rw [List.flatMap_cons,List.length_append] at enough
  refine ⟨h.count,h.aligned,h.peerLimit,?_,h.streams,sound.acked,
    ⟨h.windows.1,h.windows.2,sound.credit,h.credit⟩,sound.ordered,sound.extent,?_⟩
  · exact Nat.le_trans (Nat.le_add_right _ _) h.peerDone
  · change c.credit.consumed.toNat + (payload x).length ≤ c.credit.advertised.toNat
    omega

theorem Valid.tail (h : Valid q c (x :: xs)) :
    Valid q (advance (StreamTell.reference (call q x) (prepare c x))) xs := by
  let s := prepare c x
  let out := StreamTell.reference (call q x) s
  have budget : Budget.Holds out (xs.flatMap payload).length (xs.map peer).sum := by
    apply Budget.referenceOK
    refine ⟨?_,h.credit.2,?_⟩
    · have acc := h.accounted
      rw [List.flatMap_cons,List.length_append] at acc
      exact acc
    · simpa only [List.map_cons,List.sum_cons] using h.peerDone
  have step : StreamTell.Preserved (call q x) s out :=
    StreamTell.conservation (call q x) s h.aligned h.peerLimit rfl rfl
  refine ⟨?_,step.aligned,step.limit.2,budget.slots,h.streams,h.windows,
    ⟨Nat.le_trans (Nat.le_add_right _ _) budget.accounted,budget.bounded⟩,
    budget.accounted,fun y mem => h.valid y (List.mem_cons_of_mem _ mem)⟩
  change 24 + out.count ≤ q.extent
  rcases step.fits with same|ok
  · rw [same];exact h.count
  · exact Nat.le_trans (Nat.le_add_right _ _) ok

theorem Valid.announced (h : Valid q c xs) (fit : 216 ≤ room q c) : Valid q (announce c) xs := by
  refine ⟨?_,?_,h.peerLimit,h.peerDone,h.streams,h.windows,⟨h.credit.1,h.credit.2⟩,h.accounted,h.valid⟩
  · change 24 + (c.count + 216) ≤ q.extent
    unfold room Room.available at fit
    omega
  · change (c.count + 216) % 8 = 0
    have := h.aligned
    omega

end Quic.ConnTell.Registered
