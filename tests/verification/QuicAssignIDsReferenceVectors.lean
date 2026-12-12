import Proofs.QuicAssignIDsReference

open Quic.AssignIDs

-- Expected stream IDs follow RFC 9000 §§2.1, 4.6 and 19.11, with the
-- newest-first list order specified by the asm-quic layout.
def mixed : List Stream := [⟨1, none⟩, ⟨3, none⟩, ⟨2, some 8⟩, ⟨0, none⟩]

example : reference ⟨false, 0, 0, []⟩ = ⟨0, []⟩ := by decide

example : reference ⟨false, 3, 3, mixed⟩ = ⟨3, []⟩ := by decide

example : reference ⟨false, 3, 5, mixed⟩ = ⟨5, [⟨0, 12⟩, ⟨3, 16⟩]⟩ := by decide

example : reference ⟨true, 3, 8, mixed⟩ = ⟨6, [⟨0, 13⟩, ⟨3, 17⟩, ⟨1, 21⟩]⟩ := by decide

example : reference ⟨false, 1, 8, [⟨3, some 0⟩, ⟨2, some 1⟩]⟩ = ⟨1, []⟩ := by decide

example : reference ⟨true, 2^60-1, ⟨2^60, by decide⟩, mixed⟩ =
    ⟨2^60, [⟨0, 2^62-3⟩]⟩ := by decide

example : reference ⟨false, 2^60-1, ⟨2^60, by decide⟩, mixed⟩ =
    ⟨2^60, [⟨0, 2^62-4⟩]⟩ := by decide
