import Proofs.QuicStreamTellExactWitness
import Proofs.QuicStreamTellArena
import Expected.QuicStreamTellMachine
import Proofs.QuicStreamTellWitness
import Proofs.QuicStreamTellBlockedWitness

namespace Quic.StreamTell.Registered
open Quic.Put24.Contract (Profile)

theorem examples (p : Profile) : Examples p := by
  intro v
  obtain ⟨edge,resolved,placed,geo⟩ := Example.linked p
  constructor
  · obtain ⟨valid,h,tag⟩ := Example.witness p v
    exact ⟨_,_,_,_,_,edge,rfl,rfl,resolved,placed,geo,valid,h.pending,h.unassigned,h.localStream,tag,h.unchanged⟩
  constructor
  · obtain ⟨valid,h,zero⟩ := Example.Blocked.witness p v
    have ok : Opening (if v then .peer else .assigned) := by cases v <;> simp [Opening]
    have eq := entered h ok
    rw [if_pos (by rw [zero];decide)] at eq
    refine ⟨_,_,_,_,_,edge,rfl,rfl,resolved,placed,geo,valid,(openingConditions h ok).1,?_,zero,eq⟩
    cases v <;> exact h.2
  · obtain ⟨valid,h⟩ := Example.Exact.witness p v
    exact ⟨_,_,_,_,_,edge,rfl,rfl,resolved,placed,geo,valid,h⟩

end Quic.StreamTell.Registered
