import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive
open Quic.ShellReceive (Input Replies attempts growth)
open Quic.Put24.Contract (Profile)

variable {a : Profile} {p : Key} {w : Input} {past : Prefix} {off : Nat} {m t : Reader}

theorem Journal.position (h : Journal p w past off m t) :
    BitVec.ofNat 64 w.offset + BitVec.ofNat 64 (off-w.offset) = BitVec.ofNat 64 off := by
  have := h.priorEnd
  rw [← BitVec.ofNat_add,Nat.add_sub_of_le (by omega)]

theorem Journal.remaining (h : Journal p w past off m t) (g : Geometry .receive a p) :
    (BitVec.ofNat 64 p.extent - BitVec.ofNat 64 off).toNat = p.extent-off := by
  have := h.high
  have := g.endPtr
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem Journal.output {model : Model a} {s u : model.CPU} {env : Replies}
    (j : Journal p w past off (model.reader s) (model.reader u))
    (status : model.status u = some 0)
    (all : attempts p.extent w env = past) (pos : off = w.offset+w.used+growth past) :
    model.Output p s w env u := by
  refine ⟨status,j.header,j.offset,?_,j.prior,?_⟩
  · rw [j.used]
    simp only [ShellReceive.result,all]
    rw [show off-w.offset = w.used+growth past by omega]
  · rw [all];exact j.events

end Quic.ShellUDP.Receive
