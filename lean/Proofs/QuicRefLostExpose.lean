import Expected.QuicRefLostPublic
import Proofs.QuicRefLostLossData

namespace Quic.RefLost.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamLost.Linked (entry childPC sites Incoming text)
open Quic.StreamLoss.Registered (Loan calleeSize Holds frameSize stackLimit)

set_option maxHeartbeats 3600000
set_option maxRecDepth 24000

variable {pr : Profile} {l : Load pr} {d : Children l} {p : Buffers}
variable {z : LossLink d} {orig m : Bytes} {off : Address} {w : Loan}
variable {q : StreamLost.Request} {a : Input orig p}


theorem Handoff.key (h : Handoff z a q m off w) (b : Bound d p) :
    h.data.key = lossKey pr p (stateBytes orig p) off q := by
  have addr : z.ranges.actualEntry = RangesAdd.Registered.linkedEntry pr +
      (p.entry - (linkMap pr).entry) := by
    rw [z.ranges.entryIdentity,z.callee,z.slide,d.shared,b.base,l.entryIdentity,b.entry]
    bv_omega
  have layout : streamBuffers z p off = streamLayout pr p off := by
    rw [streamBuffers,streamLayout,b.dest,b.ret,addr]
  unfold StreamLoss.Registered.Data.key
  dsimp only [Handoff.data]
  rw [h.stateNat,h.transfer.absolute,layout]
  rfl

end Quic.RefLost.Registered