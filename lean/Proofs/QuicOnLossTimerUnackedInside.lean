import Proofs.QuicOnLossTimerBinding
import Proofs.QuicOnLossTimerSaving
import Proofs.QuicOnLossTimerUnackedGeometry
import Proofs.QuicOnLossTimerSentAgreement
import Proofs.QuicStreamFreeSaved

namespace Quic.OnLossTimer.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (submem)

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000



open CryptoUnacked (callerBytes linkedSite stackRegion Public publicKey)


theorem Bound.unacked_inside (h : Bound l d p) (g : Geometry pr p) :
    inside (p.code pr) (d 8).actualCall (callerBytes pr).length := by
  have ok := (unackedFacts pr).2.2.2
  let op := unackedBlock pr
  have pc : (d 8).actualCall = op.1 + (d 8).slide := by
    rw [(d _).callIdentity,(h.links 8).2.1,(unackedFacts pr).2.2.1];rfl
  rw [pc]
  change inside (p.code pr) _ op.2.length
  change partOf pr op = true at ok
  let off := (op.1 - (linkMap pr).entry).toNat
  unfold partOf at ok
  obtain ⟨pos,fit,exactBytes⟩ := of_decide_eq_true ok
  have rel : op.1 + (d 8).slide = p.entry + BitVec.ofNat 64 off := by
    rw [(h.links 8).2.2,h.base,l.entryIdentity,h.entry]
    unfold off
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    bv_omega
  rw [rel]
  exact inside_offset g.code fit pos

end Quic.OnLossTimer.Registered
