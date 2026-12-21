import Proofs.QuicAppFramesDelivery
namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)}


open Quic.HeapAlloc.Registered (inside_offset)

/-- Facts from the child traversal needed by the PING guard and the enclosing packet. -/
structure Retained (b : Buffers) (u : Bytes) (q : State) : Prop where
  flags : wordAt u (b.packet+40) = q.gate.packetFlags.toBitVec
  used : wordAt u (b.packet+48) = q.gate.referenceCount.toBitVec
  space : q.gate.spaceFlags = b.gate.spaceFlags
  count : wordAt u (b.connection+2216) = q.gate.sentCount.toBitVec
  capacity : wordAt u (b.connection+2200) = q.gate.sentCapacity.toBitVec
  flight : wordAt u (b.connection+2224) = q.gate.inFlight.toBitVec
  window : wordAt u (b.connection+2232) = q.gate.congestionWindow.toBitVec
  changed : ∀ i delta, q.changed i = some delta → ∃ x ∈ b.slots, x.index = i

theorem DataView.retained (h : DataView p b orig m q []) (g : Geometry p b)
    (bank : Installed p b m t slots) (result : u = reported b t q.wire.length) :
    Retained b u q := by
  subst u
  have state {v : Address} (hit : inside b.state v 8) :
      wordAt (reported b t q.wire.length) v = wordAt m v := by
    apply sameWord g.state hit
    intro a live
    refine (outsideReport ?_).trans (bank.state g live)
    exact (List.pairwise_cons.mp g.apart).1 _ (by simp) _ live
  have pkt (i : Nat) (fit : i+8 ≤ 160) :
      wordAt (reported b t q.wire.length) (b.packet+BitVec.ofNat 64 i) =
        wordAt m (b.packet+BitVec.ofNat 64 i) := by
    apply sameWord g.record (inside_offset g.record fit (by decide))
    intro a live
    exact (outsideReport ((List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _
      (by simp) _ live)).trans (bank.record g live)
  have conn (i : Nat) (fit : i+8 ≤ 2520) := state (g.connectionRead fit)
  exact ⟨(pkt 40 (by decide)).trans h.gate.flags,(pkt 48 (by decide)).trans h.gate.used,
    h.gate.constant,(conn 2216 (by decide)).trans h.gate.count,
    (conn 2200 (by decide)).trans h.gate.capacity,(conn 2224 (by decide)).trans h.gate.flight,
    (conn 2232 (by decide)).trans h.gate.window,fun i d eq => (h.changed i d eq).1⟩

end Quic.AppFrames.Registered
