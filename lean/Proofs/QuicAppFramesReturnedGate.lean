import Proofs.QuicStreamOutDelivery

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)}

/-- The next stream observes the updated packet flags and reference count.
    The scheduler's report and stack stores preserve its admission inputs. -/
theorem DataView.returnedGate (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (result : u = reported b t q.wire.length) :
    GateValues b u q.gate := by
  subst u
  have state {v : Address} (hit : inside b.state v 8) :
      wordAt (reported b t q.wire.length) v = wordAt m v := by
    apply sameWord g.state hit
    intro a live
    refine (outsideReport ?_).trans (bank.state g live)
    exact (List.pairwise_cons.mp g.apart).1 _ (by simp) _ live
  have packet {v : Address} (hit : inside b.record v 8) :
      wordAt (reported b t q.wire.length) v = wordAt m v := by
    apply sameWord g.record hit
    intro a live
    refine (outsideReport ?_).trans (bank.record g live)
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) _ live
  have gate := h.gate g
  refine ⟨(packet (inside_offset g.record (d := 40) (by change 40+8 ≤ 160;decide) (by decide))).trans gate.flags,
    (packet g.usedRange).trans gate.used,
    (state (g.connectionRead (i := 2216) (by decide))).trans gate.count,
    (state (g.connectionRead (i := 2200) (by decide))).trans gate.capacity,
    (state (g.connectionRead (i := 2224) (by decide))).trans gate.flight,
    (state (g.connectionRead (i := 2232) (by decide))).trans gate.window,?_,gate.constant⟩
  refine Eq.trans ?_ gate.space
  apply sameWord g.args (g.requestRead (d := 16) (by decide))
  intro a live
  refine (outsideReport ?_).trans (bank.input g (by simp [Buffers.inputs]) live)
  exact (g.protectedRead (by simp [Buffers.inputs]) live).2.2.2.1

end Quic.StreamOut.Registered
