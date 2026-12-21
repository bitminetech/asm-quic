import Proofs.QuicFramesOutAppSaved

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


variable {pub payload : Nat → Prop}

theorem DataView.stagedPacket (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) : PacketView b t q.app.packet := by
  intro i hi
  refine Eq.trans ?_ (h.packet i hi)
  exact congrArg UInt8.toBitVec (bank.record g (regionByte g.record hi))

theorem DataView.stagedHeaders (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (loans : Loans b (wordAt orig) pub payload) :
    Headers b t orig pub := by
  intro i live fit
  have bound : i+16 ≤ b.q.arena := fit.2.2
  have fixed := loans.headers i live
  have eq {d : Nat} := (h.appStable g bank).word (d := d) (prior := wordAt orig) (now := wordAt t) g
    (fun _ _ => rfl) (fun _ _ => rfl)
  unfold StreamRead.metadata
  rw [eq (d := i) (by omega) (fun j hj => fixed j (by omega)),
    eq (d := i+8) bound (fun j hj => by rw [Nat.add_assoc];exact fixed _ (by omega))]

end Quic.FramesOut.Registered
