import Expected.QuicFrameAckExamples
import Proofs.QuicFrameAckExampleState

namespace Quic.FrameAck.Registered.Example
open Quic.Put24.Contract (Profile)
open Quic.Baseline (Address)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem witness (p : Profile) (s : Bool) (j : Mode) :
    ExampleAt p (if s then 47 else 24) (expected j) := by
  obtain ⟨edge,res,loc,g⟩ := linked p
  obtain ⟨nested,place⟩ := childLinked p
  refine ⟨parent p,calls p,layout p,mem j s,pkt j,incoming p,child p,
    OnAck.Registered.Example.calls p,batch j,OnAck.Registered.Example.detector,
    edge,rfl,rfl,res,loc,g,?_,valid p j s,decoded j,?_,childLayout p,nested,place,
    OnAck.Registered.Example.childGeometry p,owner p j s⟩
  · change (0x1004000 : Address).toNat+10 < 2^64;decide
  · change mem j s 0x10005e0 = _
    cases s <;> cases j <;> decide +kernel

theorem examples (p : Profile) : Examples p :=
  fun s => ⟨witness p s .simple,witness p s .multiple,witness p s .cut,witness p s .bad,
    witness p s .high⟩

end Quic.FrameAck.Registered.Example
