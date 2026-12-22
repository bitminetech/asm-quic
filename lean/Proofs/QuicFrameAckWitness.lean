import Expected.QuicFrameAckExamples
import Proofs.QuicFrameAckPaired

namespace Quic.FrameAck.Registered.Example
open Quic.Put24.Contract (Profile)
open Quic.Baseline (Address)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

theorem witness (p : Profile) (j : Mode) :
    ExampleAt p (expected j) := by
  obtain ⟨edge,res,loc,g⟩ := linked p
  obtain ⟨nested,place⟩ := childLinked p
  refine ⟨parent p,calls p,layout p,mem j false,mem j true,pkt j,incoming p,child p,
    OnAck.Registered.Example.calls p,batch j,OnAck.Registered.Example.detector,
    edge,rfl,rfl,res,loc,g,?_,valid p j false,valid p j true,decoded j,?_,?_,?_,?_,
    childLayout p,nested,place,
    OnAck.Registered.Example.childGeometry p,owner p j false,owner p j true,shared p j⟩
  · change (0x1004000 : Address).toNat+10 < 2^64;decide
  · change mem j false 0x10005e0 = 24;cases j <;> decide +kernel
  · change mem j true 0x10005e0 = 47;cases j <;> decide +kernel
  · change mem j false 0x1005080 = 0;cases j <;> decide +kernel
  · change mem j true 0x1005080 = 121;cases j <;> decide +kernel

theorem examples (p : Profile) : Examples p :=
  ⟨witness p .simple,witness p .multiple,witness p .cut,witness p .bad,
    witness p .high⟩

end Quic.FrameAck.Registered.Example
