import Proofs.QuicOnStreamWriteARM64Lookup

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem sub64 (x y : Address) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

theorem locator_cell (e : Loaded load a) :
    Cell os.profile a.b (frameBase a.b + 64) := by
  have eq : frameBase a.b + 64 = a.b.locator os.profile := by cases os <;> rfl
  rw [eq]
  exact ⟨Geometry.inStack e.geometry.outputFit,e.geometry.outputFit,
    subvalid e.geometry.scratch e.geometry.outputFit,e.geometry.locator.2.2⟩

theorem locator_addr (b : Buffers) (os : OS) :
    b.locator os.profile = frameBase b + 64 := by cases os <;> rfl

end Quic.OnStreamWrite.ARM64
