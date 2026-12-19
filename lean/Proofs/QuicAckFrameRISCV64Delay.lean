import Proofs.QuicAckFrameDelay
import Proofs.QuicAckFrameRISCV64Accum

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

variable {bs : List UInt8}

theorem one_lui (e : Loaded l a) (h : At (a := a) l s 190) :
    Runs a [observe (address l.actualEntry 190) 190 s] s
        (regStep l.actualEntry 190 s 5 1073741824) ∧
      At (a := a) l (regStep l.actualEntry 190 s 5 1073741824) 194 := by
  apply one_reg e h (by decide) (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (instructionAt 190)) =
      .UTYPE (262144,r 5,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 5 (validReg _ (by decide)) _]
  rfl

theorem Accum.steady (q : Accum a x i n bs s) (f : Steady s t)
    (mem : bytes a t = bytes a s) (next : HasWord t 10 (dest a.b (x.start+bs.length))) :
    Accum a x i n bs t := by
  refine ⟨⟨⟨?_,?_,f.sp q.cursor.sp,?_,?_,?_⟩,?_,?_⟩,?_,next⟩
  · rw [mem];exact q.cursor.saved
  · rw [mem];exact q.cursor.stable
  · exact (f .x9 (by simp [ScratchRegister])).trans q.cursor.state
  · exact (f .x18 (by simp [ScratchRegister])).trans q.cursor.request
  · exact (f .x20 (by simp [ScratchRegister])).trans q.cursor.answer
  · exact (f .x19 (by simp [ScratchRegister])).trans q.cursor.slot
  · exact (f .x21 (by simp [ScratchRegister])).trans q.cursor.left
  · rw [mem];exact q.pkt

end Quic.AckFrame.RISCV64
