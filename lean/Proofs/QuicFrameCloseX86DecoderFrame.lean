import Proofs.QuicFrameCloseX86DecoderGrant
import Expected.QuicFrameCloseX86Children
import Proofs.QuicFrameCloseDecoderResult
import Proofs.QuicV3X86_64Equal
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



open Quic.Lookup (atByte)

theorem spillAfterDecode (e : Loaded load a) (h : DecoderReady a s)
    (diff : Change a.b os.profile (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase a.b) (saved a) (bytes t.mem) := by
  intro j hj
  rw [diff.saved e.geometry (save_cell e j hj)]
  · exact h.held.spill _ hj
  rw [save_address e _ hj,e.geometry.output.2.1]
  change j < 4 at hj

  right
  have off : outputAt os.profile = 0 := by cases os <;> rfl
  have size : Registered.frame os.profile = 72 := by cases os <;> rfl
  have hi := e.geometry.fp_nat
  have lo := e.geometry.below
  unfold writable at lo
  unfold saveBase
  rw [frame_eq _ os]
  simp only [buffers, BitVec.toNat_add, show (40 : Address).toNat = 40 by rfl]
  omega

theorem decoderFrame (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s)
    (abi : Quic.V3.X86_64.ABI (decoderInvocation e d h) t)
    (outside : Quic.V3.X86_64.Frame (decoderInvocation e d h) t) :
    Control a (original a) t := by
  have g := e.geometry
  have c := h.held
  have diff : Change a.b os.profile (bytes s.mem) (bytes t.mem) := by
    intro v no
    change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat
    rw [Quic.StreamAdvance.X86_64.bytes_address,Quic.StreamAdvance.X86_64.bytes_address]
    exact congrArg UInt8.ofBitVec (outside v no)
  have framed : Framed a t := by
    apply c.frame.extend

    intro v no
    exact outside v (fun hit => no (.inr (submem (outputInside g) hit)))
  obtain ⟨live,pc,sp,ambient,keep⟩ := abi

  have restored : t.regs.rsp = frameBase a.b := by
    change t.regs.rsp = s.regs.rsp + 8 at sp
    rw [sp,h.sp]
    bv_omega
  refine ⟨framed,diff.view g c.view,spillAfterDecode e h diff,live,
    ambient.trans c.ambient,⟨?_,?_⟩,restored,?_,?_,?_⟩
  · exact (keep .r14 (by simp [Quic.HeapAlloc.X86_64.preserved])).trans c.reserved.1
  · exact (keep .r15 (by simp [Quic.HeapAlloc.X86_64.preserved])).trans c.reserved.2
  · exact (keep .rbx (by simp [Quic.HeapAlloc.X86_64.preserved])).trans c.state
  · exact (keep .rbp (by simp [Quic.HeapAlloc.X86_64.preserved])).trans c.now
  · exact (keep .r12 (by simp [Quic.HeapAlloc.X86_64.preserved])).trans c.request

end Quic.FrameClose.X86_64
