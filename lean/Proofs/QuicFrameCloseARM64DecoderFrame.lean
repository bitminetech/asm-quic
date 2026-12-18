import Proofs.QuicFrameCloseARM64DecoderGrant
import Expected.QuicFrameCloseARM64Children
import Proofs.QuicFrameCloseDecoderResult
import Proofs.QuicV3ARM64Equal
namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open Quic.Lookup (atByte)

theorem spillAfterDecode (e : Loaded load a) (h : DecoderReady a s)
    (diff : Change a.b os.profile (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase a.b) (saved a) (bytes t.mem) := by
  intro j hj
  rw [diff.saved e.geometry (save_cell e j hj)]
  · exact h.held.spill _ hj
  rw [save_address e _ hj,e.geometry.output.2.1]
  change j < 8 at hj
  left
  have off : outputAt os.profile = 64 := by cases os <;> rfl
  unfold saveBase
  rw [frame_eq _ os]
  unfold buffers
  omega

theorem decoderFrame (e : Loaded load a) (d : DecoderLease a) (h : DecoderReady a s)
    (abi : Quic.V3.ARM64.ABI (decoderInvocation e d h) t)
    (outside : Quic.V3.ARM64.Frame (decoderInvocation e d h) t) :
    Control a (original a) t := by
  have g := e.geometry
  have c := h.held
  have diff : Change a.b os.profile (bytes s.mem) (bytes t.mem) := by
    intro v no
    change Quic.StreamAdvance.ARM64.bytes t.mem v.toNat = Quic.StreamAdvance.ARM64.bytes s.mem v.toNat
    rw [Quic.StreamAdvance.ARM64.bytes_address,Quic.StreamAdvance.ARM64.bytes_address]
    exact congrArg UInt8.ofBitVec (outside.1 v no)
  have framed : Framed a t := by
    apply c.frame.extend
    refine ⟨?_,outside.2.1,outside.2.2⟩
    intro v no
    exact outside.1 v (fun hit => no (.inr (submem (outputInside g) hit)))
  obtain ⟨live,pc,sp,ambient,keep⟩ := abi

  refine ⟨framed,diff.view g c.view,spillAfterDecode e h diff,live,
    (congrArg Prod.fst ambient).trans c.vector,
    (congrArg (fun z => z.2.1) ambient).trans c.thread,
    (congrArg (fun z => z.2.2.1) ambient).trans c.fpsr,
    ⟨?_,?_,?_,?_,?_,rfl⟩,
    sp.trans c.sp,?_,?_,?_⟩
  · exact (keep 18 (by decide) (by decide)).trans c.reserved.1
  · exact (keep 25 (by decide) (by decide)).trans c.reserved.2.1
  · exact (keep 26 (by decide) (by decide)).trans c.reserved.2.2.1
  · exact (keep 27 (by decide) (by decide)).trans c.reserved.2.2.2.1
  · exact (keep 28 (by decide) (by decide)).trans c.reserved.2.2.2.2.1
  · exact (keep 19 (by decide) (by decide)).trans c.state
  · exact (keep 20 (by decide) (by decide)).trans c.now
  · exact (keep 21 (by decide) (by decide)).trans c.request

end Quic.FrameClose.ARM64
