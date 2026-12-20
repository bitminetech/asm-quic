import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64MarkRun

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q} {t : Arm64.State}

theorem AtMark.back (h : AtMark a fit s) (e : Loaded l a)
    (w : MarkPost s t (resume a.b .elicit) (a.b.packet+40) (Elicit.mark a.b.q.gate.packetFlags.toBitVec)) :
    ToReport a fit t := by
  have g := e.geometry
  obtain ⟨frame,mem⟩ := store_at e h.frame (.inl g.flagRange) w.store
  have effect := markEffect g mem (by
    intro i hi
    rw [byteView,byteAtAddress]
    exact w.flags i hi)
  have kept := h.keep.packet g effect.recordOnly
  have sp : t.sp = a.b.fp os.profile := by
    rw [w.sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  have vec : t.vregs = a.initial.vregs := (congrArg Arm64.State.vregs w.ambient).trans h.ambient.1
  refine ⟨⟨frame,w.live,w.pc,sp,⟨vec,?_⟩,kept.bank⟩,h.record.mark g effect,?_,?_,?_,w.status⟩
  · exact (w.regs 18 (by decide) (by decide)).trans h.ambient.2
  · exact (w.regs 25 (by decide) (by decide)).trans h.report
  · exact (w.regs 26 (by decide) (by decide)).trans h.count
  · exact (w.regs 24 (by decide) (by decide)).trans h.total

end Quic.StreamFrame.ARM64
