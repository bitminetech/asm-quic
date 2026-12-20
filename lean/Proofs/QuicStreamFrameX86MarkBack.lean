import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86MarkRun

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q} {t : Cpu}

structure AfterMark {os : OS} (a : Invocation os) (fit : representable a.b.q) (s : Cpu) : Prop where
  exitAt : ExitAt a s 467
  published : Published os.profile a.b fit (bytes a.initial.mem) (bytes s.mem)
  keep : Retained os.profile a.b fit (bytes s.mem) (saved a.initial)
  report : s.regs.r14 = a.b.report

theorem AtMark.back (h : AtMark a fit s) (e : Loaded l a)
    (w : MarkPost s t (resume a.b .elicit) (a.b.packet+40) (Elicit.mark a.b.q.gate.packetFlags.toBitVec)) :
    AfterMark a fit t := by
  have g := e.geometry
  obtain ⟨frame,mem⟩ := store_at e h.frame (.inl g.flagRange) w.store
  have effect := markEffect g mem (by
    intro i hi
    rw [byteView,byteAtAddress]
    exact w.flags i hi)
  have kept := h.keep.packet g effect.recordOnly
  have sp : t.regs.rsp = a.b.fp os.profile := by
    rw [w.regs]
    change s.regs.rsp + 8 = _
    rw [h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  have ambient := w.ambient
  simp only [Elicit.X86_64.ambient,Prod.mk.injEq] at ambient
  have same : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨ambient.2.2.2.2.2,ambient.1,ambient.2.1,ambient.2.2.1,ambient.2.2.2.1,ambient.2.2.2.2.1⟩
  exact ⟨⟨frame,w.live,w.pc,sp,same.trans h.ambient,kept.bank⟩,h.record.mark g effect,
    kept,by rw [w.regs];exact h.report⟩

end Quic.StreamFrame.X86_64
