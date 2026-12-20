import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86AddRun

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

structure AfterAdd {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) : Prop where
  exitAt : ExitAt a t 458
  record : Recorded os.profile a.b fit (bytes a.initial.mem) (bytes t.mem)
  keep : Retained os.profile a.b fit (bytes t.mem) (saved a.initial)
  packet : t.regs.rbx = a.b.packet
  report : t.regs.r14 = a.b.report
  direction : t.flags.df = false

theorem AtAdd.back (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a)
    (run : AddRef.X86_64.Run (a.b.child .append) s t) : AfterAdd a fit t := by
  have g := e.geometry
  have grant := h.granted e z
  obtain ⟨write,frame⟩ := h.effect e z run
  have saved := h.stage.keep.packet g frame
  have record := h.stage.ready.append g write frame
  have abi : AddRef.X86_64.returned := (addVerified os).callingConvention.2
  obtain ⟨pc,sp,live,regs,ambient⟩ := abi _ _ _ grant run
  have f : Framed a t := by
    apply h.frame.extend
    intro v away
    have same := frame v (fun hit => away (.inl hit))
    rw [byteAtAddress,byteAtAddress] at same
    exact congrArg UInt8.toBitVec same
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  simp only [AddRef.X86_64.nonvolatile,AddRef.X86_64.ambient,Prod.mk.injEq] at regs ambient
  have same : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient s := by
    simp only [Quic.HeapFree.X86_64.ambient,Prod.mk.injEq]
    exact ⟨ambient.2.2.2.2.2,ambient.1,ambient.2.1,ambient.2.2.1,ambient.2.2.2.1,ambient.2.2.2.2.1⟩
  exact ⟨⟨f,live,pc.trans h.link,top,same.trans h.ambient,saved.bank⟩,record,saved,
    regs.1.trans h.packet,regs.2.2.2.2.1.trans h.report,ambient.2.2.2.2.2.trans h.direction⟩

end Quic.StreamFrame.X86_64
