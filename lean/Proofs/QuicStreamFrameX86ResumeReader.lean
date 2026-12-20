import Proofs.QuicStreamFrameReaderResult
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ReaderInvoke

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

open Quic.StreamAdvance.X86_64 (MemoryFrame)
variable {fit : representable a.b.q} {t : Cpu} {es : ReaderLog}

structure ReturnedReader {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) (es : ReaderLog) : Prop where
  exitAt : ExitAt a t 333
  reportTrace : ReaderReport (readerModel os) a.b fit (bytes a.initial.mem) a.publicHeader es
  bound : es.length ≤ StreamRead.workBound (readerKey os.profile a.b fit)
  memory : ∃ prior, Setup os.profile a.b fit (bytes a.initial.mem) prior (saved a.initial) (stagedReader a.b.q fit) ∧
    LengthPair os.profile a.b fit prior ∧
    ReaderEffect a.b fit (bytes a.initial.mem) prior (bytes t.mem) (t.regs.rax)
  arena : t.regs.r15 = a.b.arena
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  output : t.regs.r12 = a.b.output
  report : t.regs.r14 = a.b.report
  direction : t.flags.df = false

theorem resumeReader (e : Loaded l a) (reach : reachesReader a.b.q fit)
    (h : BeforeReader a fit s) {es : ReaderLog} :
    let u := invoke a.b .reader s
    AtReader a fit u → ReadBack a fit u t es → ReturnedReader a fit t es := by
  intro u live back
  have g := e.geometry
  have act := h.active
  have savedWords := back.effect.saved g reach live.setup.original
  obtain ⟨pc,running,sp,frameEq,df,_⟩ := back.abi
  rw [← readerLink e] at pc
  have outside (v : Address) (away : ¬ Writable os.profile a.b v) :
      t.mem.read v = u.mem.read v := by
    have same := back.effect.notWritten g reach v (fun hit => away (.inr (.inl hit)))
    rw [byteAtAddress,byteAtAddress] at same
    exact congrArg UInt8.toBitVec same
  have f : Framed a t := live.frame.extend outside
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [sp,StreamRead.address,live.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    bv_omega
  have amb : Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient a.initial := by
    rw [← act.ambient]
    have same := congrArg (fun q : Cpu => (q.fsBase,q.gsBase,q.xmm,q.mxcsr,q.mmx)) frameEq
    exact Prod.ext (df.trans (show u.flags.df = s.flags.df from rfl)) same
  refine ⟨⟨f,running,pc,top,amb,savedWords⟩,back.report,back.bounded,
    ⟨bytes u.mem,live.setup,live.pair,back.effect⟩,?_,?_,?_,?_,?_,?_,df.trans act.direction⟩
  · exact (congrArg (fun q : Cpu => q.regs.r15) frameEq).trans act.arena
  · exact (congrArg (fun q : Cpu => q.regs.rbp) frameEq).trans act.stream
  · exact (congrArg (fun q : Cpu => q.regs.r13) frameEq).trans act.request
  · exact (congrArg (fun q : Cpu => q.regs.rbx) frameEq).trans act.packet
  · exact (congrArg (fun q : Cpu => q.regs.r12) frameEq).trans act.output
  · exact (congrArg (fun q : Cpu => q.regs.r14) frameEq).trans act.report

end Quic.StreamFrame.X86_64
