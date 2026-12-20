import Proofs.QuicStreamFrameReaderResult
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ReaderInvoke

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

open Quic.StreamAdvance.ARM64 (MemoryFrame)
variable {fit : representable a.b.q} {t : Arm64.State} {es : ReaderLog}

structure ReturnedReader {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) (es : ReaderLog) : Prop where
  exitAt : ExitAt a t 308
  reportTrace : ReaderReport (readerModel os) a.b fit (bytes a.initial.mem) a.publicHeader es
  bound : es.length ≤ StreamRead.workBound (readerKey os.profile a.b fit)
  memory : ∃ prior, Setup os.profile a.b fit (bytes a.initial.mem) prior (saved a.initial) (stagedReader a.b.q fit) ∧
    LengthPair os.profile a.b fit prior ∧
    ReaderEffect a.b fit (bytes a.initial.mem) prior (bytes t.mem) (reg t 0)
  arena : reg t 27 = a.b.arena
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  output : reg t 21 = a.b.output
  report : reg t 25 = a.b.report
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit

theorem resumeReader (e : Loaded l a) (reach : reachesReader a.b.q fit)
    (h : BeforeReader a fit s) {es : ReaderLog} :
    let u := invoke a.b .reader s
    AtReader a fit u → ReadBack a fit u t es → ReturnedReader a fit t es := by
  intro u live back
  have g := e.geometry
  have act := h.active
  have savedWords := back.effect.saved g reach live.setup.original
  obtain ⟨pc,running,sp,⟨regs,core,perms,_⟩,reads⟩ := back.abi
  rw [← readerLink e] at pc
  have outside (v : Address) (away : ¬ Writable os.profile a.b v) :
      t.mem.read8 v = u.mem.read8 v := by
    have same := back.effect.notWritten g reach v (fun hit => away (.inr (.inl hit)))
    rw [byteAtAddress,byteAtAddress] at same
    exact congrArg UInt8.toBitVec same
  have f : Framed a t := live.frame.extend ⟨outside,fun v => congrFun perms v,reads⟩
  have ambient : t.vregs = a.initial.vregs ∧ reg t 18 = reg a.initial 18 :=
    ⟨(congrArg (fun q : Arm64.State => q.vregs) core).trans act.vectors,
      (regs 18 (by decide)).trans act.platform⟩
  refine ⟨⟨f,running,pc,sp.trans act.sp,ambient,savedWords⟩,back.report,back.bounded,
    ⟨bytes u.mem,live.setup,live.pair,back.effect⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (regs 27 (by decide)).trans act.arena
  · exact (regs 20 (by decide)).trans act.stream
  · exact (regs 22 (by decide)).trans act.request
  · exact (regs 23 (by decide)).trans act.packet
  · exact (regs 21 (by decide)).trans act.output
  · exact (regs 25 (by decide)).trans act.report
  · exact (regs 26 (by decide)).trans h.count
  · exact (regs 24 (by decide)).trans h.total

end Quic.StreamFrame.ARM64
