import Proofs.QuicStreamFrameReaderResult
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ReaderInvoke

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q} {t : RAMMachine} {es : ReaderLog}

structure ReturnedReader (l : Load .linuxRV) (a : Invocation) (fit : representable a.b.q)
    (t : RAMMachine) (es : ReaderLog) : Prop where
  exitAt : ExitAt l a t 234
  reportTrace : ReaderReport readerModel a.b fit (bytes a a.initial) a.publicHeader es
  bound : es.length ≤ StreamRead.workBound (readerKey .linuxRV a.b fit)
  memory : ∃ prior, Setup .linuxRV a.b fit (bytes a a.initial) prior (saved a.initial) (stagedReader a.b.q fit) ∧
    LengthPair .linuxRV a.b fit prior ∧
    ReaderEffect a.b fit (bytes a a.initial) prior (bytes a t) (reg t .x10)
  arena : HasWord t 25 a.b.arena
  stream : HasWord t 18 a.b.stream
  request : HasWord t 20 a.b.request
  packet : HasWord t 21 a.b.packet
  output : HasWord t 19 a.b.output
  report : HasWord t 23 a.b.report
  count : HasWord t 24 (lengthValue a.b.q fit)
  total : HasWord t 22 (frameSize a.b.q fit)
  status : HasWord t 10 (reg t .x10)

theorem resumeReader (e : Loaded l a) (reach : reachesReader a.b.q fit)
    (h : BeforeReader l a fit s) {es : ReaderLog} :
    let u := callStep l.actualEntry (callOffset .reader) (a.b.child .payload) s
    AtReader a fit u → ReadBack a fit u t es → ReturnedReader l a fit t es := by
  intro u live back
  have g := e.geometry
  have act := h.active
  have savedWords := back.effect.saved g reach live.setup.original
  obtain ⟨pc,⟨⟨keep,ram⟩,_,_⟩,retains,present⟩ := back.abi
  rw [← readerLink e] at pc
  have f : CallFrame a t t :=
    ⟨fun r hr => (live.frame.regs r hr).trans (keep r (fun q => hr (.inl (.inl q)))),
      fun i hi => (live.frame.ram i hi).trans (ram i (.inl hi)),
      fun i hi => retains i (live.frame.retains i hi),.refl _⟩
  rw [resume,e.located.entry] at pc
  refine ⟨⟨⟨pc,f⟩,?_,savedWords⟩,back.report,back.bounded,
    ⟨bytes a u,live.setup,live.pair,back.effect⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have prev : HasWord u 2 _ := act.sp.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 25 _ := act.arena.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 18 _ := act.stream.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 20 _ := act.request.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 21 _ := act.packet.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 19 _ := act.output.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 23 _ := act.report.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 24 _ := h.count.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · have prev : HasWord u 22 _ := h.total.callKeep (by decide)
    unfold HasWord
    rw [if_neg (by decide),← keep _ (by simp [xreg,ScratchRegister])]
    exact prev
  · exact StreamRead.RISCV64.reg_known (m := t) (r := .x10) present

end Quic.StreamFrame.RISCV64
