import Proofs.QuicStreamFrameReaderArea
import Expected.QuicStreamFrameRISCV64ReaderMachine
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64ReaderArgs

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

open Quic.Put24.Contract (Profile)
variable {fit : representable a.b.q}

structure AtReader (a : Invocation) (fit : representable a.b.q) (s : RAMMachine) : Prop where
  frame : CallFrame a s s
  setup : Setup .linuxRV a.b fit (bytes a a.initial) (bytes a s) (saved a.initial) (stagedReader a.b.q fit)
  pair : LengthPair .linuxRV a.b fit (bytes a s)
  pc : s.regs.get? .PC = some (a.b.child .payload)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  arg0 : HasWord s 10 (a.b.stream)
  arg1 : HasWord s 11 (a.b.arena)
  arg2 : HasWord s 12 (localPtr .linuxRV a.b 80)
  arg3 : HasWord s 13 (localPtr .linuxRV a.b 96)
  arg4 : HasWord s 14 (a.b.output)
  link : s.regs.get? .x1 = some (StreamRead.continuation (a.calls (readerSite .linuxRV)))

theorem readerLink (e : Loaded l a) :
    resume a.b .reader = StreamRead.continuation (a.calls (readerSite .linuxRV)) :=
  resume_eq e .reader

theorem enterReader (e : Loaded l a) (z : ReaderImage a) (h : BeforeReader l a fit s) :
    let t := callStep l.actualEntry (callOffset .reader) (a.b.child .payload) s
    Path engine .linuxRV a.b [callEvent a.b .reader] s t ∧ AtReader a fit t := by
  intro t
  have act := h.active
  obtain ⟨path,pc,f,ret⟩ := invokePath .reader e act.pc z.aligned
  have frame : CallFrame a t t := ⟨f.regs,f.ram,f.retains,.refl _⟩
  have sp : HasWord s 2 (childSP .linuxRV a.b) := by
    simpa [childSP,Profile.stack] using act.sp
  have link : t.regs.get? .x1 = some (StreamRead.continuation (a.calls (readerSite .linuxRV))) :=
    ret.trans (congrArg some (readerLink e))
  have prep : Setup .linuxRV a.b fit (bytes a a.initial) (bytes a t) (saved a.initial)
      (stagedReader a.b.q fit) := h.setup
  refine ⟨path,frame,prep,h.pair,pc,?_,?_,?_,?_,?_,?_,link⟩
  · exact (show HasWord t 2 _ from sp.callKeep (by decide))
  · exact (show HasWord t 10 _ from h.arg0.callKeep (by decide))
  · exact (show HasWord t 11 _ from h.arg1.callKeep (by decide))
  · exact (show HasWord t 12 _ from h.arg2.callKeep (by decide))
  · exact (show HasWord t 13 _ from h.arg3.callKeep (by decide))
  · exact (show HasWord t 14 _ from h.arg4.callKeep (by decide))

theorem AtReader.key (h : AtReader a fit s) (e : Loaded l a) :
    StreamRead.RISCV64.key (a.calls (readerSite .linuxRV)) (readerState a s) =
      readerKey .linuxRV a.b fit := by
  have w0 : s.regs.get? .x10 = some (a.b.stream) := h.arg0
  have w1 : s.regs.get? .x11 = some (a.b.arena) := h.arg1
  have w2 : s.regs.get? .x12 = some (localPtr .linuxRV a.b 80) := h.arg2
  have w3 : s.regs.get? .x13 = some (localPtr .linuxRV a.b 96) := h.arg3
  have w4 : s.regs.get? .x14 = some (a.b.output) := h.arg4
  simp only [StreamRead.RISCV64.key,readerState,StreamRead.RISCV64.reg,h.sp,w0,w1,w2,w3,w4,Option.getD_some]
  exact h.setup.readerKey_eq (usedSlots _ _) e.geometry e.fields
    (live := fun v => mappedBytes (mapping a s) v 8)
    (fun _ ok => mappedWord ok rfl) (fun _ ok => mappedWord ok rfl)
    e.incoming.1 e.located e.link

end Quic.StreamFrame.RISCV64
