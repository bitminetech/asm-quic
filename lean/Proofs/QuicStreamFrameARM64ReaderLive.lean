import Proofs.QuicStreamFrameReaderArea
import Expected.QuicStreamFrameARM64ReaderMachine
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ReaderArgs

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

variable {fit : representable a.b.q}

structure AtReader {os : OS} (a : Invocation os) (fit : representable a.b.q) (s : Arm64.State) : Prop where
  frame : Framed a s
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) (stagedReader a.b.q fit)
  pair : LengthPair os.profile a.b fit (bytes s.mem)
  pc : s.pc = (a.b.child .payload)
  live : s.status = .Running
  sp : s.sp = (childSP os.profile a.b)
  arg0 : reg s 0 = a.b.stream
  arg1 : reg s 1 = a.b.arena
  arg2 : reg s 2 = localPtr os.profile a.b 80
  arg3 : reg s 3 = localPtr os.profile a.b 96
  arg4 : reg s 4 = a.b.output
  link : reg s 30 = (StreamRead.continuation (a.calls (readerSite os.profile)))

theorem readerLink (e : Loaded l a) :
    resume a.b .reader = StreamRead.continuation (a.calls (readerSite os.profile)) :=
  resume_eq e .reader

theorem enterReader (e : Loaded l a) (h : BeforeReader a fit s) :
    let t := invoke a.b .reader s
    Path engine os.profile a.b [callEvent a.b .reader] s t ∧ AtReader a fit t := by
  intro t
  have act := h.active
  have path := invokePath .reader e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have prep : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
      (stagedReader a.b.q fit) := h.setup
  exact ⟨path,act.frame,prep,h.pair,rfl,act.live,act.sp.trans top.symm,
    h.arg0,h.arg1,h.arg2,h.arg3,h.arg4,readerLink e⟩

theorem AtReader.key (h : AtReader a fit s) (e : Loaded l a) :
    StreamRead.ARM64.key (a.calls (readerSite os.profile)) (readerState a s) =
      readerKey os.profile a.b fit := by
  change StreamRead.keyOf (a.calls (readerSite os.profile)) s.sp (reg s 0) (reg s 1) (reg s 2) (reg s 3) (reg s 4) s.mem.read64 = _
  rw [h.sp,h.arg0,h.arg1,h.arg2,h.arg3,h.arg4]
  exact h.setup.readerKey_eq (usedSlots _ _) e.geometry e.fields
    (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok)
    (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok) e.incoming.1 e.located e.link

end Quic.StreamFrame.ARM64
