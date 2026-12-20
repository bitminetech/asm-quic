import Proofs.QuicStreamFrameReaderArea
import Expected.QuicStreamFrameX86ReaderMachine
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ReaderArgs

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

variable {fit : representable a.b.q}

structure AtReader {os : OS} (a : Invocation os) (fit : representable a.b.q) (s : Cpu) : Prop where
  frame : Framed a s
  setup : Setup os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) (stagedReader a.b.q fit)
  pair : LengthPair os.profile a.b fit (bytes s.mem)
  pc : s.rip = (a.b.child .payload)
  live : s.ms = none
  sp : s.regs.rsp = (childSP os.profile a.b)
  arg0 : s.regs.rdi = a.b.stream
  arg1 : s.regs.rsi = a.b.arena
  arg2 : s.regs.rdx = localPtr os.profile a.b 80
  arg3 : s.regs.rcx = localPtr os.profile a.b 96
  arg4 : s.regs.r8 = a.b.output
  link : s.mem.readSize .q s.regs.rsp = (StreamRead.continuation (a.calls (readerSite os.profile)))

theorem readerLink (e : Loaded l a) :
    resume a.b .reader = StreamRead.continuation (a.calls (readerSite os.profile)) :=
  resume_eq e .reader

theorem enterReader (e : Loaded l a) (z : ReaderImage a) (h : BeforeReader a fit s) :
    let t := invoke a.b .reader s
    Path engine os.profile a.b [callEvent os.profile a.b .reader] s t ∧ AtReader a fit t := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child .payload) = true := by
    apply (z.executable _ _).2
    change (readerCode os.profile a.b).Contains (a.b.child .payload)
    cases os <;> simp [readerCode,Region.Contains,StreamRead.fetchLength,StreamRead.imageLength,Quic.HeapAlloc.X86_64.OS.profile]
  have path := invokePath .reader e act.frame act.pc act.live act.sp dest
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change s.regs.rsp-8 = _
    rw [act.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b .reader) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .reader := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have prep : Setup os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
      (stagedReader a.b.q fit) := h.setup.below g hit low mem
  exact ⟨path,frame,prep,h.pair.below g low mem,rfl,act.live,sp,
    h.arg0,h.arg1,h.arg2,h.arg3,h.arg4,ret.trans (readerLink e)⟩

theorem AtReader.key (h : AtReader a fit s) (e : Loaded l a) :
    StreamRead.X86_64.key (a.calls (readerSite os.profile)) (readerState a s) =
      readerKey os.profile a.b fit := by
  change StreamRead.keyOf (a.calls (readerSite os.profile)) s.regs.rsp s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rcx s.regs.r8
    (s.mem.readSize .q) = _
  rw [h.sp,h.arg0,h.arg1,h.arg2,h.arg3,h.arg4]
  exact h.setup.readerKey_eq (usedSlots _ _) e.geometry e.fields
    (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok)
    (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok) e.incoming.1 e.located e.link

end Quic.StreamFrame.X86_64
