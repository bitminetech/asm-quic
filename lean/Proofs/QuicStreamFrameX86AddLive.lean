import Proofs.QuicStreamFrameAddArea
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86RefAll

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

structure AtAdd {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (s : Cpu) : Prop where
  frame : Framed a s
  stage : Staging os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial)
  pair : RefPair os.profile a.b fit (bytes s.mem)
  pc : s.rip = a.b.child .append
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = resume a.b .addRef
  packet : s.regs.rbx = a.b.packet
  report : s.regs.r14 = a.b.report
  direction : s.flags.df = false
  first : s.regs.rdi = a.b.packet
  second : s.regs.rsi = localPtr os.profile a.b 64
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

theorem enterAdd (e : Loaded l a) (dest : canonical (a.b.child .append) = true) (h : BeforeAdd a fit s) :
    let t := invoke a.b .addRef s
    Path engine os.profile a.b [callEvent os.profile a.b .addRef] s t ∧ AtAdd a fit t := by
  intro t
  have act := h.exitAt
  have path := invokePath .addRef e act.frame act.pc act.live act.sp dest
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
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b .addRef) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .addRef := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨path,frame,h.stage.below g hit low mem,h.pair.below g low mem,rfl,act.live,sp,ret,
    h.packet,h.report,h.direction,h.first,h.second,act.ambient⟩

theorem AtAdd.usedWord (h : AtAdd a fit s) (e : Loaded l a) :
    s.mem.readSize .q (a.b.packet+48) = a.b.q.gate.referenceCount.toBitVec :=
  (Quic.TPWrite.X86_64.read_word _ _ (subvalid e.geometry.record e.geometry.usedRange)).trans
    (h.stage.ready.used e.geometry e.fields (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok))

end Quic.StreamFrame.X86_64
