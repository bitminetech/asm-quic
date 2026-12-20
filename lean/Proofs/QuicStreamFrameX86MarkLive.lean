import Proofs.QuicStreamFrameMark
import Expected.QuicStreamFrameX86MarkCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ThroughAdd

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

structure AtMark {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (s : Cpu) : Prop where
  frame : Framed a s
  record : Recorded os.profile a.b fit (bytes a.initial.mem) (bytes s.mem)
  keep : Retained os.profile a.b fit (bytes s.mem) (saved a.initial)
  pc : s.rip = a.b.child .mark
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  link : s.mem.readSize .q s.regs.rsp = resume a.b .elicit
  report : s.regs.r14 = a.b.report
  direction : s.flags.df = false
  flags : s.regs.rdi = a.b.packet+40
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial

def markEntryLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+458,4,[]⟩,callEvent p b .elicit]

theorem markEntryScope (e : Loaded l a) : Scoped os.profile a.b (markEntryLog os.profile a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 458) (by rw [size os];decide) (by decide) noAccess)
    (callScope e .elicit)

theorem enterMark (e : Loaded l a) (target : canonical (a.b.child .mark) = true) (h : AfterAdd a fit s) :
    ∃ t, Path engine os.profile a.b (markEntryLog os.profile a.b) s t ∧ AtMark a fit t := by
  have act := h.exitAt
  let u := inst458 s
  let t := invoke a.b .elicit u
  have pc : s.rip = a.b.entry+458 := act.pc
  have next : u.rip = a.b.entry+462 := by
    change s.rip+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have pre := at_inst458 e act.frame act.live pc
  simp [observe,pc] at pre
  change Path engine os.profile a.b [⟨a.b.entry+458,4,[]⟩] s u at pre
  have path := invokePath .elicit (s := u) e act.frame next act.live act.sp target
  have flags : t.regs.rdi = a.b.packet+40 := by
    change s.regs.rbx+40 = _
    rw [h.packet]
  have top : childSP os.profile a.b = a.b.fp os.profile-8 := by
    rw [childSP,show os.profile.stack = 8 by cases os <;> rfl]
    rfl
  have sp : t.regs.rsp = childSP os.profile a.b := by
    change u.regs.rsp-8 = _
    rw [show u.regs.rsp = _ from act.sp,top]
  have g := e.geometry
  have low : (childSP os.profile a.b).toNat + 8 ≤ (a.b.fp os.profile).toNat := by
    have bound := g.below
    have fs := g.fp_nat
    have st : os.profile.stack = 8 := by cases os <;> rfl
    rw [childSP,g.nested_sp,st]
    unfold writable depth at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b .elicit) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b .elicit := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  exact ⟨t,pre.append path,frame,h.record.preserve g (belowWrite hit mem),
    h.keep.below g low mem,rfl,act.live,sp,ret,h.report,h.direction,flags,act.ambient⟩

theorem AtMark.flagWord (h : AtMark a fit s) (e : Loaded l a) :
    s.mem.readSize .q (a.b.packet+40) = a.b.q.gate.packetFlags.toBitVec :=
  (Quic.TPWrite.X86_64.read_word _ _ (subvalid e.geometry.record e.geometry.flagRange)).trans
    (h.record.flags e.geometry e.fields (fun _ ok => Quic.TPWrite.X86_64.read_word _ _ ok))

end Quic.StreamFrame.X86_64
