import Proofs.QuicAppFramesRecordSlots
import Expected.QuicAppFramesX86RecordCall
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesX86GateImage
import Proofs.QuicAppFramesX86ThroughMark

namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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

variable {m : Bytes} {n : Nat}

variable {c : Recorded}
open Quic.StreamFree.Registered (wordAt)

def refSlots (a : Invocation os) (c : Recorded) := (40,c.payload a.b)::(32,c.control.kind)::controlSlots a

structure BeforeRecord (a : Invocation os) (m : Bytes) (n : Nat)
    (c : Recorded) (s : Cpu) : Prop where
  active : Active a s (callOffset (recordCall c)) n
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  packet : s.regs.rdi = (a.b.packet)
  kind : s.regs.rsi = (refKind os.profile a.b)

structure AtRecord (a : Invocation os) (m : Bytes) (c : Recorded) (s : Cpu) : Prop where
  frame : Framed a s
  bank : Installed os.profile a.b m (bytes s.mem) (refSlots a c)
  pc : s.rip = a.b.child .record
  live : s.ms = none
  sp : s.regs.rsp = childSP os.profile a.b
  packet : s.regs.rdi = (a.b.packet)
  kind : s.regs.rsi = (refKind os.profile a.b)
  link : s.mem.readSize .q s.regs.rsp = resume a.b (recordCall c)

theorem enterRecord (e : Loaded l a) (z : RecordImage a) (h : BeforeRecord a m n c s) :
    let t := invoke a.b (recordCall c) s
    Path engine os.profile a.b [callEvent os.profile a.b (recordCall c)] s t ∧ AtRecord a m c t := by
  intro t
  have act := h.active
  have dest : canonical (a.b.child (recordCall c).kind) = true := by
    rw [recordKind]
    apply (z.executable _ _).2
    simp [refCode,Region.Contains]
    cases os <;> decide
  have path := invokePath (recordCall c) e act.frame act.pc act.live act.sp dest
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
    rw [st] at bound
    omega
  have wr : writes os.profile a.b (childSP os.profile a.b) 8 := by rw [top];exact returnWord e
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := t) (w := resume a.b (recordCall c)) wr (by rw [← sp];rfl)
  have hit : Quic.HeapFree.Registered.inside (a.b.scratch os.profile) (childSP os.profile a.b) 8 := by
    have st : os.profile.stack = 8 := by cases os <;> rfl
    simp only [Quic.HeapFree.Registered.inside,childSP,Buffers.scratch,g.nested_sp,g.stack_nat]
    have := g.below
    have := g.fp_nat
    unfold writable depth at *
    rw [st] at *
    omega
  have ret : t.mem.readSize .q t.regs.rsp = resume a.b (recordCall c) := by
    rw [sp,Quic.TPWrite.X86_64.read_word _ _ (Quic.StreamFree.Registered.subvalid g.scratch hit)]
    change Quic.StreamFree.Registered.wordAt (bytes t.mem) (childSP os.profile a.b) = _
    rw [mem,Quic.StreamFree.Registered.wordWritten]
  have bank := h.bank.below hit low mem
  have pc : t.rip = a.b.child .record := congrArg a.b.child (recordKind c)
  exact ⟨path,frame,bank,pc,act.live,sp,h.packet,h.kind,ret⟩

theorem AtRecord.inputs (h : AtRecord a m c s) :
    wordAt (bytes s.mem) (refKind os.profile a.b) = c.control.kind ∧
    wordAt (bytes s.mem) (refValue os.profile a.b) = c.payload a.b := by
  have kind : (bodyStart os.profile + refKindOffset os.profile,c.control.kind) ∈ refSlots a c := by
    cases os <;> exact List.mem_cons_of_mem _ List.mem_cons_self
  have slot : (bodyStart os.profile + refValueOffset os.profile,c.payload a.b) ∈ refSlots a c := by
    cases os <;> exact List.mem_cons_self
  exact ⟨h.bank.value _ _ kind,h.bank.value _ _ slot⟩

theorem AtRecord.controls (h : AtRecord a m c s) :
    Installed os.profile a.b m (bytes s.mem) (controlSlots a) :=
  h.bank.drop.drop

end Quic.AppFrames.X86_64
