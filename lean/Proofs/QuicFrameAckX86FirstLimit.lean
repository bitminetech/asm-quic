import Proofs.QuicFrameAckX86ThroughFirst
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86FirstSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def firstLimitLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+343,3,[]⟩,
   ⟨b.entry+346,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+350,3,[]⟩,
   ⟨b.entry+353,6,[]⟩]

theorem firstLimitScope (e : Loaded l a) : Scoped os.profile a.b (firstLimitLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 343)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 64,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 353)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem firstLimit (e : Loaded l a) {q : Input} {u0 : Cpu}
    {cur last largest first : Address}
    (act : Active a q u0 343)
    (top : wordAt (bytes u0.mem) (workAt a.b 64) = largest)
    (cursor : u0.regs.rax = cur) (val : u0.regs.rdx = first)
    (stop : u0.regs.r12 = last) :
    ∃ t, Path engine os.profile a.b (firstLimitLog os a.b) u0 t ∧
      Active a q t (if largest.toNat < first.toNat then 722 else 359) ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.rbp = cur ∧ t.regs.r12 = last ∧
      t.regs.rcx = largest ∧ t.regs.rdx = first := by
  have g := e.geometry
  have loc : u0.regs.r14+64 = workAt a.b 64 := congrArg (fun x : Address => x+64) act.work
  have load : u0.mem.readSize .q (u0.regs.r14+64) = largest := by
    rw [loc,read_word _ _ (g.workFit (d := 64) (by decide)),top]
  have p0 := act.pc
  have r0 := at_inst343 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst343 u0
  have p1 : u1.rip = a.b.entry+346 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst346 (s := u1) e act.frame act.live p1
  simp [observe,p1,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨a.b.entry+346,4,[(.read,u0.regs.r14+64,8)]⟩] u1 (inst346 u1) at r1
  rw [loc] at r1
  let u2 := inst346 u1
  have p2 : u2.rip = a.b.entry+350 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst350 (s := u2) e act.frame act.live p2
  simp only [observe,p2] at r2
  let u3 := inst350 u2
  have p3 : u3.rip = a.b.entry+353 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst353 (s := u3) e act.frame act.live p3
  simp only [observe,p3] at r3
  have test : Cc.b.eval u3.flags = decide (largest.toNat < first.toNat) := by
    rw [← load,← val]
    change (Flags.sub .q _ _ u2.flags).cf = _
    simp only [Flags.sub,Flags.fromResult,Flags.subCF,Value.uval,Value.trunc_q]
    rfl
  simp only [inst353,test,decide_eq_true_eq] at r3
  by_cases take : largest.toNat < first.toNat
  · rw [if_pos take] at r3 ⊢
    have canon : canonical (a.b.entry+722) = true :=
      (e.executable _ (g.site (d := 722) (by rw [size os];decide))).2
    have tgt : u3.rip+6+363 = a.b.entry+722 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      cursor,stop,load,val⟩
  · rw [if_neg take] at r3 ⊢
    have tgt : u3.rip+6 = a.b.entry+359 := by
      rw [p3];simp only [BitVec.add_assoc];rfl
    erw [tgt] at r3
    exact ⟨_,r0.append (r1.append (r2.append (r3))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      cursor,stop,load,val⟩

end Quic.FrameAck.X86_64
