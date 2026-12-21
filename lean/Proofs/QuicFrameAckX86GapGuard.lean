import Proofs.QuicFrameAckX86LoopGate
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def gapGuardLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+509,3,[]⟩,
   ⟨b.entry+512,5,[(.read,cell os.profile b 56,8)]⟩,
   ⟨b.entry+517,5,[(.read,cell os.profile b 64,8)]⟩,
   ⟨b.entry+522,4,[]⟩,
   ⟨b.entry+526,5,[(.read,cell os.profile b 16,8)]⟩,
   ⟨b.entry+531,3,[]⟩,
   ⟨b.entry+534,6,[]⟩]

theorem gapGuardScope (e : Loaded l a) : Scoped os.profile a.b (gapGuardLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 509)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 56,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 56) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 517)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 64,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 64) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 522)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 526)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 16) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 531)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 534)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem gapGuard (e : Loaded l a) {q : Input} {u0 : Cpu}
    {prior cur gap len : Address}
    (act : Active a q u0 509)
    (at56 : wordAt (bytes u0.mem) (cell os.profile a.b 56) = gap)
    (at64 : wordAt (bytes u0.mem) (cell os.profile a.b 64) = len)
    (at16 : wordAt (bytes u0.mem) (cell os.profile a.b 16) = prior)
    (inrax : u0.regs.rax = cur) :
    ∃ t, Path engine os.profile a.b (gapGuardLog os a.b) u0 t ∧
      Active a q t (if prior.toNat < (gap+2).toNat then 722 else 540) ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.rbp = cur ∧
      t.regs.r8 = prior ∧
      t.regs.rcx = gap+2 ∧
      t.regs.rdx = len ∧
      t.regs.r12 = u0.regs.r12 := by
  have g := e.geometry
  have loc56 : u0.regs.rsp+56 = cell os.profile a.b 56 := by
    rw [act.sp];rfl
  have val56 : u0.mem.readSize .q (u0.regs.rsp+56) = gap := by
    rw [loc56,read_word _ _ (g.frameFit (d := 56) (by cases os <;> decide)),at56]
  have loc64 : u0.regs.rsp+64 = cell os.profile a.b 64 := by
    rw [act.sp];rfl
  have val64 : u0.mem.readSize .q (u0.regs.rsp+64) = len := by
    rw [loc64,read_word _ _ (g.frameFit (d := 64) (by cases os <;> decide)),at64]
  have loc16 : u0.regs.rsp+16 = cell os.profile a.b 16 := by
    rw [act.sp];rfl
  have val16 : u0.mem.readSize .q (u0.regs.rsp+16) = prior := by
    rw [loc16,read_word _ _ (g.frameFit (d := 16) (by cases os <;> decide)),at16]
  have p0 := act.pc
  have r0 := at_inst509 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  let u1 := inst509 u0
  have p1 : u1.rip = a.b.entry+512 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst512 (s := u1) e act.frame act.live p1
  simp [observe,p1,Ea.addr,Ea.offset,Regs.get] at r1
  let u2 := inst512 u1
  change Path engine os.profile a.b [⟨a.b.entry+512,5,[(.read,u0.regs.rsp+56,8)]⟩] u1 u2 at r1
  rw [loc56] at r1
  have p2 : u2.rip = a.b.entry+517 := by
    change u1.rip+5 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst517 (s := u2) e act.frame act.live p2
  simp [observe,p2,Ea.addr,Ea.offset,Regs.get] at r2
  let u3 := inst517 u2
  change Path engine os.profile a.b [⟨a.b.entry+517,5,[(.read,u0.regs.rsp+64,8)]⟩] u2 u3 at r2
  rw [loc64] at r2
  have p3 : u3.rip = a.b.entry+522 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst522 (s := u3) e act.frame act.live p3
  simp only [observe,p3] at r3
  let u4 := inst522 u3
  have p4 : u4.rip = a.b.entry+526 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst526 (s := u4) e act.frame act.live p4
  simp [observe,p4,Ea.addr,Ea.offset,Regs.get] at r4
  let u5 := inst526 u4
  change Path engine os.profile a.b [⟨a.b.entry+526,5,[(.read,u0.regs.rsp+16,8)]⟩] u4 u5 at r4
  rw [loc16] at r4
  have p5 : u5.rip = a.b.entry+531 := by
    change u4.rip+5 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst531 (s := u5) e act.frame act.live p5
  simp only [observe,p5] at r5
  let u6 := inst531 u5
  have p6 : u6.rip = a.b.entry+534 := by
    change u5.rip+3 = _
    rw [p5,BitVec.add_assoc];rfl
  have r6 := at_inst534 (s := u6) e act.frame act.live p6
  simp only [observe,p6] at r6
  have plus : u6.regs.rcx = gap+2 := by rw [← val56];rfl
  have test : Cc.b.eval u6.flags = decide (prior.toNat < (gap+2).toNat) := by
    rw [← val16,← plus]
    change (Flags.sub .q _ _ u5.flags).cf = _
    simp only [Flags.sub,Flags.fromResult,Flags.subCF,Value.uval,Value.trunc_q]
    rfl
  simp only [inst534,test,decide_eq_true_eq] at r6
  by_cases take : prior.toNat < (gap+2).toNat
  · rw [if_pos take] at r6 ⊢
    have canon : canonical (a.b.entry+722) = true :=
      (e.executable _ (e.geometry.site (d := 722) (by rw [size os];decide))).2
    have tgt : u6.rip+6+182 = a.b.entry+722 := by
      rw [p6];simp only [BitVec.add_assoc];rfl
    rw [tgt,Cpu.setRipChecked,if_pos canon] at r6
    exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      inrax,val16,plus,val64,rfl⟩
  · rw [if_neg take] at r6 ⊢
    have tgt : u6.rip+6 = a.b.entry+540 := by
      rw [p6];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r6
    exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨act.frame,rfl,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩,rfl,
      inrax,val16,plus,val64,rfl⟩

end Quic.FrameAck.X86_64
