import Proofs.QuicFrameAckX86ThroughSpace
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86DelaySites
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

def sentLog (k : SpaceID) (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+143,5,[(.read,cell os.profile b 104,8)]⟩,
   ⟨b.entry+148,4,[]⟩,
   ⟨b.entry+152,4,[(.read,workAt b 64,8)]⟩,
   ⟨b.entry+156,4,[(.read,b.connection+k.offset+8,8)]⟩,
   ⟨b.entry+160,6,[]⟩]

theorem sentScope (k : SpaceID) (e : Loaded l a) : Scoped os.profile a.b (sentLog k os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 143)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 104,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 104) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,workAt a.b 64,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 64) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+k.offset+8,8)) (.inl (k.nextHit g)))) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem unsignedCarry (x y : Val) (f : Flags) :
    Cc.ae.eval (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  have cf : (Flags.sub .q x y f).cf = decide (x.toNat < y.toNat) := by
    simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]
  simp only [Cc.eval,cf]
  by_cases h : y.toNat ≤ x.toNat
  · simp [h,show ¬ x.toNat < y.toNat by omega]
  · simp [h,show x.toNat < y.toNat by omega]

theorem sent (e : Loaded l a) {u0 : Cpu} {m : Bytes} {q : Input} {k : SpaceID}
    {largest nextPN cursor stop : Address} {ys : Slots}
    (act : Active a q u0 143)
    (bank : Working os.profile a.b m (bytes u0.mem) ((104,k.offset)::held a) ys)
    (word : (64,largest) ∈ ys)
    (pn : wordAt (bytes u0.mem) (a.b.connection+k.offset+8) = nextPN)
    (cur : u0.regs.rbp = cursor)
    (last : u0.regs.r12 = stop) :
    ∃ t, Path engine os.profile a.b (sentLog k os a.b) u0 t ∧
      Active a q t (if nextPN.toNat ≤ largest.toNat then 729 else 166) ∧
      bytes t.mem = bytes u0.mem ∧
      t.regs.rbp = cursor ∧ t.regs.r12 = stop := by
  have g := e.geometry
  have offset : wordAt (bytes u0.mem) (cell os.profile a.b 104) = k.offset :=
    bank.bank.value _ _ List.mem_cons_self
  have val : wordAt (bytes u0.mem) (workAt a.b 64) = largest := bank.work.value _ _ word
  have p0 := act.pc
  have live := act.live
  have sp := act.sp
  have f0 := act.frame
  have loc0 : u0.regs.rsp+104 = cell os.profile a.b 104 := congrArg (fun y : Address => y+104) sp
  have value0 : u0.mem.readSize .q (u0.regs.rsp+104) = k.offset := by
    rw [loc0,read_word _ _ (g.frameFit (d := 104) (by cases os <;> decide))]
    exact offset
  have r0 := at_inst143 (s := u0) e f0 live p0
  let u1 := inst143 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,u0.regs.rsp+104,8)]⟩] u0 u1 at r0
  rw [p0,loc0] at r0
  have p1 : u1.rip = a.b.entry+148 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst148 (s := u1) e f0 live p1
  let u2 := inst148 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+152 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc2 : u2.regs.r14+64 = workAt a.b 64 := congrArg (fun y : Address => y+64) act.work
  have value2 : u2.mem.readSize .q (u2.regs.r14+64) = largest := by
    rw [loc2,read_word _ _ (g.workFit (d := 64) (by decide))]
    exact val
  have r2 := at_inst152 (s := u2) e f0 live p2
  let u3 := inst152 u2
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
  change Path engine os.profile a.b [⟨u2.rip,4,[(.read,u2.regs.r14+64,8)]⟩] u2 u3 at r2
  rw [p2,loc2] at r2
  have p3 : u3.rip = a.b.entry+156 := by
    change u2.rip+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have loc3 : u3.regs.rax+8 = a.b.connection+k.offset+8 := by
    change u0.regs.rbx+u0.mem.readSize .q (u0.regs.rsp+104)+8 = _
    rw [value0,act.connection]
  have value3 : u3.mem.readSize .q (u3.regs.rax+8) = nextPN := by
    rw [loc3,read_word _ _ (k.nextFit g)]
    exact pn
  have r3 := at_inst156 (s := u3) e f0 live p3
  let u4 := inst156 u3
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r3
  change Path engine os.profile a.b [⟨u3.rip,4,[(.read,u3.regs.rax+8,8)]⟩] u3 u4 at r3
  rw [p3,loc3] at r3
  have p4 : u4.rip = a.b.entry+160 := by
    change u3.rip+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst160 (s := u4) e f0 live p4
  have cmp : Cc.ae.eval u4.flags = decide (nextPN.toNat ≤ largest.toNat) := by
    rw [← value2,← value3]
    exact unsignedCarry _ _ u3.flags
  simp only [inst160,cmp,decide_eq_true_eq] at r4
  by_cases h : nextPN.toNat ≤ largest.toNat
  · rw [if_pos h] at r4 ⊢
    have canon : canonical (a.b.entry+729) = true :=
      (e.executable _ (g.site (d := 729) (by rw [size os];decide))).2
    have tgt : u4.rip+6+563 = a.b.entry+729 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r4
    let t := {u4 with rip := a.b.entry+729}
    change Path engine os.profile a.b [⟨u4.rip,6,[]⟩] u4 t at r4
    rw [p4] at r4
    exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),
      ⟨f0,rfl,sp,act.arena,act.work,act.space,act.connection,live,act.direction,act.ambient⟩,
      rfl,cur,last⟩
  · rw [if_neg h] at r4 ⊢
    have tgt : u4.rip+6 = a.b.entry+166 := by
      rw [p4,BitVec.add_assoc];rfl
    rw [tgt] at r4
    let t := {u4 with rip := a.b.entry+166}
    change Path engine os.profile a.b [⟨u4.rip,6,[]⟩] u4 t at r4
    rw [p4] at r4
    exact ⟨t,r0.append (r1.append (r2.append (r3.append (r4)))),
      ⟨f0,rfl,sp,act.arena,act.work,act.space,act.connection,live,act.direction,act.ambient⟩,
      rfl,cur,last⟩

end Quic.FrameAck.X86_64
