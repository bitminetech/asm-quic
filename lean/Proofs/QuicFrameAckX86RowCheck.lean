import Proofs.QuicFrameAckX86WidthGuard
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
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

def rowCheckLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+552,3,[]⟩,
   ⟨b.entry+555,3,[]⟩,
   ⟨b.entry+558,5,[(.write,cell os.profile b 16,8)]⟩,
   ⟨b.entry+563,5,[(.read,cell os.profile b 24,8)]⟩,
   ⟨b.entry+568,6,[]⟩,
   ⟨b.entry+574,6,[]⟩]

theorem rowCheckScope (e : Loaded l a) : Scoped os.profile a.b (rowCheckLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 552)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 555)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 558)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,cell os.profile a.b 16,8)) (.inr (.inr (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 563)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 24,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 24) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 568)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 574)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rowCheck (e : Loaded l a) {q : Input} {u0 : Cpu} {m : Bytes} {ys : Slots}
    {prior count index : Nat} {hi len : Address}
    (act : Active a q u0 552)
    (bank : Working os.profile a.b m (bytes u0.mem) (loopSlots a count prior index) ys)
    (room : index < Expected.capacity)
    (top : u0.regs.r8 = hi) (width : u0.regs.rdx = len) :
    ∃ t, Path engine os.profile a.b (rowCheckLog os a.b) u0 t ∧
      Active a q t 580 ∧
      Working os.profile a.b m (bytes t.mem) ((16,hi-len)::(24,BitVec.ofNat 64 index)::(8,BitVec.ofNat 64 count)::held a) ys ∧
      t.regs.r9 = hi-len ∧ t.regs.r8 = hi ∧
      t.regs.rax = BitVec.ofNat 64 index ∧
      t.regs.rbp = u0.regs.rbp ∧
      t.regs.r12 = u0.regs.r12 := by
  have g := e.geometry
  change index < 763 at room
  have small : (BitVec.ofNat 64 index).toNat < (763 : Address).toNat := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];exact room
  have p0 := act.pc
  have reduced : Working os.profile a.b m (bytes u0.mem)
      ((24,BitVec.ofNat 64 index)::(8,BitVec.ofNat 64 count)::held a) ys := by
    apply bank.restrict
    intro w hw
    simp only [loopSlots,List.mem_cons] at hw ⊢
    exact hw.imp_right Or.inr
  let u1 := inst552 u0
  have r0 := at_inst552 (s := u0) e act.frame act.live p0
  simp only [observe,p0] at r0
  have p1 : u1.rip = a.b.entry+555 := by
    change u0.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst555 u1
  have r1 := at_inst555 (s := u1) e act.frame act.live p1
  simp only [observe,p1] at r1
  have p2 : u2.rip = a.b.entry+558 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have sub : u2.regs.r9 = hi-len := by rw [← top,← width];rfl
  have loc2 : u2.regs.rsp+16 = cell os.profile a.b 16 := congrArg (fun x : Address => x+16) act.sp
  let u3 := inst558 u2
  have r2 := at_inst558 (s := u2) e act.frame act.live p2
  simp [observe,Ea.addr,Ea.offset,Regs.get,p2] at r2
  change Path engine os.profile a.b [⟨a.b.entry+558,5,[(.write,u2.regs.rsp+16,8)]⟩] u2 u3 at r2
  rw [loc2] at r2
  obtain ⟨f3,m3⟩ := store_at (s := u2) (t := u3) (x := cell os.profile a.b 16) (w := hi-len)
    e act.frame (.inr (.inr (.inr (g.frameWord (off := 16) (by cases os <;> decide) (by decide))))) (by rw [← loc2,← sub];rfl)
  have b3 := reduced.stackWrite g (i := 16) (by cases os <;> decide) (by simp [held,saved]) m3
  have p3 : u3.rip = a.b.entry+563 := by
    change u2.rip+5 = _
    rw [p2,BitVec.add_assoc];rfl
  have act3 : Active a q u3 563 := ⟨f3,p3,act.sp,act.arena,act.work,act.space,act.connection,act.live,act.direction,act.ambient⟩
  have high : u3.regs.r8 = hi := top
  have lo : u3.regs.r9 = hi-len := sub
  have cursor : u3.regs.rbp = u0.regs.rbp := rfl
  have stop : u3.regs.r12 = u0.regs.r12 := rfl
  clear_value u3
  have loc : u3.regs.rsp+24 = cell os.profile a.b 24 := by rw [act3.sp];rfl
  have indexVal : u3.mem.readSize .q (u3.regs.rsp+24) = BitVec.ofNat 64 index := by
    rw [loc,read_word _ _ (g.frameFit (d := 24) (by cases os <;> decide))]
    exact b3.bank.value _ _ (by simp)
  let u4 := inst563 u3
  have r3 := at_inst563 (s := u3) e f3 act3.live p3
  simp [observe,Ea.addr,Ea.offset,Regs.get,p3] at r3
  change Path engine os.profile a.b [⟨a.b.entry+563,5,[(.read,u3.regs.rsp+24,8)]⟩] u3 u4 at r3
  rw [loc] at r3
  have p4 : u4.rip = a.b.entry+568 := by
    change u3.rip+5 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst568 (s := u4) e f3 act3.live p4
  simp only [observe,p4] at r4
  let u5 := inst568 u4
  have p5 : u5.rip = a.b.entry+574 := by
    change u4.rip+6 = _
    rw [p4,BitVec.add_assoc];rfl
  have r5 := at_inst574 (s := u5) e f3 act3.live p5
  have test : Cc.ae.eval u5.flags = false := by
    change (!(Flags.sub .q (u3.mem.readSize .q (u3.regs.rsp+24)) 763 u4.flags).cf) = _
    rw [indexVal]
    simp only [Flags.sub,Flags.fromResult,Flags.subCF,Value.uval,Value.trunc_q,decide_eq_true small]
    rfl
  simp only [observe,p5,inst574,test,Bool.false_eq_true,if_false] at r5
  have tgt : u5.rip+6 = a.b.entry+580 := by rw [p5,BitVec.add_assoc];rfl
  rw [p5] at tgt
  rw [tgt] at r5
  exact ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),
    ⟨f3,rfl,act3.sp,act3.arena,act3.work,act3.space,act3.connection,act3.live,act3.direction,act3.ambient⟩,b3,lo,high,indexVal,cursor,stop⟩

end Quic.FrameAck.X86_64
