import Proofs.QuicFrameAckX86RowStore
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

def rowNextLog (os : OS) (b : Buffers) : List Event :=
  [⟨b.entry+595,5,[(.read,cell os.profile b 24,8),(.write,cell os.profile b 24,8)]⟩,
   ⟨b.entry+600,5,[(.read,cell os.profile b 8,8),(.write,cell os.profile b 8,8)]⟩,
   ⟨b.entry+605,5,[]⟩]

theorem rowNextScope (e : Loaded l a) : Scoped os.profile a.b (rowNextLog os a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 595)
    (by rw [size os];decide) (by decide) (by
      intro op hop
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
      rcases hop with rfl|rfl
      · exact (.inr (.inr (.inr (.inr (g.frameRead (d := 24) (by cases os <;> decide) (by decide))))))
      · exact (.inr (.inr (.inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 600)
    (by rw [size os];decide) (by decide) (by
      intro op hop
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hop
      rcases hop with rfl|rfl
      · exact (.inr (.inr (.inr (.inr (g.frameRead (d := 8) (by cases os <;> decide) (by decide))))))
      · exact (.inr (.inr (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 605)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rowNext (e : Loaded l a) {q : Input} {u0 : Cpu} {m : Bytes} {ys : Slots}
    {count index lo : Nat} {cur last : Address}
    (act : Active a q u0 595)
    (bank : Working os.profile a.b m (bytes u0.mem) ((16,BitVec.ofNat 64 lo)::(24,BitVec.ofNat 64 index)::(8,BitVec.ofNat 64 (count+1))::held a) ys)
    (cursor : u0.regs.rbp = cur) (stop : u0.regs.r12 = last) :
    ∃ t, Path engine os.profile a.b (rowNextLog os a.b) u0 t ∧
      Active a q t 390 ∧
      Working os.profile a.b m (bytes t.mem) (loopSlots a count lo (index+1)) ys ∧
      t.regs.rbp = cur ∧ t.regs.r12 = last := by
  have inc : BitVec.ofNat 64 index + 1 = BitVec.ofNat 64 (index+1) := by rw [BitVec.ofNat_add];rfl
  have dec : BitVec.ofNat 64 (count+1) - 1 = BitVec.ofNat 64 count := by
    rw [BitVec.ofNat_add];exact BitVec.add_sub_cancel _ _
  have g := e.geometry
  have a0 := act
  have b0 := bank
  have loc0 : u0.regs.rsp+24 = cell os.profile a.b 24 := by rw [a0.sp];rfl
  have read0 : u0.mem.readSize .q (u0.regs.rsp+24) = BitVec.ofNat 64 index := by
    rw [loc0,read_word _ _ (g.frameFit (d := 24) (by cases os <;> decide))]
    exact b0.bank.value _ _ (by simp)
  have val0 : u0.mem.readSize .q (u0.regs.rsp+24) + 1 = BitVec.ofNat 64 (index+1) := by rw [read0,inc]
  let u1 := inst595 u0
  have r0 := at_inst595 (s := u0) e a0.frame a0.live a0.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get,a0.pc] at r0
  change Path engine os.profile a.b [⟨a.b.entry+595,5,
    [(.read,u0.regs.rsp+24,8),(.write,u0.regs.rsp+24,8)]⟩] u0 u1 at r0
  rw [loc0] at r0
  obtain ⟨f1,m1⟩ := store_at (s := u0) (t := u1) (x := cell os.profile a.b 24) (w := BitVec.ofNat 64 (index+1))
    e a0.frame (.inr (.inr (.inr (g.frameWord (off := 24) (by cases os <;> decide) (by decide))))) (by rw [← loc0,← val0];rfl)
  have keep0 := b0.restrict (zs := ((16,BitVec.ofNat 64 lo)::(8,BitVec.ofNat 64 (count+1))::held a))
    (by intro z hz;simp only [List.mem_cons] at hz ⊢;exact hz.imp_right Or.inr)
  have b1 := keep0.stackWrite g (i := 24) (by cases os <;> decide) (by simp [held,saved]) m1
  have p1 : u1.rip = a.b.entry+600 := by
    change u0.rip+5 = _
    rw [a0.pc,BitVec.add_assoc];rfl
  have a1 : Active a q u1 600 := ⟨f1,p1,a0.sp,a0.arena,a0.work,a0.space,a0.connection,a0.live,a0.direction,a0.ambient⟩
  have cur1 : u1.regs.rbp = cur := cursor
  have end1 : u1.regs.r12 = last := stop
  clear_value u1
  have loc1 : u1.regs.rsp+8 = cell os.profile a.b 8 := by rw [a1.sp];rfl
  have read1 : u1.mem.readSize .q (u1.regs.rsp+8) = BitVec.ofNat 64 (count+1) := by
    rw [loc1,read_word _ _ (g.frameFit (d := 8) (by cases os <;> decide))]
    exact b1.bank.value _ _ (by simp)
  have val1 : u1.mem.readSize .q (u1.regs.rsp+8) - 1 = BitVec.ofNat 64 count := by rw [read1,dec]
  let u2 := inst600 u1
  have r1 := at_inst600 (s := u1) e a1.frame a1.live a1.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get,a1.pc] at r1
  change Path engine os.profile a.b [⟨a.b.entry+600,5,
    [(.read,u1.regs.rsp+8,8),(.write,u1.regs.rsp+8,8)]⟩] u1 u2 at r1
  rw [loc1] at r1
  obtain ⟨f2,m2⟩ := store_at (s := u1) (t := u2) (x := cell os.profile a.b 8) (w := BitVec.ofNat 64 count)
    e a1.frame (.inr (.inr (.inr (g.frameWord (off := 8) (by cases os <;> decide) (by decide))))) (by rw [← loc1,← val1];rfl)
  have keep1 := b1.restrict (zs := ((24,BitVec.ofNat 64 (index+1))::(16,BitVec.ofNat 64 lo)::held a))
    (by intro z hz;simp only [List.mem_cons] at hz ⊢;exact hz.imp_right (fun h => h.imp_right Or.inr))
  have b2 := keep1.stackWrite g (i := 8) (by cases os <;> decide) (by simp [held,saved]) m2
  have p2 : u2.rip = a.b.entry+605 := by
    change u1.rip+5 = _
    rw [a1.pc,BitVec.add_assoc];rfl
  have a2 : Active a q u2 605 := ⟨f2,p2,a1.sp,a1.arena,a1.work,a1.space,a1.connection,a1.live,a1.direction,a1.ambient⟩
  have cur2 : u2.regs.rbp = cur := cur1
  have end2 : u2.regs.r12 = last := end1
  clear_value u2
  have r2 := at_inst605 (s := u2) e a2.frame a2.live a2.pc
  have canon : canonical (a.b.entry+390) = true :=
    (e.executable _ (g.site (d := 390) (by rw [size os];decide))).2
  have tgt : u2.rip+5+(-220) = a.b.entry+390 := by
    rw [a2.pc];simp only [BitVec.add_assoc];rfl
  simp only [observe,inst605] at r2
  rw [tgt,Cpu.setRipChecked,if_pos canon,a2.pc] at r2
  refine ⟨_,r0.append (r1.append (r2)),⟨f2,rfl,a2.sp,a2.arena,a2.work,a2.space,a2.connection,a2.live,a2.direction,a2.ambient⟩,?_,cur2,end2⟩
  apply b2.restrict
  intro z hz
  simp only [loopSlots,List.mem_cons] at hz ⊢
  rcases hz with h|h|h|h <;> simp [h]

end Quic.FrameAck.X86_64
