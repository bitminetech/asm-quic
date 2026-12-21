import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellX86PickSites

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def pickLog (p : Profile) (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨b.entry+144,3,[]⟩,
    ⟨b.entry+147,6,[]⟩,
    ⟨b.entry+153,5,[(.read,cell p b 80,8)]⟩,
    ⟨b.entry+158,3,[]⟩,
    ⟨b.entry+161,3,[]⟩]
  | .data => [⟨b.entry+356,3,[]⟩,
    ⟨b.entry+359,6,[]⟩,
    ⟨b.entry+365,5,[(.read,cell p b 80,8)]⟩,
    ⟨b.entry+370,3,[]⟩,
    ⟨b.entry+373,5,[(.write,cell p b 16,8)]⟩]
  | .fin => [⟨b.entry+628,3,[]⟩,
    ⟨b.entry+631,6,[]⟩,
    ⟨b.entry+637,5,[(.read,cell p b 80,8)]⟩,
    ⟨b.entry+642,3,[]⟩,
    ⟨b.entry+645,3,[]⟩]
  | .reset => [⟨b.entry+753,3,[]⟩,
    ⟨b.entry+756,6,[]⟩,
    ⟨b.entry+762,5,[(.read,cell p b 80,8)]⟩,
    ⟨b.entry+767,3,[]⟩,
    ⟨b.entry+770,3,[]⟩]
  | .ack => [⟨b.entry+904,3,[]⟩,
    ⟨b.entry+907,6,[]⟩,
    ⟨b.entry+913,5,[(.read,cell p b 80,8)]⟩,
    ⟨b.entry+918,3,[]⟩,
    ⟨b.entry+921,3,[]⟩]

theorem pickScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (pickLog os.profile a.b j) := by
  have g := e.geometry
  have rd : reads os.profile a.b (cell os.profile a.b 80) 8 := .inr (.inr (.inr
    (g.frameRead (by cases os <;> decide) (by decide))))
  cases j
  · refine Scoped.cons (g.observed (d := 144) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 147) (w := 6)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 153) (w := 5)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 80,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 158) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 161) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 356) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 359) (w := 6)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 365) (w := 5)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 80,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 370) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 373) (w := 5)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.write,cell os.profile a.b 16,8)) (g.cellWrite (i := 16) (by cases os <;> decide)))) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 628) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 631) (w := 6)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 637) (w := 5)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 80,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 642) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 645) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 753) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 756) (w := 6)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 762) (w := 5)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 80,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 767) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 770) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 904) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 907) (w := 6)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 913) (w := 5)
      (by rw [size os];decide) (by decide) (singleAccess (x := (.read,cell os.profile a.b 80,8)) rd)) ?_
    refine Scoped.cons (g.observed (d := 918) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 921) (w := 3)
      (by rw [size os];decide) (by decide) noAccess) ?_
    exact .empty

def pickedSlots (j : NoticeSite) (record : Address) (slots : List (Nat × Address)) :=
  match j with
  | .data => (16,record)::slots
  | _ => slots

theorem pickRecord (e : Loaded l a) (act : Active a s (callOffset j.actionCall + 5))
    (ok : s.regs.rax = 0)
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((actionOut os.profile,BitVec.ofNat 64 (24+count))::slots))
    (fresh : j = .data → ∀ d ∈ slots.map Prod.fst, 16+8 ≤ d ∨ d+8 ≤ 16) :
    ∃ t, Path engine os.profile a.b (pickLog os.profile a.b j) s t ∧
      Active a t (handleStart j.handleSite) ∧
      RecordPointer j.handleSite t (actionRecord a.b count) ∧
      Installed os.profile a.b m (bytes t.mem) (pickedSlots j (actionRecord a.b count) slots) ∧
      t.regs.r13 = s.regs.r13 ∧
      (j = .data → t.regs.r12 = s.regs.r12) := by
  have g := e.geometry
  have saved := bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  have slot := bank.value _ _ List.mem_cons_self
  rw [show actionOut os.profile = 80 by cases os <;> rfl] at slot

  have loc : s.regs.rsp+80 = cell os.profile a.b 80 := by rw [act.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+80) = BitVec.ofNat 64 (24+count) := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (g.frameFit (d := 80) (by cases os <;> decide))]
    exact slot
  have dest : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [act.sp];rfl
  have pointer : s.mem.readSize .q (s.regs.rsp+80) + s.regs.r14 = actionRecord a.b count := by
    rw [value,act.actions,BitVec.add_comm];rfl
  cases j
  · have p0 : s.rip = a.b.entry+144 := act.pc
    let u1 := inst144 s
    have r0 := at_inst144 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+147 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+6}
    have r1 := at_inst147 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst147,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+153 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst153 u2
    have r2 := at_inst153 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+158 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst158 u3
    have r3 := at_inst158 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+161 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst161 u4
    have r4 := at_inst161 (s := u4) e act.frame act.live p4
    change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+164 := by
      change u4.rip+3 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨act.frame,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,saved,rfl,by intro bad;cases bad⟩
  · have p0 : s.rip = a.b.entry+356 := act.pc
    let u1 := inst356 s
    have r0 := at_inst356 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+359 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+6}
    have r1 := at_inst359 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst359,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+365 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst365 u2
    have r2 := at_inst365 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+370 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst370 u3
    have r3 := at_inst370 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+373 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst373 u4
    have r4 := at_inst373 (s := u4) e act.frame act.live p4
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r4
    change Path engine os.profile a.b [⟨u4.rip,5,[(.write,s.regs.rsp+16,8)]⟩] u4 u5 at r4
    rw [p4,dest] at r4
    have p5 : u5.rip = a.b.entry+378 := by
      change u4.rip+5 = _
      rw [p4,BitVec.add_assoc];rfl
    obtain ⟨frame,mem⟩ := store_at e act.frame (t := u5) (w := actionRecord a.b count)
      (g.cellWrite (i := 16) (by cases os <;> decide)) (by rw [← dest,← pointer];rfl)
    have stash := saved.push g (i := 16) (by cases os <;> decide) (by decide) (fresh rfl) mem
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨frame,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,stash,rfl,fun _ => rfl⟩
  · have p0 : s.rip = a.b.entry+628 := act.pc
    let u1 := inst628 s
    have r0 := at_inst628 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+631 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+6}
    have r1 := at_inst631 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst631,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+637 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst637 u2
    have r2 := at_inst637 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+642 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst642 u3
    have r3 := at_inst642 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+645 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst645 u4
    have r4 := at_inst645 (s := u4) e act.frame act.live p4
    change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+648 := by
      change u4.rip+3 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨act.frame,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,saved,rfl,by intro bad;cases bad⟩
  · have p0 : s.rip = a.b.entry+753 := act.pc
    let u1 := inst753 s
    have r0 := at_inst753 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+756 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+6}
    have r1 := at_inst756 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst756,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+762 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst762 u2
    have r2 := at_inst762 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+767 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst767 u3
    have r3 := at_inst767 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+770 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst770 u4
    have r4 := at_inst770 (s := u4) e act.frame act.live p4
    change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+773 := by
      change u4.rip+3 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨act.frame,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,saved,rfl,by intro bad;cases bad⟩
  · have p0 : s.rip = a.b.entry+904 := act.pc
    let u1 := inst904 s
    have r0 := at_inst904 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+907 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+6}
    have r1 := at_inst907 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst907,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+913 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst913 u2
    have r2 := at_inst913 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+918 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst918 u3
    have r3 := at_inst918 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+921 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst921 u4
    have r4 := at_inst921 (s := u4) e act.frame act.live p4
    change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+924 := by
      change u4.rip+3 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨act.frame,p5,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,saved,rfl,by intro bad;cases bad⟩

end Quic.StreamTell.X86_64
