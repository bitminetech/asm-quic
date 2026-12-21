import Proofs.QuicConnTellArguments
import Proofs.QuicConnTellX86PublishAction

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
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

def pickopenedLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+139,3,[]⟩,
   ⟨b.entry+142,6,[]⟩,
   ⟨b.entry+148,5,[(.read,cell p b 80,8)]⟩,
   ⟨b.entry+153,3,[]⟩,
   ⟨b.entry+156,3,[]⟩]

theorem pickopenedScope (e : Loaded l a) : Scoped os.profile a.b (pickopenedLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 139)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 142)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,8)) (show reads os.profile a.b (cell os.profile a.b 80) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 153)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def pickfailedLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+514,3,[]⟩,
   ⟨b.entry+517,6,[]⟩,
   ⟨b.entry+523,5,[(.read,cell p b 80,8)]⟩,
   ⟨b.entry+528,3,[]⟩,
   ⟨b.entry+531,3,[]⟩]

theorem pickfailedScope (e : Loaded l a) : Scoped os.profile a.b (pickfailedLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 514)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 517)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 523)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,8)) (show reads os.profile a.b (cell os.profile a.b 80) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 528)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 531)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def pickclosedLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+609,3,[]⟩,
   ⟨b.entry+612,2,[]⟩,
   ⟨b.entry+614,5,[(.read,cell p b 80,8)]⟩,
   ⟨b.entry+619,3,[]⟩,
   ⟨b.entry+622,3,[]⟩]

theorem pickclosedScope (e : Loaded l a) : Scoped os.profile a.b (pickclosedLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 609)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 612)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 614)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,8)) (show reads os.profile a.b (cell os.profile a.b 80) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 619)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 622)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def pickEnd : NoticeSite → Nat
  | .opened => 159
  | .failed => 534
  | .closed => 625

def pickLog (p : Profile) (b : Buffers) : NoticeSite → List Event
  | .opened => pickopenedLog p b
  | .failed => pickfailedLog p b
  | .closed => pickclosedLog p b

theorem pickScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (pickLog os.profile a.b j) := by
  cases j
  · exact pickopenedScope e
  · exact pickfailedScope e
  · exact pickclosedScope e

theorem pickRecord (e : Loaded l a) (act : Active a s (callOffset j.actionCall + 5))
    (ok : s.regs.rax = 0)
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((actionOut os.profile,BitVec.ofNat 64 (24+count))::slots)) :
    ∃ t, Path engine os.profile a.b (pickLog os.profile a.b j) s t ∧
      Active a t (pickEnd j) ∧
      t.regs.rbp = actionRecord a.b count ∧
      Installed os.profile a.b m (bytes t.mem) slots := by
  have g := e.geometry
  have saved := bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  have slot := bank.value _ _ List.mem_cons_self
  rw [show actionOut os.profile = 80 by cases os <;> rfl] at slot

  have loc : s.regs.rsp+80 = cell os.profile a.b 80 := by rw [act.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+80) = BitVec.ofNat 64 (24+count) := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (g.frameFit (d := 80) (by cases os <;> decide))]
    exact slot
  have pointer : s.mem.readSize .q (s.regs.rsp+80) + s.regs.r14 = actionRecord a.b count := by
    rw [value,act.actions,BitVec.add_comm];rfl
  cases j
  · have p0 : s.rip = a.b.entry+139 := act.pc
    let u1 := inst139 s
    have r0 := at_inst139 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+142 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+6}
    have r1 := at_inst142 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst142,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+148 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst148 u2
    have r2 := at_inst148 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+153 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst153 u3
    have r3 := at_inst153 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+156 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst156 u4
    have r4 := at_inst156 (s := u4) e act.frame act.live p4
    change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+159 := by
      change u4.rip+3 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨act.frame,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,saved⟩
  · have p0 : s.rip = a.b.entry+514 := act.pc
    let u1 := inst514 s
    have r0 := at_inst514 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+517 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+6}
    have r1 := at_inst517 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst517,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+523 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst523 u2
    have r2 := at_inst523 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+528 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst528 u3
    have r3 := at_inst528 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+531 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst531 u4
    have r4 := at_inst531 (s := u4) e act.frame act.live p4
    change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+534 := by
      change u4.rip+3 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨act.frame,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,saved⟩
  · have p0 : s.rip = a.b.entry+609 := act.pc
    let u1 := inst609 s
    have r0 := at_inst609 (s := s) e act.frame act.live p0
    change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u1 at r0
    rw [p0] at r0
    have p1 : u1.rip = a.b.entry+612 := by
      change s.rip+3 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := {u1 with rip := u1.rip+2}
    have r1 := at_inst612 (s := u1) e act.frame act.live p1
    have test : Cc.ne.eval u1.flags = false := by
      change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = false
      rw [ok];rfl
    rw [inst612,if_neg (by rw [test];decide)] at r1
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 u2 at r1
    rw [p1] at r1
    have p2 : u2.rip = a.b.entry+614 := by
      change u1.rip+2 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst614 u2
    have r2 := at_inst614 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r2
    change Path engine os.profile a.b [⟨u2.rip,5,[(.read,s.regs.rsp+80,8)]⟩] u2 u3 at r2
    rw [p2,loc] at r2
    have p3 : u3.rip = a.b.entry+619 := by
      change u2.rip+5 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst619 u3
    have r3 := at_inst619 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨u3.rip,3,[]⟩] u3 u4 at r3
    rw [p3] at r3
    have p4 : u4.rip = a.b.entry+622 := by
      change u3.rip+3 = _
      rw [p3,BitVec.add_assoc];rfl
    let u5 := inst622 u4
    have r4 := at_inst622 (s := u4) e act.frame act.live p4
    change Path engine os.profile a.b [⟨u4.rip,3,[]⟩] u4 u5 at r4
    rw [p4] at r4
    have p5 : u5.rip = a.b.entry+625 := by
      change u4.rip+3 = _
      rw [p4,BitVec.add_assoc];rfl
    exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
      ⟨act.frame,p5,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,
      pointer,saved⟩

end Quic.ConnTell.X86_64
