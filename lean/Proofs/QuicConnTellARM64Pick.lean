import Proofs.QuicConnTellArguments
import Proofs.QuicConnTellARM64PublishAction

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def pickopenedLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+140,4,[]⟩,
   ⟨b.entry+144,4,[(.read,cell p b 144,8)]⟩,
   ⟨b.entry+148,4,[]⟩,
   ⟨b.entry+152,4,[]⟩]

theorem pickopenedScope (e : Loaded l a) : Scoped os.profile a.b (pickopenedLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 144)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 144,8)) (show reads os.profile a.b (cell os.profile a.b 144) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 144) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 148)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def pickfailedLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+480,4,[]⟩,
   ⟨b.entry+484,4,[(.read,cell p b 144,8)]⟩,
   ⟨b.entry+488,4,[]⟩,
   ⟨b.entry+492,4,[]⟩]

theorem pickfailedScope (e : Loaded l a) : Scoped os.profile a.b (pickfailedLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 480)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 144,8)) (show reads os.profile a.b (cell os.profile a.b 144) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 144) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def pickclosedLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+568,4,[]⟩,
   ⟨b.entry+572,4,[(.read,cell p b 144,8)]⟩,
   ⟨b.entry+576,4,[]⟩,
   ⟨b.entry+580,4,[]⟩]

theorem pickclosedScope (e : Loaded l a) : Scoped os.profile a.b (pickclosedLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 568)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 144,8)) (show reads os.profile a.b (cell os.profile a.b 144) 8 from .inr (.inr (.inr (.inr (g.frameRead (d := 144) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 576)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 580)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


def pickEnd : NoticeSite → Nat
  | .opened => 156
  | .failed => 496
  | .closed => 584

def pickLog (p : Profile) (b : Buffers) : NoticeSite → List Event
  | .opened => pickopenedLog p b
  | .failed => pickfailedLog p b
  | .closed => pickclosedLog p b

theorem pickScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (pickLog os.profile a.b j) := by
  cases j
  · exact pickopenedScope e
  · exact pickfailedScope e
  · exact pickclosedScope e

theorem pickRecord (e : Loaded l a) (act : Active a s (callOffset j.actionCall + 4))
    (ok : reg s 0 = 0)
    (bank : Installed os.profile a.b m (bytes s.mem)
      ((actionOut os.profile,BitVec.ofNat 64 (24+count))::slots)) :
    ∃ t, Path engine os.profile a.b (pickLog os.profile a.b j) s t ∧
      Active a t (pickEnd j) ∧
      reg t 20 = actionRecord a.b count ∧
      Installed os.profile a.b m (bytes t.mem) slots := by
  have g := e.geometry
  have saved := bank.forget (slots := slots) (fun _ h => List.mem_cons_of_mem _ h)
  have slot := bank.value _ _ List.mem_cons_self
  rw [show actionOut os.profile = 144 by cases os <;> rfl] at slot

  have loc : s.sp+144 = cell os.profile a.b 144 := by rw [act.sp];rfl
  have value : s.mem.read64 (s.sp+144) = BitVec.ofNat 64 (24+count) := by
    rw [loc,Quic.TPWrite.ARM64.read_word _ _ (g.frameFit (d := 144) (by cases os <;> decide))]
    exact slot
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change s.sp.toNat % 16 = 0
    rw [act.sp];exact g.fp_aligned
  have access : s.mem.canRead (s.sp+144) 8 = true :=
    act.frame.read e _ _ (by rw [loc];exact .inr (.inr (.inr (.inr (g.frameRead (d := 144) (by cases os <;> decide) (by decide))))))
  have pointer : reg s 28 + s.mem.read64 (s.sp+144) = actionRecord a.b count := by
    rw [value,act.actions];rfl
  cases j
  · have p0 : s.pc = a.b.entry+140 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst140 (s := s) e act.frame act.live p0
    rw [inst140,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+140,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+144 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst144 u1
    have r1 := at_inst144 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+144,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+148 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst148 u2
    have r2 := at_inst148 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+148,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+152 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst152 u3
    have r3 := at_inst152 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+152,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+156 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,
      pointer,saved⟩
  · have p0 : s.pc = a.b.entry+480 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst480 (s := s) e act.frame act.live p0
    rw [inst480,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+480,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+484 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst484 u1
    have r1 := at_inst484 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+484,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+488 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst488 u2
    have r2 := at_inst488 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+488,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+492 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst492 u3
    have r3 := at_inst492 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+492,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+496 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,
      pointer,saved⟩
  · have p0 : s.pc = a.b.entry+568 := act.pc
    let u1 := {s with pc := s.pc+4}
    have r0 := at_inst568 (s := s) e act.frame act.live p0
    rw [inst568,if_pos ok] at r0
    change Path engine os.profile a.b [⟨a.b.entry+568,4,[]⟩] s u1 at r0
    have p1 : u1.pc = a.b.entry+572 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    let u2 := inst572 u1
    have r1 := at_inst572 (s := u1) e act.frame act.live p1 al access
    change Path engine os.profile a.b [⟨a.b.entry+572,4,[(.read,s.sp+144,8)]⟩] u1 u2 at r1
    rw [loc] at r1
    have p2 : u2.pc = a.b.entry+576 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    let u3 := inst576 u2
    have r2 := at_inst576 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+576,4,[]⟩] u2 u3 at r2
    have p3 : u3.pc = a.b.entry+580 := by
      change u2.pc+4 = _
      rw [p2,BitVec.add_assoc];rfl
    let u4 := inst580 u3
    have r3 := at_inst580 (s := u3) e act.frame act.live p3
    change Path engine os.profile a.b [⟨a.b.entry+580,4,[]⟩] u3 u4 at r3
    have p4 : u4.pc = a.b.entry+584 := by
      change u3.pc+4 = _
      rw [p3,BitVec.add_assoc];rfl
    exact ⟨u4,r0.append (r1.append (r2.append r3)),
      ⟨act.frame,p4,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,
      pointer,saved⟩

end Quic.ConnTell.ARM64
