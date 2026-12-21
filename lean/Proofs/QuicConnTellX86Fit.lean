import Proofs.QuicConnTellX86QueryRoom
import Proofs.QuicConnTellX86Compare

namespace Quic.ConnTell.X86_64
open X86
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.ConnTell.Cursor} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

open Quic.TPWrite.X86_64 (read_word)

def roomResumePC : NoticeSite → Nat
  | .opened => 84
  | .failed => 461
  | .closed => 560

def roomComparePC : NoticeSite → Nat
  | .opened => 89
  | .failed => 466
  | .closed => 565

def roomBranchPC : NoticeSite → Nat
  | .opened => 95
  | .failed => 470
  | .closed => 569

def roomFitsPC : NoticeSite → Nat
  | .opened => 101
  | .failed => 476
  | .closed => 571

def requiredSpace : NoticeSite → Nat
  | .opened => 216
  | .failed => 48
  | .closed => 48

def fitLog (p : Profile) (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (roomResumePC j),5,[(.read,cell p b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (roomComparePC j),roomBranchPC j - roomComparePC j,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (roomBranchPC j),roomFitsPC j - roomBranchPC j,[]⟩]

theorem fitScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (fitLog os.profile a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := roomResumePC j)
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 32,8))
      (show reads os.profile a.b (cell os.profile a.b 32) 8 from
        .inr (.inr (.inr (.inr (g.frameRead (d := 32) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := roomComparePC j)
    (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := roomBranchPC j)
    (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) ?_
  exact .empty

theorem fitPath {v : Address} (e : Loaded l a)
    (act : Active a s (callOffset j.roomCall + 5))
    (cellValue : wordAt (bytes s.mem) (cell os.profile a.b (sharedOffset os.profile)) = v) :
    ∃ t, Path engine os.profile a.b (fitLog os.profile a.b j) s t ∧
      Active a t (if v.toNat < requiredSpace j then 669 else roomFitsPC j) ∧
      t.mem = s.mem ∧ t.regs.rax = v ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have g := e.geometry
  have slot : wordAt (bytes s.mem) (cell os.profile a.b 32) = v := by
    rw [show (32 : Nat) = sharedOffset os.profile by cases os <;> rfl];exact cellValue
  have loc : s.regs.rsp+32 = cell os.profile a.b 32 := by rw [act.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+32) = v := by
    rw [loc,read_word _ _ (g.frameFit (d := 32) (by cases os <;> decide))]
    exact slot
  have canon : canonical (a.b.entry+669) = true :=
    (e.executable _ (g.site (d := 669) (by rw [size os];decide))).2
  cases j
  · have p0 : s.rip = a.b.entry+84 := act.pc
    let u1 := inst84 s
    let u2 := inst89 u1
    have p1 : u1.rip = a.b.entry+89 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+95 := by
      change u1.rip+6 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst84 e act.frame act.live p0
    have r1 := at_inst89 (s := u1) e act.frame act.live p1
    have r2 := at_inst95 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst95 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .opened) s (inst95 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 216) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 216 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst95,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 216 then 669 else 101) ∧ _
    by_cases lt : v.toNat < 216
    · have addr : u2.rip+6+(568) = a.b.entry+669 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+6 = a.b.entry+101 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+461 := act.pc
    let u1 := inst461 s
    let u2 := inst466 u1
    have p1 : u1.rip = a.b.entry+466 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+470 := by
      change u1.rip+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst461 e act.frame act.live p0
    have r1 := at_inst466 (s := u1) e act.frame act.live p1
    have r2 := at_inst470 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst470 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .failed) s (inst470 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 48) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 48 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst470,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 48 then 669 else 476) ∧ _
    by_cases lt : v.toNat < 48
    · have addr : u2.rip+6+(193) = a.b.entry+669 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+6 = a.b.entry+476 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+560 := act.pc
    let u1 := inst560 s
    let u2 := inst565 u1
    have p1 : u1.rip = a.b.entry+565 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+569 := by
      change u1.rip+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst560 e act.frame act.live p0
    have r1 := at_inst565 (s := u1) e act.frame act.live p1
    have r2 := at_inst569 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 (inst569 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .closed) s (inst569 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 48) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 48 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst569,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 48 then 669 else 571) ∧ _
    by_cases lt : v.toNat < 48
    · have addr : u2.rip+2+(98) = a.b.entry+669 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+2 = a.b.entry+571 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩

end Quic.ConnTell.X86_64
