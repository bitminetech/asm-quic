import Proofs.QuicConnTellARM64QueryRoom
import Proofs.QuicConnTellARM64Compare

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.ConnTell.Cursor} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

open Quic.TPWrite.ARM64 (read_word)

def roomResumePC : NoticeSite → Nat
  | .opened => 96
  | .failed => 436
  | .closed => 524

def roomComparePC : NoticeSite → Nat
  | .opened => 100
  | .failed => 440
  | .closed => 528

def roomBranchPC : NoticeSite → Nat
  | .opened => 104
  | .failed => 444
  | .closed => 532

def roomFitsPC : NoticeSite → Nat
  | .opened => 108
  | .failed => 448
  | .closed => 536

def requiredSpace : NoticeSite → Nat
  | .opened => 216
  | .failed => 48
  | .closed => 48

def fitLog (p : Profile) (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (roomResumePC j),4,[(.read,cell p b 96,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (roomComparePC j),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (roomBranchPC j),4,[]⟩]

theorem fitScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (fitLog os.profile a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := roomResumePC j)
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 96,8))
      (show reads os.profile a.b (cell os.profile a.b 96) 8 from
        .inr (.inr (.inr (.inr (g.frameRead (d := 96) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := roomComparePC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := roomBranchPC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

theorem fitPath {v : Address} (e : Loaded l a)
    (act : Active a s (callOffset j.roomCall + 4))
    (cellValue : wordAt (bytes s.mem) (cell os.profile a.b (sharedOffset os.profile)) = v) :
    ∃ t, Path engine os.profile a.b (fitLog os.profile a.b j) s t ∧
      Active a t (if v.toNat < requiredSpace j then 636 else roomFitsPC j) ∧
      t.mem = s.mem ∧ reg t 0 = v ∧
      reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 := by
  have g := e.geometry
  have slot : wordAt (bytes s.mem) (cell os.profile a.b 96) = v := by
    rw [show (96 : Nat) = sharedOffset os.profile by cases os <;> rfl];exact cellValue
  have loc : s.sp+96 = cell os.profile a.b 96 := by rw [act.sp];rfl
  have value : s.mem.read64 (s.sp+96) = v := by
    rw [loc,read_word _ _ (g.frameFit (d := 96) (by cases os <;> decide))]
    exact slot
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    change s.sp.toNat % 16 = 0
    rw [act.sp]
    exact g.fp_aligned
  have access : s.mem.canRead (s.sp+96) 8 = true :=
    act.frame.read e _ _ (by rw [loc]; exact .inr (.inr (.inr (.inr (g.frameRead (d := 96) (by cases os <;> decide) (by decide))))))
  cases j
  · have p0 : s.pc = a.b.entry+96 := act.pc
    let u1 := inst96 s
    let u2 := inst100 u1
    have p1 : u1.pc = a.b.entry+100 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+104 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst96 e act.frame act.live p0 al access
    have r1 := at_inst100 (s := u1) e act.frame act.live p1
    have r2 := at_inst104 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+96,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .opened) s (inst104 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 216) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(216#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst104,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 216 then 636 else 108) ∧ _
    by_cases lt : v.toNat < 216
    · have addr : u2.pc+532 = a.b.entry+636 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+108 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+436 := act.pc
    let u1 := inst436 s
    let u2 := inst440 u1
    have p1 : u1.pc = a.b.entry+440 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+444 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst436 e act.frame act.live p0 al access
    have r1 := at_inst440 (s := u1) e act.frame act.live p1
    have r2 := at_inst444 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+436,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .failed) s (inst444 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 48) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(48#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst444,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 48 then 636 else 448) ∧ _
    by_cases lt : v.toNat < 48
    · have addr : u2.pc+192 = a.b.entry+636 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+448 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+524 := act.pc
    let u1 := inst524 s
    let u2 := inst528 u1
    have p1 : u1.pc = a.b.entry+528 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+532 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst524 e act.frame act.live p0 al access
    have r1 := at_inst528 (s := u1) e act.frame act.live p1
    have r2 := at_inst532 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+524,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .closed) s (inst532 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 48) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(48#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst532,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 48 then 636 else 536) ∧ _
    by_cases lt : v.toNat < 48
    · have addr : u2.pc+104 = a.b.entry+636 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+536 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.reserve,act.connection,
        act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩

end Quic.ConnTell.ARM64
