import Proofs.QuicStreamTellARM64FitSites

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

open Quic.TPWrite.ARM64 (read_word)

def roomResumePC : NoticeSite → Nat
  | .opened => 116
  | .data => 284
  | .fin => 576
  | .reset => 696
  | .ack => 828

def roomComparePC : NoticeSite → Nat
  | .opened => 120
  | .data => 288
  | .fin => 580
  | .reset => 700
  | .ack => 832

def roomBranchPC : NoticeSite → Nat
  | .opened => 124
  | .data => 292
  | .fin => 584
  | .reset => 704
  | .ack => 836

def roomFitsPC : NoticeSite → Nat
  | .opened => 128
  | .data => 296
  | .fin => 588
  | .reset => 708
  | .ack => 840

def requiredSpace : NoticeSite → Nat
  | .opened => 40
  | .data => 40
  | .fin => 24
  | .reset => 32
  | .ack => 32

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
        .inr (.inr (.inr (g.frameRead (d := 96) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := roomComparePC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := roomBranchPC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

theorem fitPath {v : Address} (e : Loaded l a)
    (act : Active a s (callOffset j.roomCall + 4))
    (cellValue : wordAt (bytes s.mem) (cell os.profile a.b (sharedOffset os.profile)) = v) :
    ∃ t, Path engine os.profile a.b (fitLog os.profile a.b j) s t ∧
      Active a t (if v.toNat < requiredSpace j then 1064 else roomFitsPC j) ∧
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
    act.frame.read e _ _ (by rw [loc]; exact .inr (.inr (.inr (g.frameRead (d := 96) (by cases os <;> decide) (by decide)))))
  cases j
  · have p0 : s.pc = a.b.entry+116 := act.pc
    let u1 := inst116 s
    let u2 := inst120 u1
    have p1 : u1.pc = a.b.entry+120 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+124 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst116 e act.frame act.live p0 al access
    have r1 := at_inst120 (s := u1) e act.frame act.live p1
    have r2 := at_inst124 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+116,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .opened) s (inst124 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 40) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(40#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst124,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 40 then 1064 else 128) ∧ _
    by_cases lt : v.toNat < 40
    · have addr : u2.pc+940 = a.b.entry+1064 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+128 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+284 := act.pc
    let u1 := inst284 s
    let u2 := inst288 u1
    have p1 : u1.pc = a.b.entry+288 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+292 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst284 e act.frame act.live p0 al access
    have r1 := at_inst288 (s := u1) e act.frame act.live p1
    have r2 := at_inst292 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+284,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .data) s (inst292 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 40) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(40#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst292,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 40 then 1064 else 296) ∧ _
    by_cases lt : v.toNat < 40
    · have addr : u2.pc+772 = a.b.entry+1064 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+296 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+576 := act.pc
    let u1 := inst576 s
    let u2 := inst580 u1
    have p1 : u1.pc = a.b.entry+580 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+584 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst576 e act.frame act.live p0 al access
    have r1 := at_inst580 (s := u1) e act.frame act.live p1
    have r2 := at_inst584 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+576,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .fin) s (inst584 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 24) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(24#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst584,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 24 then 1064 else 588) ∧ _
    by_cases lt : v.toNat < 24
    · have addr : u2.pc+480 = a.b.entry+1064 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+588 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+696 := act.pc
    let u1 := inst696 s
    let u2 := inst700 u1
    have p1 : u1.pc = a.b.entry+700 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+704 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst696 e act.frame act.live p0 al access
    have r1 := at_inst700 (s := u1) e act.frame act.live p1
    have r2 := at_inst704 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+696,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .reset) s (inst704 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 32) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(32#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst704,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 32 then 1064 else 708) ∧ _
    by_cases lt : v.toNat < 32
    · have addr : u2.pc+360 = a.b.entry+1064 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+708 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.pc = a.b.entry+828 := act.pc
    let u1 := inst828 s
    let u2 := inst832 u1
    have p1 : u1.pc = a.b.entry+832 := by
      change s.pc+4 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.pc = a.b.entry+836 := by
      change u1.pc+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst828 e act.frame act.live p0 al access
    have r1 := at_inst832 (s := u1) e act.frame act.live p1
    have r2 := at_inst836 (s := u2) e act.frame act.live p2
    change Path engine os.profile a.b [⟨a.b.entry+828,4,[(.read,s.sp+96,8)]⟩] s u1 at r0
    rw [loc] at r0
    have path : Path engine os.profile a.b (fitLog os.profile a.b .ack) s (inst836 u2) :=
      r0.append (r1.append r2)
    have test : Arm64.ConditionHolds .CC u2.pstate = decide (v.toNat < 32) := by
      change Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (s.mem.read64 (s.sp+96)) (~~~(32#64)) true).2 = _
      rw [value,unsignedBelow];rfl
    rw [inst836,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 32 then 1064 else 840) ∧ _
    by_cases lt : v.toNat < 32
    · have addr : u2.pc+228 = a.b.entry+1064 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.pc+4 = a.b.entry+840 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.freed,act.live,act.vectors,act.platform⟩,rfl,value,rfl,rfl⟩

end Quic.StreamTell.ARM64
