import Proofs.QuicStreamTellX86FitSites

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

open Quic.TPWrite.X86_64 (read_word)

def roomResumePC : NoticeSite → Nat
  | .opened => 91
  | .data => 275
  | .fin => 575
  | .reset => 700
  | .ack => 851

def roomComparePC : NoticeSite → Nat
  | .opened => 96
  | .data => 280
  | .fin => 580
  | .reset => 705
  | .ack => 856

def roomBranchPC : NoticeSite → Nat
  | .opened => 100
  | .data => 284
  | .fin => 584
  | .reset => 709
  | .ack => 860

def roomFitsPC : NoticeSite → Nat
  | .opened => 106
  | .data => 290
  | .fin => 590
  | .reset => 715
  | .ack => 866

def requiredSpace : NoticeSite → Nat
  | .opened => 40
  | .data => 40
  | .fin => 24
  | .reset => 32
  | .ack => 32

def fitLog (p : Profile) (b : Buffers) (j : NoticeSite) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (roomResumePC j),5,[(.read,cell p b 32,8)]⟩,
   ⟨b.entry + BitVec.ofNat 64 (roomComparePC j),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (roomBranchPC j),6,[]⟩]

theorem fitScope (e : Loaded l a) (j : NoticeSite) : Scoped os.profile a.b (fitLog os.profile a.b j) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := roomResumePC j)
    (by rw [size os];cases j <;> decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 32,8))
      (show reads os.profile a.b (cell os.profile a.b 32) 8 from
        .inr (.inr (.inr (g.frameRead (d := 32) (by cases os <;> decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := roomComparePC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := roomBranchPC j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) ?_
  exact .empty

theorem fitPath {v : Address} (e : Loaded l a)
    (act : Active a s (callOffset j.roomCall + 5))
    (cellValue : wordAt (bytes s.mem) (cell os.profile a.b (sharedOffset os.profile)) = v) :
    ∃ t, Path engine os.profile a.b (fitLog os.profile a.b j) s t ∧
      Active a t (if v.toNat < requiredSpace j then 1125 else roomFitsPC j) ∧
      t.mem = s.mem ∧ t.regs.rax = v ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 := by
  have g := e.geometry
  have slot : wordAt (bytes s.mem) (cell os.profile a.b 32) = v := by
    rw [show (32 : Nat) = sharedOffset os.profile by cases os <;> rfl];exact cellValue
  have loc : s.regs.rsp+32 = cell os.profile a.b 32 := by rw [act.sp];rfl
  have value : s.mem.readSize .q (s.regs.rsp+32) = v := by
    rw [loc,read_word _ _ (g.frameFit (d := 32) (by cases os <;> decide))]
    exact slot
  have canon : canonical (a.b.entry+1125) = true :=
    (e.executable _ (g.site (d := 1125) (by rw [size os];decide))).2
  cases j
  · have p0 : s.rip = a.b.entry+91 := act.pc
    let u1 := inst91 s
    let u2 := inst96 u1
    have p1 : u1.rip = a.b.entry+96 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+100 := by
      change u1.rip+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst91 e act.frame act.live p0
    have r1 := at_inst96 (s := u1) e act.frame act.live p1
    have r2 := at_inst100 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst100 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .opened) s (inst100 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 40) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 40 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst100,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 40 then 1125 else 106) ∧ _
    by_cases lt : v.toNat < 40
    · have addr : u2.rip+6+(1019) = a.b.entry+1125 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+6 = a.b.entry+106 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+275 := act.pc
    let u1 := inst275 s
    let u2 := inst280 u1
    have p1 : u1.rip = a.b.entry+280 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+284 := by
      change u1.rip+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst275 e act.frame act.live p0
    have r1 := at_inst280 (s := u1) e act.frame act.live p1
    have r2 := at_inst284 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst284 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .data) s (inst284 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 40) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 40 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst284,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 40 then 1125 else 290) ∧ _
    by_cases lt : v.toNat < 40
    · have addr : u2.rip+6+(835) = a.b.entry+1125 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+6 = a.b.entry+290 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+575 := act.pc
    let u1 := inst575 s
    let u2 := inst580 u1
    have p1 : u1.rip = a.b.entry+580 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+584 := by
      change u1.rip+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst575 e act.frame act.live p0
    have r1 := at_inst580 (s := u1) e act.frame act.live p1
    have r2 := at_inst584 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst584 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .fin) s (inst584 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 24) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 24 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst584,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 24 then 1125 else 590) ∧ _
    by_cases lt : v.toNat < 24
    · have addr : u2.rip+6+(535) = a.b.entry+1125 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+6 = a.b.entry+590 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+700 := act.pc
    let u1 := inst700 s
    let u2 := inst705 u1
    have p1 : u1.rip = a.b.entry+705 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+709 := by
      change u1.rip+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst700 e act.frame act.live p0
    have r1 := at_inst705 (s := u1) e act.frame act.live p1
    have r2 := at_inst709 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst709 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .reset) s (inst709 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 32) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 32 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst709,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 32 then 1125 else 715) ∧ _
    by_cases lt : v.toNat < 32
    · have addr : u2.rip+6+(410) = a.b.entry+1125 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+6 = a.b.entry+715 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
  · have p0 : s.rip = a.b.entry+851 := act.pc
    let u1 := inst851 s
    let u2 := inst856 u1
    have p1 : u1.rip = a.b.entry+856 := by
      change s.rip+5 = _
      rw [p0,BitVec.add_assoc];rfl
    have p2 : u2.rip = a.b.entry+860 := by
      change u1.rip+4 = _
      rw [p1,BitVec.add_assoc];rfl
    have r0 := at_inst851 e act.frame act.live p0
    have r1 := at_inst856 (s := u1) e act.frame act.live p1
    have r2 := at_inst860 (s := u2) e act.frame act.live p2
    simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
    change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+32,8)]⟩] s u1 at r0
    rw [p0,loc] at r0
    change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
    change Path engine os.profile a.b [⟨u2.rip,6,[]⟩] u2 (inst860 u2) at r2
    rw [p1] at r1
    rw [p2] at r2
    have path : Path engine os.profile a.b (fitLog os.profile a.b .ack) s (inst860 u2) :=
      r0.append (r1.append r2)
    have test : Cc.b.eval u2.flags = decide (v.toNat < 32) := by
      change Cc.b.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+32)) 32 u1.flags) = _
      rw [value,unsignedBelow];rfl
    rw [inst860,test] at path
    change ∃ t, _ ∧ Active a t (if v.toNat < 32 then 1125 else 866) ∧ _
    by_cases lt : v.toNat < 32
    · have addr : u2.rip+6+(259) = a.b.entry+1125 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_pos lt] at path ⊢
      erw [addr,Cpu.setRipChecked,if_pos canon] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩
    · have addr : u2.rip+6 = a.b.entry+866 := by
        rw [p2];simp only [BitVec.add_assoc];rfl
      simp only [decide_eq_true_eq,if_neg lt] at path ⊢
      erw [addr] at path
      exact ⟨_,path,⟨act.frame,rfl,act.sp,act.arena,act.actions,act.stream,act.connection,
        act.live,act.direction,act.ambient⟩,rfl,value,rfl,rfl⟩

end Quic.StreamTell.X86_64
