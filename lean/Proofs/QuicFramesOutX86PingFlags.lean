import Proofs.QuicFramesOutX86PingSites
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

def pingSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+1140,4,[]⟩,
   ⟨b.entry+1144,2,[]⟩]

theorem pingSpaceScope (e : Loaded l a) : Scoped os.profile a.b (pingSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1140) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1144) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem pingSpace (e : Loaded l a) (h : Active a s 1140 n) :
    ∃ t, Path engine os.profile a.b (pingSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 1242 else 1146) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst1140 s
  have r0 := at_inst1140 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+1144 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1144 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (pingSpaceLog a.b) s (inst1144 u) := by
    simpa [pingSpaceLog,observe,h.pc,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (a.b.space ≠ 2) := by
    change (!Cc.e.eval (Flags.sub .q s.regs.rbp 2 s.flags)) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst1144,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.rip+2+96 = a.b.entry+1242 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1242) = true :=
      (e.executable _ (e.geometry.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+2 = a.b.entry+1146 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def applicationSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+1029,4,[]⟩,
   ⟨b.entry+1033,2,[]⟩]

theorem applicationSpaceScope (e : Loaded l a) : Scoped os.profile a.b (applicationSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1029) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1033) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem applicationSpace (e : Loaded l a) (h : Active a s 1029 n) :
    ∃ t, Path engine os.profile a.b (applicationSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 1117 else 1035) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst1029 s
  have r0 := at_inst1029 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+1033 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1033 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (applicationSpaceLog a.b) s (inst1033 u) := by
    simpa [applicationSpaceLog,observe,h.pc,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (a.b.space ≠ 2) := by
    change (!Cc.e.eval (Flags.sub .q s.regs.rbp 2 s.flags)) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst1033,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.rip+2+82 = a.b.entry+1117 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1117) = true :=
      (e.executable _ (e.geometry.site (d := 1117) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+2 = a.b.entry+1035 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def probeTestLog (b : Buffers) : List Event :=
  [⟨b.entry+1131,7,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+1138,2,[]⟩]

theorem probeTestScope (e : Loaded l a) : Scoped os.profile a.b (probeTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1131)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads os.profile a.b (a.b.sprec) 8 from .inl (ackRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 1138)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem probeTest (e : Loaded l a) (h : Active a s 1131 n) {flags : Address}
    (data : s.mem.readSize .q a.b.sprec = flags) :
    ∃ t, Path engine os.profile a.b (probeTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 8 ≠ 0 then 1156 else 1140) n := by
  have p0 : s.rip = a.b.entry + 1131 := h.pc
  have value : s.mem.readSize .q (s.regs.r14) = flags := by
    rw [h.sprec]; exact data
  let u1 := inst1131 s
  have r0 := at_inst1131 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.r14,8)]⟩] s u1 at r0
  rw [p0,h.sprec] at r0
  have p1 : u1.rip = a.b.entry + 1138 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst1138 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst1138 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (probeTestLog a.b) s (inst1138 u1) :=
    r0.append (r1)
  have branch : Cc.ne.eval u1.flags = decide (flags &&& 8 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.r14) &&& 8) s.undefBit.1 s.flags)) = _
    rw [logicZero,value]
    by_cases eq : flags &&& 8 = 0 <;> simp [eq]
  rw [inst1138,branch] at path
  by_cases chosen : flags &&& 8 ≠ 0
  · have target : u1.rip+2+16 = a.b.entry+1156 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1156) = true :=
      (e.executable _ (e.geometry.site (d := 1156) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+1140 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def elicitingTestLog (b : Buffers) : List Event :=
  [⟨b.entry+1121,8,[(.read,b.packet+40,8)]⟩,
   ⟨b.entry+1129,2,[]⟩]

theorem elicitingTestScope (e : Loaded l a) : Scoped os.profile a.b (elicitingTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1121)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.packet+40,8)) (show reads os.profile a.b (a.b.packet+40) 8 from .inr (.inr (.inl g.packetFlagsRange))))) ?_
  refine Scoped.cons (g.observed (d := 1129)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem elicitingTest (e : Loaded l a) (h : Active a s 1121 n) {flags : Address}
    (ptr : s.regs.rax = a.b.packet)
    (data : s.mem.readSize .q (a.b.packet+40) = flags) :
    ∃ t, Path engine os.profile a.b (elicitingTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2 ≠ 0 then 1238 else 1131) n := by
  have p0 : s.rip = a.b.entry + 1121 := h.pc
  have value : s.mem.readSize .q (s.regs.rax+40) = flags := by
    rw [ptr]; exact data
  let u1 := inst1121 s
  have r0 := at_inst1121 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rax+40,8)]⟩] s u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry + 1129 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst1129 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst1129 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (elicitingTestLog a.b) s (inst1129 u1) :=
    r0.append (r1)
  have branch : Cc.ne.eval u1.flags = decide (flags &&& 2 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rax+40) &&& 2) s.undefBit.1 s.flags)) = _
    rw [logicZero,value]
    by_cases eq : flags &&& 2 = 0 <;> simp [eq]
  rw [inst1129,branch] at path
  by_cases chosen : flags &&& 2 ≠ 0
  · have target : u1.rip+2+107 = a.b.entry+1238 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1238) = true :=
      (e.executable _ (e.geometry.site (d := 1238) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+1131 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
