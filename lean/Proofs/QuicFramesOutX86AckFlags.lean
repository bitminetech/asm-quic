import Proofs.QuicFramesOutX86AckSites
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

def CountReg (s : Cpu) (v : Address) := s.regs.rcx = v

theorem ackRange {p : Profile} {b : Buffers} (g : Geometry p b) :
    inside b.state b.sprec 8 ∧ b.sprec.toNat%8 = 0 :=
  ⟨by simpa using g.spaceRead (i := 0) (by decide),
   by simpa using g.spaceAligned (i := 0) (by decide) (by decide)⟩

def ackNowLog (b : Buffers) : List Event :=
  [⟨b.entry+91,7,[(.read,b.sprec,8)]⟩,
   ⟨b.entry+98,2,[]⟩]

theorem ackNowScope (e : Loaded l a) : Scoped os.profile a.b (ackNowLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 91)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads os.profile a.b (a.b.sprec) 8 from .inl (ackRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 98)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackNow (e : Loaded l a) (h : Active a s 91 n) {flags : Address}
    (data : s.mem.readSize .q a.b.sprec = flags) :
    ∃ t, Path engine os.profile a.b (ackNowLog a.b) s t ∧ t.mem = s.mem ∧ (∀ v, CountReg s v → CountReg t v) ∧
      Active a t (if flags &&& 16 ≠ 0 then 183 else 100) n := by
  have p0 : s.rip = a.b.entry + 91 := h.pc
  have value : s.mem.readSize .q (s.regs.r14) = flags := by
    rw [h.sprec]; exact data
  let u1 := inst91 s
  have r0 := at_inst91 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.r14,8)]⟩] s u1 at r0
  rw [p0,h.sprec] at r0
  have p1 : u1.rip = a.b.entry + 98 := by
    change s.rip + 7 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst98 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst98 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (ackNowLog a.b) s (inst98 u1) :=
    r0.append (r1)
  have branch : Cc.ne.eval u1.flags = decide (flags &&& 16 ≠ 0) := by
    change (!Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.r14) &&& 16) s.undefBit.1 s.flags)) = _
    rw [logicZero,value]
    by_cases eq : flags &&& 16 = 0 <;> simp [eq]
  rw [inst98,branch] at path
  by_cases chosen : flags &&& 16 ≠ 0
  · have target : u1.rip+2+83 = a.b.entry+183 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+183) = true :=
      (e.executable _ (e.geometry.site (d := 183) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,(fun _ h => h),⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+100 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,(fun _ h => h),⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def ackSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+109,4,[]⟩,
   ⟨b.entry+113,2,[]⟩]

theorem ackSpaceScope (e : Loaded l a) : Scoped os.profile a.b (ackSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 109) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 113) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem ackSpace (e : Loaded l a) (h : Active a s 109 n) :
    ∃ t, Path engine os.profile a.b (ackSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 183 else 115) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst109 s
  have r0 := at_inst109 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+113 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst113 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (ackSpaceLog a.b) s (inst113 u) := by
    simpa [ackSpaceLog,observe,h.pc,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (a.b.space ≠ 2) := by
    change (!Cc.e.eval (Flags.sub .q s.regs.rbp 2 s.flags)) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst113,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.rip+2+68 = a.b.entry+183 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+183) = true :=
      (e.executable _ (e.geometry.site (d := 183) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+2 = a.b.entry+115 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
