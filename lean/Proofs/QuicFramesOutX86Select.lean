import Proofs.QuicFramesOutX86CloseSites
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

def appCloseLog (b : Buffers) : List Event :=
  [⟨b.entry+313,8,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+321,2,[]⟩]

theorem appCloseScope (e : Loaded l a) : Scoped os.profile a.b (appCloseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 313)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads os.profile a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 321)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem appClose (e : Loaded l a) (h : Active a s 313 n) {flags : Address}
    (data : guardWord a.b s = flags) :
    ∃ t, Path engine os.profile a.b (appCloseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 1024 = 0 then 350 else 323) n := by
  have p0 : s.rip = a.b.entry + 313 := h.pc
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags := by
    rw [h.connection]; exact data
  let u1 := inst313 s
  have r0 := at_inst313 (s := s) e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,8,[(.read,s.regs.rbx+72,8)]⟩] s u1 at r0
  rw [p0,h.connection] at r0
  have p1 : u1.rip = a.b.entry + 321 := by
    change s.rip + 8 = _
    rw [p0,BitVec.add_assoc]; rfl
  have r1 := at_inst321 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 (inst321 u1) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (appCloseLog a.b) s (inst321 u1) :=
    r0.append (r1)
  have branch : Cc.e.eval u1.flags = decide (flags &&& 1024 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rbx+72) &&& 1024) s.undefBit.1 s.flags) = _
    rw [logicZero,value]
  rw [inst321,branch] at path
  by_cases chosen : flags &&& 1024 = 0
  · have target : u1.rip+2+27 = a.b.entry+350 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+350) = true :=
      (e.executable _ (e.geometry.site (d := 350) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,chosen,if_true,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u1.rip+2 = a.b.entry+323 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,chosen,if_false,target] at path ⊢
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def spaceLog (b : Buffers) : List Event :=
  [⟨b.entry+323,4,[]⟩,
   ⟨b.entry+327,2,[]⟩]

theorem spaceScope (e : Loaded l a) : Scoped os.profile a.b (spaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 323) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 327) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem spaceGuard (e : Loaded l a) (h : Active a s 323 n) :
    ∃ t, Path engine os.profile a.b (spaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space ≠ 2 then 336 else 329) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst323 s
  have r0 := at_inst323 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+327 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst327 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (spaceLog a.b) s (inst327 u) := by
    simpa [spaceLog,observe,h.pc,p1] using r0.append r1
  have flag : Cc.ne.eval u.flags = decide (a.b.space ≠ 2) := by
    change (!Cc.e.eval (Flags.sub .q s.regs.rbp 2 s.flags)) = _
    rw [h.space,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst327,flag] at path
  by_cases take : a.b.space ≠ 2
  · have target : u.rip+2+7 = a.b.entry+336 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+336) = true :=
      (e.executable _ (e.geometry.site (d := 336) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+2 = a.b.entry+329 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
