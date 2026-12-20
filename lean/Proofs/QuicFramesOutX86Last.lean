import Proofs.QuicFramesOutX86LastSites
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

def final2Log (b : Buffers) : List Event :=
  [⟨b.entry+457,4,[]⟩,
   ⟨b.entry+461,6,[]⟩]

theorem final2Scope (e : Loaded l a) : Scoped os.profile a.b (final2Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 457) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 461) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem final2Guard (e : Loaded l a) (h : Active a s 457 n) :
    ∃ t, Path engine os.profile a.b (final2Log a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space = 2 then 595 else 467) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst457 s
  have r0 := at_inst457 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+461 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst461 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (final2Log a.b) s (inst461 u) := by
    simpa [final2Log,observe,h.pc,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (a.b.space = 2) := by
    change (Cc.e.eval (Flags.sub .q s.regs.rbp 2 s.flags)) = _
    rw [h.space,cmpEq]
    simp only [eq]
  rw [inst461,flag] at path
  by_cases take : a.b.space = 2
  · have target : u.rip+6+128 = a.b.entry+595 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+595) = true :=
      (e.executable _ (e.geometry.site (d := 595) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+6 = a.b.entry+467 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def final1Log (b : Buffers) : List Event :=
  [⟨b.entry+526,4,[]⟩,
   ⟨b.entry+530,2,[]⟩]

theorem final1Scope (e : Loaded l a) : Scoped os.profile a.b (final1Log a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 526) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 530) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem final1Guard (e : Loaded l a) (h : Active a s 526 n) :
    ∃ t, Path engine os.profile a.b (final1Log a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.space = 1 then 595 else 532) n := by
  have eq : BitVec.ofNat 64 a.b.space = 1 ↔ a.b.space = 1 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  let u := inst526 s
  have r0 := at_inst526 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+530 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst530 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (final1Log a.b) s (inst530 u) := by
    simpa [final1Log,observe,h.pc,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = decide (a.b.space = 1) := by
    change (Cc.e.eval (Flags.sub .q s.regs.rbp 1 s.flags)) = _
    rw [h.space,cmpEq]
    simp only [eq]
  rw [inst530,flag] at path
  by_cases take : a.b.space = 1
  · have target : u.rip+2+63 = a.b.entry+595 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+595) = true :=
      (e.executable _ (e.geometry.site (d := 595) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    rw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+2 = a.b.entry+532 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
