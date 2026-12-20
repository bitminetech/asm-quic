import Proofs.QuicFramesOutX86ReadKeys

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

variable {n : Nat} {flags : Address}

def appAvailLog (b : Buffers) : List Event :=
  [⟨b.entry+520,6,[]⟩]

theorem appAvailScope (e : Loaded l a) : Scoped os.profile a.b (appAvailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 520)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem appAvail (e : Loaded l a) (h : Active a s 520 n)
    (data : Cc.ne.eval s.flags = decide (flags &&& 2 ≠ 0)) :
    ∃ t, Path engine os.profile a.b (appAvailLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2 ≠ 0 then 1242 else 526) n := by
  have p1 : s.rip = a.b.entry+520 := h.pc
  have path := at_inst520 e h.frame h.live p1
  change Path engine os.profile a.b [⟨s.rip,6,[]⟩] s (inst520 s) at path
  rw [p1,inst520,data] at path
  by_cases take : flags &&& 2 ≠ 0
  · have target : s.rip+6+716 = a.b.entry+1242 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : s.rip+6 = a.b.entry+526 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

def hsAvailLog (b : Buffers) : List Event :=
  [⟨b.entry+581,3,[]⟩,
   ⟨b.entry+584,2,[]⟩]

theorem hsAvailScope (e : Loaded l a) : Scoped os.profile a.b (hsAvailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 581)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 584)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem hsAvail (e : Loaded l a) (h : Active a s 581 n)
    (data : s.regs.rcx = flags) :
    ∃ t, Path engine os.profile a.b (hsAvailLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 2 = 0 then 595 else 586) n ∧ t.regs.rcx = flags := by
  let u := inst581 s
  have p1 : u.rip = a.b.entry+584 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r0 := at_inst581 e h.frame h.live h.pc
  have r1 := at_inst584 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (hsAvailLog a.b) s (inst584 u) := by
    simpa [observe,hsAvailLog,h.pc,p1] using r0.append r1
  have test : Cc.e.eval u.flags = decide (flags &&& 2 = 0) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rcx &&& 255) &&& 2) s.undefBit.1 s.flags) = _
    rw [data]
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval]
    apply Bool.eq_iff_iff.mpr
    simp
    rw [BitVec.and_assoc,BitVec.and_assoc];rfl
  rw [inst584,test] at path
  by_cases take : flags &&& 2 = 0
  · have target : u.rip+2+9 = a.b.entry+595 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 595) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,data⟩
  · have target : u.rip+2 = a.b.entry+586 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,data⟩

def hsDiscardLog (b : Buffers) : List Event :=
  [⟨b.entry+586,3,[]⟩,
   ⟨b.entry+589,6,[]⟩]

theorem hsDiscardScope (e : Loaded l a) : Scoped os.profile a.b (hsDiscardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 586)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 589)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem hsDiscard (e : Loaded l a) (h : Active a s 586 n)
    (data : s.regs.rcx = flags) :
    ∃ t, Path engine os.profile a.b (hsDiscardLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if flags &&& 4 = 0 then 1242 else 595) n := by
  let u := inst586 s
  have p1 : u.rip = a.b.entry+589 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r0 := at_inst586 e h.frame h.live h.pc
  have r1 := at_inst589 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (hsDiscardLog a.b) s (inst589 u) := by
    simpa [observe,hsDiscardLog,h.pc,p1] using r0.append r1
  have test : Cc.e.eval u.flags = decide (flags &&& 4 = 0) := by
    change Cc.e.eval (Flags.logic .b ((s.regs.rcx &&& 255) &&& 4) s.undefBit.1 s.flags) = _
    rw [data]
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval]
    apply Bool.eq_iff_iff.mpr
    simp
    rw [BitVec.and_assoc,BitVec.and_assoc];rfl
  rw [inst589,test] at path
  by_cases take : flags &&& 4 = 0
  · have target : u.rip+6+647 = a.b.entry+1242 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon := (e.executable _ (e.geometry.site (d := 1242) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : u.rip+6 = a.b.entry+595 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg take] at path ⊢
    rw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
