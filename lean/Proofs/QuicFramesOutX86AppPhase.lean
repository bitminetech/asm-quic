import Proofs.QuicFramesOutX86AppBack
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

variable {q : Quic.FramesOut.State}

def applicationPhaseLog (b : Buffers) : List Event :=
  [⟨b.entry+1035,5,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+1040,2,[]⟩]

theorem applicationPhaseScope (e : Loaded l a) : Scoped os.profile a.b (applicationPhaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1035) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.connection+8,8))
      (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connectionRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1040) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem applicationPhase (e : Loaded l a) (h : Active a s 1035 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (dv : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (applicationPhaseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.phase ≠ 2 then 1117 else 1042) n := by
  have g := e.geometry
  have hit := g.connectionRead (i := 8) (by decide)
  have loc : s.regs.rbx+8 = a.b.connection+8 := by rw [h.connection]
  have fit : (a.b.connection+8).toNat+8 ≤ 2^64 := subvalid g.state hit
  have value : s.mem.readSize .q (s.regs.rbx+8) = a.b.phase.toBitVec := by
    rw [loc]
    exact (dv.appField g bank (i := 8) (by decide)
      (by intro y;have := g.space;cases y <;> simp only [Field.index] <;> omega)
      (word := a.initial.mem.readSize .q) (fun _ ok => read_word _ _ ok) (fun _ ok => read_word _ _ ok)).trans e.fields.phase
  have eq : (a.b.phase.toBitVec = 2) ↔ a.b.phase = 2 := by
    change a.b.phase.toBitVec = (2 : UInt64).toBitVec ↔ _
    exact ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  let v := inst1035 s
  have r0 := at_inst1035 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rbx+8,8)]⟩] s v at r0
  rw [h.pc,loc] at r0
  have p1 : v.rip = a.b.entry+1040 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst1040 (s := v) e h.frame h.live p1
  have path : Path engine os.profile a.b (applicationPhaseLog a.b) s (inst1040 v) := by
    simpa [observe,p1,applicationPhaseLog] using r0.append r1
  have flag : Cc.ne.eval v.flags = decide (a.b.phase ≠ 2) := by
    change (!Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 2 s.flags)) = _
    rw [value,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst1040,flag] at path
  by_cases take : a.b.phase ≠ 2
  · have target : v.rip+2+75 = a.b.entry+1117 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1117) = true :=
      (e.executable _ (g.site (d := 1117) (by rw [size os];decide))).2
    simp [take] at path ⊢
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩
  · have target : v.rip+2 = a.b.entry+1042 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.sprec,h.space,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩⟩

end Quic.FramesOut.X86_64
