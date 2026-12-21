import Proofs.QuicFramesOutARM64AppBack
import Proofs.QuicFramesOutARM64PingSites
import Proofs.QuicFramesOutWord

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}

def applicationPhaseLog (b : Buffers) : List Event :=
  [⟨b.entry+960,4,[(.read,b.connection+8,8)]⟩,
   ⟨b.entry+964,4,[]⟩,
   ⟨b.entry+968,4,[]⟩]

theorem applicationPhaseScope (e : Loaded l a) : Scoped os.profile a.b (applicationPhaseLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 960) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,a.b.connection+8,8))
      (show reads os.profile a.b (a.b.connection+8) 8 from .inl (g.connectionRead (i := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 964) (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 968) (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem applicationPhase (e : Loaded l a) (h : Active a s 960 n)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (dv : DataView os.profile a.b (bytes a.initial.mem) m q) :
    ∃ t, Path engine os.profile a.b (applicationPhaseLog a.b) s t ∧ t.mem = s.mem ∧
      Active a t (if a.b.phase ≠ 2 then 1028 else 972) n := by
  have g := e.geometry
  have hit := g.connectionRead (i := 8) (by decide)
  have loc : reg s 19+8 = a.b.connection+8 := by rw [h.connection]
  have fit : (a.b.connection+8).toNat+8 ≤ 2^64 := subvalid g.state hit
  have value : s.mem.read64 (reg s 19+8) = a.b.phase.toBitVec := by
    rw [loc]
    exact (dv.appField g bank (i := 8) (by decide)
      (by intro y;have := g.space;cases y <;> simp only [Field.index] <;> omega)
      (word := a.initial.mem.read64) (fun _ ok => read_word _ _ ok) (fun _ ok => read_word _ _ ok)).trans e.fields.phase
  have eq : (a.b.phase.toBitVec = 2) ↔ a.b.phase = 2 := by
    change a.b.phase.toBitVec = (2 : UInt64).toBitVec ↔ _
    exact ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  let u := inst960 s
  have r0 := at_inst960 e h.frame h.live h.pc
    (h.frame.read e _ _ (by rw [loc];exact .inl hit))
  change Path engine os.profile a.b [⟨a.b.entry+960,4,[(.read,reg s 19+8,8)]⟩] s u at r0
  rw [loc] at r0
  have p1 : u.pc = a.b.entry+964 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst964 (s := u) e h.frame h.live p1
  let v := inst964 u
  have p2 : v.pc = a.b.entry+968 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst968 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (applicationPhaseLog a.b) s (inst968 v) := by
    exact r0.append (r1.append r2)
  have flag : ConditionHolds .NE v.pstate = decide (a.b.phase ≠ 2) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (s.mem.read64 (reg s 19+8)) (~~~(2#64)) true).2) = _
    rw [value,cmpEq]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
    exact not_congr eq
  rw [inst968,flag] at path
  by_cases take : a.b.phase ≠ 2
  · have target : v.pc+60 = a.b.entry+1028 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩
  · have target : v.pc+4 = a.b.entry+972 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp [take] at path ⊢
    erw [target] at path
    exact ⟨_,path,rfl,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,
      h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩⟩

end Quic.FramesOut.ARM64
