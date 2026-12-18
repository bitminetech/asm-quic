import Proofs.QuicFrameCloseARM64Restore

namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes}

set_option linter.unusedSimpArgs false
set_option maxRecDepth 50000

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 116, 4, [(.read, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 120, 4, [(.read, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 124, 4, [(.read, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 128, 4, [(.read, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 132, 4, []⟩]

theorem restore_exit {code : Address} (e : Loaded load a) (c : Control a m s) (pc : s.pc = (buffers a).entry + 116) (result : reg s 0 = code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes t.mem = bytes s.mem := by
  have p29 : At a s 116 := c.atPC pc
  let u30 := opa94363f7 s
  have w6 := restore_word e c 6 (by simp [saved]) (s.sp+48) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w7 := restore_word e c 7 (by simp [saved]) (s.sp+48+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r29 := site29 e p29 (aligned_sp e c.sp) w6.1 w7.1
  let u31 := opa9425bf5 u30
  have p30 : At a u30 120 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have w4 := restore_word e c 4 (by simp [saved]) (s.sp+32) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w5 := restore_word e c 5 (by simp [saved]) (s.sp+32+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r30 := site30 e p30 (aligned_sp e c.sp) w4.1 w5.1
  let u32 := opa94153f3 u31
  have p31 : At a u31 124 := by
    refine ⟨?_,c.live,c.frame⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have w2 := restore_word e c 2 (by simp [saved]) (s.sp+16) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w3 := restore_word e c 3 (by simp [saved]) (s.sp+16+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r31 := site31 e p31 (aligned_sp e c.sp) w2.1 w3.1
  let u33 := opa8c67bfd u32
  have p32 : At a u32 128 := by
    refine ⟨?_,c.live,c.frame⟩
    change u31.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have w0 := restore_word e c 0 (by simp [saved]) (s.sp) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w1 := restore_word e c 1 (by simp [saved]) (s.sp+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r32 := site32 e p32 (aligned_sp e c.sp) w0.1 w1.1
  let u34 := opd65f03c0 u33
  have p33 : At a u33 132 := by
    refine ⟨?_,c.live,c.frame⟩
    change u32.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have r33 := site33 e p33
  have path := ((((r29.append r30).append r31).append r32).append r33)
  have restoredPC : u34.pc = (buffers a).ret := w1.2.trans e.returning
  have stack : u34.sp = (buffers a).sp := by
    change s.sp + 96 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat → u34.readReg64 (.gpr j) = a.initial.readReg64 (.gpr j) := by
    intro j bound
    have cases : j = 18#5 ∨ j = 19#5 ∨ j = 20#5 ∨ j = 21#5 ∨ j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 ∨ j = 27#5 ∨ j = 28#5 ∨ j = 29#5 ∨ j = 30#5 ∨ j = 31#5 := by
      bv_omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c.reserved.1
    · exact w2.2
    · exact w3.2
    · exact w4.2
    · exact w5.2
    · exact w6.2
    · exact w7.2
    · exact c.reserved.2.1
    · exact c.reserved.2.2.1
    · exact c.reserved.2.2.2.1
    · exact c.reserved.2.2.2.2.1
    · exact w0.2
    · exact w1.2
    · exact c.reserved.2.2.2.2.2
  refine ⟨u34,?_,restored e c rfl rfl restoredPC result stack rfl rfl rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  have norm : frameBase (buffers a) + 0 = frameBase (buffers a) := by simp
  have log : exitLog (buffers a) =
      [observe (buffers a).entry 29 s,
       observe (buffers a).entry 30 u30,
       observe (buffers a).entry 31 u31,
       observe (buffers a).entry 32 u32,
       observe (buffers a).entry 33 u33] := by
    simp only [exitLog,List.drop_succ_cons,List.drop_zero,observe, norm]
    rw [show s.sp = frameBase (buffers a) from c.sp,
      show u30.sp = frameBase (buffers a) from c.sp,
      show u31.sp = frameBase (buffers a) from c.sp,
      show u32.sp = frameBase (buffers a) from c.sp]
    rfl
  rw [log]
  exact path

end Quic.FrameClose.ARM64
