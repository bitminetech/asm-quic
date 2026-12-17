import Proofs.QuicOnOpenStreamARM64Restore

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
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
  [⟨p.entry + 176, 4, [(.read, frameBase p + 48, 16)]⟩,
   ⟨p.entry + 180, 4, [(.read, frameBase p + 32, 16)]⟩,
   ⟨p.entry + 184, 4, [(.read, frameBase p + 16, 16)]⟩,
   ⟨p.entry + 188, 4, [(.read, frameBase p + 0, 16)]⟩,
   ⟨p.entry + 192, 4, []⟩]

theorem restore_exit (e : Loaded load a) (c : Control a m s) (pc : s.pc = (buffers a).entry + 176) (result : reg s 0 = a.x.status) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done a m t ∧ bytes t.mem = bytes s.mem := by
  have p44 : At a s 176 := c.atPC pc
  let u45 := opa94363f7 s
  have w6 := restore_word e c 6 (by simp [saved]) (s.sp+48) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w7 := restore_word e c 7 (by simp [saved]) (s.sp+48+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r44 := site44 e p44 (aligned_sp e c.sp) w6.1 w7.1
  let u46 := opa9425bf5 u45
  have p45 : At a u45 180 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have w4 := restore_word e c 4 (by simp [saved]) (s.sp+32) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w5 := restore_word e c 5 (by simp [saved]) (s.sp+32+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r45 := site45 e p45 (aligned_sp e c.sp) w4.1 w5.1
  let u47 := opa94153f3 u46
  have p46 : At a u46 184 := by
    refine ⟨?_,c.live,c.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  have w2 := restore_word e c 2 (by simp [saved]) (s.sp+16) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w3 := restore_word e c 3 (by simp [saved]) (s.sp+16+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r46 := site46 e p46 (aligned_sp e c.sp) w2.1 w3.1
  let u48 := opa8c97bfd u47
  have p47 : At a u47 188 := by
    refine ⟨?_,c.live,c.frame⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  have w0 := restore_word e c 0 (by simp [saved]) (s.sp) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have w1 := restore_word e c 1 (by simp [saved]) (s.sp+8) (by
    rw [c.sp]
    unfold saveBase
    bv_omega)
  have r47 := site47 e p47 (aligned_sp e c.sp) w0.1 w1.1
  let u49 := opd65f03c0 u48
  have p48 : At a u48 192 := by
    refine ⟨?_,c.live,c.frame⟩
    change u47.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have r48 := site48 e p48
  have path := ((((r44.append r45).append r46).append r47).append r48)
  have restoredPC : u49.pc = (buffers a).ret := w1.2.trans e.returning
  have stack : u49.sp = (buffers a).sp := by
    change s.sp + 144 = _
    rw [c.sp]
    unfold frameBase
    bv_omega
  have registers : ∀ j : BitVec 5, 18 ≤ j.toNat → u49.regs.read j = a.initial.regs.read j := by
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
  refine ⟨u49,?_,restored e c rfl rfl restoredPC result stack rfl rfl rfl registers,rfl⟩
  simp only [observe,List.cons_append,List.nil_append] at path
  have norm : frameBase (buffers a) + 0 = frameBase (buffers a) := by simp
  have log : exitLog (buffers a) =
      [observe (buffers a).entry 44 s,
       observe (buffers a).entry 45 u45,
       observe (buffers a).entry 46 u46,
       observe (buffers a).entry 47 u47,
       observe (buffers a).entry 48 u48] := by
    simp only [exitLog,List.drop_succ_cons,List.drop_zero,observe, norm]
    rw [show s.sp = frameBase (buffers a) from c.sp,
      show u45.sp = frameBase (buffers a) from c.sp,
      show u46.sp = frameBase (buffers a) from c.sp,
      show u47.sp = frameBase (buffers a) from c.sp]
    rfl
  rw [log]
  exact path

end Quic.OnOpenStream.ARM64
