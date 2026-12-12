import Proofs.QuicDerSigPutX86_64Integer

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntPut (Access address event readAt writeAt region)
open Quic.DerIntPut.X86_64 (ByteFrame)

def middleTrace (b frame : Address) : List Access :=
  [readAt b 32 (address frame 8) 8, event b 36, readAt b 40 (address frame 16) 8,
    readAt b 45 (address frame 32) 8, event b 50, event b 55, writeAt b 60 frame 8]

def middleState (b : Address) (s : Cpu) : Cpu :=
  scalar b (scalar b (scalar b (scalar b (scalar b (scalar b (scalar b s 7) 8) 9) 10) 11) 12) 13

structure Middle (b integer frame : Address) (s t : Cpu) : Prop where
  run : Executes b integer (middleTrace b frame) s t
  live : t.ms = none
  pc : t.rip = integer
  sp : t.regs.rsp = frame
  src : t.regs.rdi = s.mem.readSize .q (address frame 8) + 32
  dst : t.regs.rsi = s.mem.readSize .q (address frame 16) +
    s.mem.readSize .q (address frame 32) + 2
  written : t.regs.rdx = address frame 40
  mem : t.mem = s.mem.writeSize .q frame (address b 65)

theorem middleSegment {b integer frame : Address} {s : Cpu}
    (link : b - 96 = integer) (pc : s.rip = address b 32)
    (sp : s.regs.rsp = frame + 8) (live : s.ms = none)
    (image : HasImage b s.mem) (canon : canonical (b-96) = true) :
    Middle b integer frame s (middleState b s) := by
  let s6 := s
  let s7 := scalar b s6 7
  let s8 := scalar b s7 8
  let s9 := scalar b s8 9
  let s10 := scalar b s9 10
  let s11 := scalar b s10 11
  let s12 := scalar b s11 12
  let s13 := scalar b s12 13
  have p7 : s6.rip = address b (offset ⟨7, by decide⟩) := pc
  have e7 := executesStep b integer s6 ⟨7, by decide⟩ image live p7 canon (by intro h; contradiction)
  have o7 : observe (inst ⟨7, by decide⟩) s6 = readAt b 32 (address frame 8) 8 := by
    change observe ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s6 = _
    simp only [observe, Ea.addr, Ea.offset, Regs.get,
      Bool.false_eq_true, if_false,
      show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s6.rip (some (s.regs.rsp, 8)) none = _
    rw [sp]
    rw [pc]
    rfl
  rw [o7] at e7
  have p8 : s7.rip = address b (offset ⟨8, by decide⟩) := rfl
  have e8 := executesStep b integer s7 ⟨8, by decide⟩ image live p8 canon (by intro h; contradiction)
  have o8 : observe (inst ⟨8, by decide⟩) s7 = event b 36 := by
    rfl
  rw [o8] at e8
  have p9 : s8.rip = address b (offset ⟨9, by decide⟩) := rfl
  have e9 := executesStep b integer s8 ⟨9, by decide⟩ image live p9 canon (by intro h; contradiction)
  have o9 : observe (inst ⟨9, by decide⟩) s8 = readAt b 40 (address frame 16) 8 := by
    change observe ⟨.mov .q (.reg .rsi) (.mem {base := some .rsp, disp := 8}), 5⟩ s8 = _
    simp only [observe, Ea.addr, Ea.offset, Regs.get,
      Bool.false_eq_true, if_false,
      show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s8.rip (some (s.regs.rsp + 8, 8)) none = _
    rw [sp]
    rw [show frame + 8 + 8 = address frame 16 by unfold address; bv_omega]
    rfl
  rw [o9] at e9
  have p10 : s9.rip = address b (offset ⟨10, by decide⟩) := rfl
  have e10 := executesStep b integer s9 ⟨10, by decide⟩ image live p10 canon (by intro h; contradiction)
  have o10 : observe (inst ⟨10, by decide⟩) s9 = readAt b 45 (address frame 32) 8 := by
    change observe ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s9 = _
    simp only [observe, Ea.addr, Ea.offset, Regs.get,
      Bool.false_eq_true, if_false,
      show (0 : Address) = 0#64 from rfl, BitVec.add_zero]
    change Access.mk s9.rip (some (s.regs.rsp + 24, 8)) none = _
    rw [sp]
    rw [show frame + 8 + 24 = address frame 32 by unfold address; bv_omega]
    rfl
  rw [o10] at e10
  have p11 : s10.rip = address b (offset ⟨11, by decide⟩) := rfl
  have e11 := executesStep b integer s10 ⟨11, by decide⟩ image live p11 canon (by intro h; contradiction)
  have o11 : observe (inst ⟨11, by decide⟩) s10 = event b 50 := by
    rfl
  rw [o11] at e11
  have p12 : s11.rip = address b (offset ⟨12, by decide⟩) := rfl
  have e12 := executesStep b integer s11 ⟨12, by decide⟩ image live p12 canon (by intro h; contradiction)
  have o12 : observe (inst ⟨12, by decide⟩) s11 = event b 55 := by
    rfl
  rw [o12] at e12
  have p13 : s12.rip = address b (offset ⟨13, by decide⟩) := rfl
  have e13 := executesStep b integer s12 ⟨13, by decide⟩ image live p13 canon (by intro h; contradiction)
  have o13 : observe (inst ⟨13, by decide⟩) s12 = writeAt b 60 frame 8 := by
    change Access.mk s12.rip none (some (s.regs.rsp-8, 8)) = _
    rw [sp, show frame + 8 - 8 = frame by bv_omega]
    rfl
  rw [o13] at e13
  have slot0 : s.regs.rsp = address frame 8 := sp
  have slot1 : s.regs.rsp+8 = address frame 16 := by rw [sp]; unfold address; bv_omega
  have slot2 : s.regs.rsp+24 = address frame 32 := by rw [sp]; unfold address; bv_omega
  have newSlot : s.regs.rsp+32 = address frame 40 := by rw [sp]; unfold address; bv_omega
  have ret : s.regs.rsp-8 = frame := by rw [sp]; bv_omega
  refine ⟨append e7 (append e8 (append e9 (append e10 (append e11 (append e12 e13))))),
    live, link, ret, ?_, ?_, newSlot, ?_⟩
  · change s.mem.readSize .q s.regs.rsp + 32 = _
    rw [slot0]
  · change s.mem.readSize .q (s.regs.rsp + 8) + s.mem.readSize .q (s.regs.rsp + 24) + 2 = _
    rw [slot1, slot2]
  · change s.mem.writeSize .q (s.regs.rsp-8) (address b 65) = _
    rw [ret]

end Quic.DerSigPut.X86_64
