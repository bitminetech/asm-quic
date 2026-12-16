import Proofs.QuicDetectLossARM64Memory

set_option maxHeartbeats 66000000
set_option maxRecDepth 60000
set_option linter.unusedSimpArgs false

namespace Quic.DetectLoss.Machine.ARM64

open Arm64

private def g (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
private abbrev r := State.readReg64

def Grant (s : State) : Nat → Prop
  | 0 => s.spAligned = true ∧ s.mem.canWrite (s.sp - 176) 8 = true ∧ s.mem.canWrite ((s.sp - 176) + 8) 8 = true
  | 2 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 16) 8 = true ∧ s.mem.canWrite ((s.sp + 16) + 8) 8 = true
  | 3 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 32) 8 = true ∧ s.mem.canWrite ((s.sp + 32) + 8) 8 = true
  | 4 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 48) 8 = true ∧ s.mem.canWrite ((s.sp + 48) + 8) 8 = true
  | 5 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 64) 8 = true ∧ s.mem.canWrite ((s.sp + 64) + 8) 8 = true
  | 6 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 80) 8 = true ∧ s.mem.canWrite ((s.sp + 80) + 8) 8 = true
  | 8 => s.mem.canRead (r s (g 1)) 8 = true
  | 10 => s.mem.canRead ((r s (g 1)) + 8) 8 = true
  | 14 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 112) 8 = true
  | 18 => s.spAligned = true ∧ s.mem.canRead (s.sp + 120) 8 = true
  | 22 => s.mem.canWrite ((r s (g 21)) + 56) 8 = true
  | 23 => s.mem.canRead ((r s (g 21)) + 16) 8 = true
  | 26 => s.mem.canRead ((r s (g 19)) + 2256) 8 = true
  | 27 => s.mem.canRead ((r s (g 19)) + 2272) 8 = true
  | 37 => s.mem.canRead ((r s (g 27)) + 208) 8 = true
  | 43 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 144) 8 = true ∧ s.mem.canWrite ((s.sp + 144) + 8) 8 = true
  | 44 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 160) 8 = true
  | 45 => s.mem.canRead ((r s (g 19)) + 2216) 8 = true
  | 47 => s.mem.canRead ((r s (g 19)) + 2200) 8 = true
  | 48 => s.mem.canRead ((r s (g 19)) + 2192) 8 = true
  | 51 => s.mem.canRead ((r s (g 9)) + 16) 8 = true
  | 52 => s.mem.canRead (r s (g 9)) 8 = true
  | 54 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 128) 8 = true ∧ s.mem.canWrite ((s.sp + 128) + 8) 8 = true
  | 55 => s.mem.canRead ((r s (g 19)) + 2216) 8 = true
  | 59 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
  | 64 => s.spAligned = true ∧ s.mem.canRead (s.sp + 104) 8 = true
  | 67 => s.mem.canRead ((r s (g 0)) + 16) 8 = true
  | 73 => s.mem.canRead (r s (g 0)) 8 = true
  | 76 => s.mem.canRead ((r s (g 0)) + 8) 8 = true
  | 86 => s.mem.canRead ((r s (g 21)) + 56) 8 = true
  | 89 => s.mem.canWrite ((r s (g 21)) + 56) 8 = true
  | 98 => s.mem.canRead ((r s (g 19)) + 2288) 8 = true
  | 101 => s.spAligned = true ∧ s.mem.canRead (s.sp + 128) 8 = true ∧ s.mem.canRead ((s.sp + 128) + 8) 8 = true
  | 104 => s.mem.canRead ((r s (g 9)) + 8) 8 = true
  | 107 => s.mem.canRead ((r s (g 9)) + 16) 8 = true
  | 113 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 128) 8 = true ∧ s.mem.canWrite ((s.sp + 128) + 8) 8 = true
  | 114 => s.spAligned = true ∧ s.mem.canRead (s.sp + 144) 8 = true
  | 117 => s.spAligned = true ∧ s.mem.canRead (s.sp + 152) 8 = true
  | 121 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 144) 8 = true ∧ s.mem.canWrite ((s.sp + 144) + 8) 8 = true
  | 123 => s.spAligned = true ∧ s.mem.canRead (s.sp + 160) 8 = true
  | 126 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 160) 8 = true
  | 129 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true ∧ s.mem.canWrite ((s.sp + 96) + 8) 8 = true
  | 130 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 112) 8 = true
  | 136 => s.spAligned = true ∧ s.mem.canWrite (s.sp + 96) 8 = true
  | 141 => s.spAligned = true ∧ s.mem.canRead (s.sp + 160) 8 = true
  | 149 => s.spAligned = true ∧ s.mem.canRead (s.sp + 80) 8 = true ∧ s.mem.canRead ((s.sp + 80) + 8) 8 = true
  | 150 => s.spAligned = true ∧ s.mem.canRead (s.sp + 64) 8 = true ∧ s.mem.canRead ((s.sp + 64) + 8) 8 = true
  | 151 => s.spAligned = true ∧ s.mem.canRead (s.sp + 48) 8 = true ∧ s.mem.canRead ((s.sp + 48) + 8) 8 = true
  | 152 => s.spAligned = true ∧ s.mem.canRead (s.sp + 32) 8 = true ∧ s.mem.canRead ((s.sp + 32) + 8) 8 = true
  | 153 => s.spAligned = true ∧ s.mem.canRead (s.sp + 16) 8 = true ∧ s.mem.canRead ((s.sp + 16) + 8) 8 = true
  | 154 => s.spAligned = true ∧ s.mem.canRead s.sp 8 = true ∧ s.mem.canRead (s.sp + 8) 8 = true
  | _ => True

def scalar (s : State) (i : Nat) : State :=
  let write := fun (reg : Reg) v => (s.writeReg64 reg v).advancePC
  let load := fun (reg : Reg) addr => write reg (s.mem.read64 addr)
  let save := fun a lo hi => (s.mem.write64 a lo).write64 (a + 8) hi
  match i with
  | 0 => ((s.writeReg64 .sp (s.sp - 176)).setMem (save (s.sp - 176) (r s (g 29)) (r s (g 30)))).advancePC
  | 1 => write (g 29) s.sp
  | 2 => (s.setMem (save (s.sp + 16) (r s (g 19)) (r s (g 20)))).advancePC
  | 3 => (s.setMem (save (s.sp + 32) (r s (g 21)) (r s (g 22)))).advancePC
  | 4 => (s.setMem (save (s.sp + 48) (r s (g 23)) (r s (g 24)))).advancePC
  | 5 => (s.setMem (save (s.sp + 64) (r s (g 25)) (r s (g 26)))).advancePC
  | 6 => (s.setMem (save (s.sp + 80) (r s (g 27)) (r s (g 28)))).advancePC
  | 7 => write (g 27) (r s (g 0))
  | 8 => load (g 19) (r s (g 1))
  | 9 => write (g 19) ((r s (g 27)) + (r s (g 19)))
  | 10 => load (g 20) ((r s (g 1)) + 8)
  | 11 => (program 0).evalInst (.addSubImm .W64 .SUBS .xzr (g 20) 2 false) s
  | 12 => (program 0).evalInst (.bCond .HI 544) s
  | 13 => write (g 1) (r s (g 20))
  | 14 => (s.setMem (s.mem.write64 (s.sp + 112) (r s (g 1)))).advancePC
  | 15 => write (g 0) (s.sp + 0x70)
  | 16 => write (g 1) (s.sp + 0x78)
  | 17 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-4884#64))
  | 18 => load (g 0) (s.sp + 120)
  | 19 => write (g 0) ((r s (g 19)) + (r s (g 0)))
  | 20 => write (g 21) (r s (g 0))
  | 21 => write (g 9) (-1)
  | 22 => (s.setMem (s.mem.write64 ((r s (g 21)) + 56) (r s (g 9)))).advancePC
  | 23 => load (g 25) ((r s (g 21)) + 16)
  | 24 => (program 0).evalInst (.addSubImm .W64 .ADDS .xzr (g 25) 1 false) s
  | 25 => (program 0).evalInst (.bCond .EQ 484) s
  | 26 => load (g 9) ((r s (g 19)) + 2256)
  | 27 => load (g 10) ((r s (g 19)) + 2272)
  | 28 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 9) (g 10) .LSL 0) s
  | 29 => (program 0).evalInst (.condSelect .W64 .CSEL (g 9) (g 9) (g 10) .HI) s
  | 30 => (program 0).evalInst (.addSubShift .W64 .ADDS (g 22) (g 9) (g 9) .LSR 3) s
  | 31 => (program 0).evalInst (.bCond .CC 12) s
  | 32 => write (g 22) (-1)
  | 33 => s.setPC (s.pc + 28)
  | 34 => write (g 9) 0x3e8
  | 35 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 22) (g 9) .LSL 0) s
  | 36 => (program 0).evalInst (.condSelect .W64 .CSEL (g 22) (g 22) (g 9) .HI) s
  | 37 => load (g 9) ((r s (g 27)) + 208)
  | 38 => (program 0).evalInst (.addSubShift .W64 .SUBS (g 23) (g 9) (g 22) .LSL 0) s
  | 39 => (program 0).evalInst (.bCond .CS 8) s
  | 40 => write (g 23) (-1)
  | 41 => write (g 26) 0x0
  | 42 => write (g 24) 0x0
  | 43 => (s.setMem (save (s.sp + 144) 0 0)).advancePC
  | 44 => (s.setMem (s.mem.write64 (s.sp + 160) 0)).advancePC
  | 45 => load (g 9) ((r s (g 19)) + 2216)
  | 46 => (program 0).evalInst (.cbz .W64 false (g 9) 356) s
  | 47 => load (g 9) ((r s (g 19)) + 2200)
  | 48 => load (g 10) ((r s (g 19)) + 2192)
  | 49 => (program 0).evalInst (.addSubShift .W64 .ADD (g 9) (g 10) (g 9) .LSL 7) s
  | 50 => write (g 9) ((r s (g 27)) + (r s (g 9)))
  | 51 => load (g 10) ((r s (g 9)) + 16)
  | 52 => load (g 9) (r s (g 9))
  | 53 => write (g 9) ((r s (g 27)) + (r s (g 9)))
  | 54 => (s.setMem (save (s.sp + 128) (r s (g 9)) (r s (g 10)))).advancePC
  | 55 => load (g 9) ((r s (g 19)) + 2216)
  | 56 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 24) (g 9) .LSL 0) s
  | 57 => (program 0).evalInst (.bCond .CS 312) s
  | 58 => write (g 0) (r s (g 24))
  | 59 => (s.setMem (s.mem.write64 (s.sp + 96) (r s (g 0)))).advancePC
  | 60 => write (g 0) (r s (g 19))
  | 61 => write (g 1) (s.sp + 0x60)
  | 62 => write (g 2) (s.sp + 0x68)
  | 63 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-2972#64))
  | 64 => load (g 0) (s.sp + 104)
  | 65 => write (g 0) ((r s (g 27)) + (r s (g 0)))
  | 66 => write (g 24) ((r s (g 24)) + 0x1)
  | 67 => load (g 9) ((r s (g 0)) + 16)
  | 68 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 9) 0x1000000) s
  | 69 => (program 0).evalInst (.bCond .EQ (-56#64)) s
  | 70 => (program 0).evalInst (.bitfield .W64 .UBFM (g 10) (g 9) 16 23) s
  | 71 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 10) (g 20) .LSL 0) s
  | 72 => (program 0).evalInst (.bCond .NE (-68#64)) s
  | 73 => load (g 10) (r s (g 0))
  | 74 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 10) (g 25) .LSL 0) s
  | 75 => (program 0).evalInst (.bCond .HI (-80#64)) s
  | 76 => load (g 11) ((r s (g 0)) + 8)
  | 77 => write (g 12) ((r s (g 25)) - (r s (g 10)))
  | 78 => (program 0).evalInst (.addSubImm .W64 .SUBS .xzr (g 12) 3 false) s
  | 79 => (program 0).evalInst (.bCond .CS 48) s
  | 80 => (program 0).evalInst (.addSubImm .W64 .ADDS .xzr (g 23) 1 false) s
  | 81 => (program 0).evalInst (.bCond .EQ 12) s
  | 82 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 11) (g 23) .LSL 0) s
  | 83 => (program 0).evalInst (.bCond .LS 32) s
  | 84 => (program 0).evalInst (.addSubShift .W64 .ADDS (g 11) (g 11) (g 22) .LSL 0) s
  | 85 => (program 0).evalInst (.bCond .CS (-120#64)) s
  | 86 => load (g 12) ((r s (g 21)) + 56)
  | 87 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 11) (g 12) .LSL 0) s
  | 88 => (program 0).evalInst (.condSelect .W64 .CSEL (g 12) (g 11) (g 12) .CC) s
  | 89 => (s.setMem (s.mem.write64 ((r s (g 21)) + 56) (r s (g 12)))).advancePC
  | 90 => s.setPC (s.pc + (-140#64))
  | 91 => (program 0).evalInst (.bitfield .W64 .UBFM (g 12) (g 9) 24 63) s
  | 92 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 12) 0x4) s
  | 93 => (program 0).evalInst (.bCond .EQ 12) s
  | 94 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 11) (g 26) .LSL 0) s
  | 95 => (program 0).evalInst (.condSelect .W64 .CSEL (g 26) (g 11) (g 26) .HI) s
  | 96 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 12) 0x2) s
  | 97 => (program 0).evalInst (.bCond .EQ 120) s
  | 98 => load (g 9) ((r s (g 19)) + 2288)
  | 99 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 11) (g 9) .LSL 0) s
  | 100 => (program 0).evalInst (.bCond .LS 108) s
  | 101 => ((s.writeReg64 (g 9) (s.mem.read64 (s.sp + 128))).writeReg64 (g 10) (s.mem.read64 ((s.sp + 128) + 8))).advancePC
  | 102 => write (g 12) 0x0
  | 103 => (program 0).evalInst (.cbz .W64 false (g 10) 40) s
  | 104 => load (g 13) ((r s (g 9)) + 8)
  | 105 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 13) (g 11) .LSL 0) s
  | 106 => (program 0).evalInst (.bCond .CS 28) s
  | 107 => load (g 14) ((r s (g 9)) + 16)
  | 108 => (program 0).evalInst (.logicalImm .W64 .ANDS .xzr (g 14) 0x4) s
  | 109 => (program 0).evalInst (.condSelect .W64 .CSEL (g 12) (g 12) (g 13) .EQ) s
  | 110 => write (g 9) ((r s (g 9)) + 0x18)
  | 111 => write (g 10) ((r s (g 10)) - 0x1)
  | 112 => s.setPC (s.pc + (-36#64))
  | 113 => (s.setMem (save (s.sp + 128) (r s (g 9)) (r s (g 10)))).advancePC
  | 114 => load (g 9) (s.sp + 144)
  | 115 => (program 0).evalInst (.cbz .W64 false (g 9) 20) s
  | 116 => (program 0).evalInst (.cbz .W64 false (g 12) 20) s
  | 117 => load (g 9) (s.sp + 152)
  | 118 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 12) (g 9) .LSL 0) s
  | 119 => (program 0).evalInst (.bCond .EQ 8) s
  | 120 => write (g 9) (r s (g 11))
  | 121 => (s.setMem (save (s.sp + 144) (r s (g 9)) (r s (g 11)))).advancePC
  | 122 => write (g 11) ((r s (g 11)) - (r s (g 9)))
  | 123 => load (g 10) (s.sp + 160)
  | 124 => (program 0).evalInst (.addSubShift .W64 .SUBS .xzr (g 11) (g 10) .LSL 0) s
  | 125 => (program 0).evalInst (.condSelect .W64 .CSEL (g 10) (g 11) (g 10) .HI) s
  | 126 => (s.setMem (s.mem.write64 (s.sp + 160) (r s (g 10)))).advancePC
  | 127 => write (g 9) ((r s (g 19)) - (r s (g 27)))
  | 128 => write (g 0) ((r s (g 0)) - (r s (g 27)))
  | 129 => (s.setMem (save (s.sp + 96) (r s (g 9)) (r s (g 0)))).advancePC
  | 130 => (s.setMem (s.mem.write64 (s.sp + 112) 0)).advancePC
  | 131 => write (g 0) (r s (g 27))
  | 132 => write (g 1) (s.sp + 0x60)
  | 133 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + (-2852#64))
  | 134 => s.setPC (s.pc + (-316#64))
  | 135 => (program 0).evalInst (.cbz .W64 false (g 26) 24) s
  | 136 => (s.setMem (s.mem.write64 (s.sp + 96) (r s (g 26)))).advancePC
  | 137 => write (g 0) (r s (g 19))
  | 138 => write (g 1) (s.sp + 0x60)
  | 139 => write (g 2) ((r s (g 27)) + 0xd0)
  | 140 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 224)
  | 141 => load (g 9) (s.sp + 160)
  | 142 => (program 0).evalInst (.cbz .W64 false (g 9) 16) s
  | 143 => write (g 0) (r s (g 19))
  | 144 => write (g 1) (s.sp + 0xa0)
  | 145 => (s.writeReg64 (g 30) (s.pc + 4)).setPC (s.pc + 1420)
  | 146 => write (g 0) 0x0
  | 147 => s.setPC (s.pc + 8)
  | 148 => write (g 0) 0x2
  | 149 => ((s.writeReg64 (g 27) (s.mem.read64 (s.sp + 80))).writeReg64 (g 28) (s.mem.read64 ((s.sp + 80) + 8))).advancePC
  | 150 => ((s.writeReg64 (g 25) (s.mem.read64 (s.sp + 64))).writeReg64 (g 26) (s.mem.read64 ((s.sp + 64) + 8))).advancePC
  | 151 => ((s.writeReg64 (g 23) (s.mem.read64 (s.sp + 48))).writeReg64 (g 24) (s.mem.read64 ((s.sp + 48) + 8))).advancePC
  | 152 => ((s.writeReg64 (g 21) (s.mem.read64 (s.sp + 32))).writeReg64 (g 22) (s.mem.read64 ((s.sp + 32) + 8))).advancePC
  | 153 => ((s.writeReg64 (g 19) (s.mem.read64 (s.sp + 16))).writeReg64 (g 20) (s.mem.read64 ((s.sp + 16) + 8))).advancePC
  | 154 => (((s.writeReg64 .sp (s.sp + 176)).writeReg64 (g 29) (s.mem.read64 s.sp)).writeReg64 (g 30) (s.mem.read64 (s.sp + 8))).advancePC
  | 155 => s.setPC (r s (g 30))
  | _ => s

private theorem evalGroup0 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup1 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup2 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup3 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup4 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup5 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup6 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

private theorem evalGroup7 (base : BitVec 64) (s : State) (i : Fin words.length)
    (group : i.val ∈ [140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155])
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  obtain ⟨i, valid⟩ := i
  simp only [Fin.val_mk,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [instruction, instructions, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.val_mk] at *
  all_goals simp [Grant, r, g, State.readReg64, State.readReg, BitVec.sub_eq_add_neg,
    BitVec.add_comm, BitVec.add_assoc] at granted
  all_goals simp [program, Program.evalInst, execInstWithSvc, evalLogical, execLdr, execMoveWide,
    execAddSubImm, execAddSubShift, evalAddSub, shiftVal, shift64, shift32, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized,
    State.advancePC, State.writeReg, State.writeReg64, State.setMem, State.setPC, State.readReg,
    State.readReg64, AddWithCarry64, r, g, scalar, BitVec.sub_eq_add_neg, BitVec.add_comm,
    BitVec.add_assoc, DetectLoss.Machine.ARM64.offset, DetectLoss.Machine.ARM64.x]
  all_goals try simp_all [BitVec.setWidth_add, BitVec.setWidth_setWidth_of_le]
  all_goals try rfl
  all_goals try rw [BitVec.add_comm]
  all_goals try (congr 1 <;> bv_omega)

theorem evalScalar (base : BitVec 64) (s : State) (i : Fin words.length)
    (granted : Grant s i.val) : (program base).evalInst (instruction i) s = scalar s i.val := by
  have cover : ∀ j : Fin words.length,
      j.val ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] ∨
      j.val ∈ [20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39] ∨
      j.val ∈ [40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59] ∨
      j.val ∈ [60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79] ∨
      j.val ∈ [80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99] ∨
      j.val ∈ [100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119] ∨
      j.val ∈ [120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139] ∨
      j.val ∈ [140,141,142,143,144,145,146,147,148,149,150,151,152,153,154,155] := by decide +kernel
  rcases cover i with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact evalGroup0 base s i h0 granted
  · exact evalGroup1 base s i h1 granted
  · exact evalGroup2 base s i h2 granted
  · exact evalGroup3 base s i h3 granted
  · exact evalGroup4 base s i h4 granted
  · exact evalGroup5 base s i h5 granted
  · exact evalGroup6 base s i h6 granted
  · exact evalGroup7 base s i h7 granted

theorem scalarStep {base : BitVec 64} {s t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) (granted : Grant s i.val)
    (tail : Steps base events (scalar s i.val) t) :
    Steps base (observe base i.val s :: events) s t :=
  wrapperAt i loaded running pc (evalScalar base s i granted) tail

end Quic.DetectLoss.Machine.ARM64
