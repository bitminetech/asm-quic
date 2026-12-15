import Expected.QuicStreamAckedARM64Image
import Proofs.QuicHeapFreeARM64Fetch

namespace Quic.StreamAcked.ARM64

open Arm64

def x (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
def offset (base : Reg) (amount : BitVec 64) : AddrMode := .Offset base amount

def instructions : List Instr :=
  [.stp .W64 (x 29) (x 30) (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (x 29) .sp 0 false,
   .stp .W64 (x 19) (x 20) (offset .sp 16),
   .stp .W64 (x 21) (x 22) (offset .sp 32),
   .stp .W64 (x 23) (x 24) (offset .sp 48),
   .logicalShift .W64 .ORR (x 19) .xzr (x 0) .LSL 0,
   .ldp .W64 false (x 9) (x 21) (offset (x 1) 0),
   .ldp .W64 false (x 22) (x 3) (offset (x 1) 16),
   .addSubShift .W64 .ADD (x 20) (x 19) (x 9) .LSL 0,
   .addSubShift .W64 .ADD (x 22) (x 21) (x 22) .LSL 0,
   .str .X64 (x 9) (offset .sp 88),
   .ldr .W64 .X64 false (x 9) (offset (x 20) 48),
   .logicalImm .W64 .ANDS .xzr (x 9) 2048,
   .bCond .NE 176,
   .cbz .W64 false (x 3) 24,
   .logicalImm .W64 .ORR (x 9) (x 9) 32,
   .str .X64 (x 9) (offset (x 20) 48),
   .ldr .W64 .X64 false (x 10) (offset (x 20) 200),
   .logicalImm .W64 .ORR (x 10) (x 10) 0x8000000000000000,
   .str .X64 (x 10) (offset (x 20) 200),
   .addSubImm .W64 .ADD (x 0) (x 20) 200 false,
   .stp .W64 (x 21) (x 22) (offset .sp 64),
   .moveWide .W64 .MOVZ (x 9) 6 0,
   .str .X64 (x 9) (offset .sp 80),
   .addSubImm .W64 .ADD (x 1) .sp 64 false,
   .bl 572,
   .addSubImm .W64 .SUBS .xzr (x 0) 1 false,
   .bCond .NE 108,
   .ldr .W64 .X64 false (x 9) (offset (x 20) 112),
   .addSubShift .W64 .SUBS .xzr (x 21) (x 9) .LSL 0,
   .bCond .HI 20,
   .addSubShift .W64 .SUBS .xzr (x 22) (x 9) .LSL 0,
   .condSelect .W64 .CSEL (x 9) (x 22) (x 9) .HI,
   .str .X64 (x 9) (offset (x 20) 112),
   .b 80,
   .ldp .W64 false (x 9) (x 10) (offset (x 20) 288),
   .addSubShift .W64 .SUBS .xzr (x 21) (x 9) .LSL 0,
   .bCond .CS 32,
   .logicalShift .W64 .ORR (x 21) .xzr (x 9) .LSL 0,
   .logicalShift .W64 .ORR (x 22) .xzr (x 10) .LSL 0,
   .moveWide .W32 .MOVZ (x 9) 5 0,
   .str .B8 (x 9) (offset (x 20) 200),
   .addSubImm .W64 .ADD (x 0) (x 20) 200 false,
   .addSubImm .W64 .ADD (x 1) .sp 64 false,
   .bl 496,
   .logicalShift .W64 .ORR (x 0) .xzr (x 19) .LSL 0,
   .addSubImm .W64 .ADD (x 1) .sp 88 false,
   .bl 68,
   .logicalShift .W64 .ORR (x 0) .xzr (x 20) .LSL 0,
   .addSubImm .W64 .ADD (x 1) .sp 64 false,
   .stp .W64 (x 21) (x 22) (offset (x 1) 0),
   .str .X64 .xzr (offset (x 1) 16),
   .bl 288,
   .b 16,
   .logicalShift .W64 .ORR (x 0) .xzr (x 19) .LSL 0,
   .addSubImm .W64 .ADD (x 1) .sp 88 false,
   .bl 32,
   .moveWide .W64 .MOVZ (x 0) 0 0,
   .ldp .W64 false (x 23) (x 24) (offset .sp 48),
   .ldp .W64 false (x 21) (x 22) (offset .sp 32),
   .ldp .W64 false (x 19) (x 20) (offset .sp 16),
   .ldp .W64 false (x 29) (x 30) (.PostIndex .sp 96),
   .ret (x 30)]

set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

def instruction (i : Fin words.length) : Instr := instructions[i.val]'(by exact i.isLt)

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instruction i) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instruction i) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

end Quic.StreamAcked.ARM64
