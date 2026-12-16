import Expected.QuicRecordGoneARM64Image
import Proofs.QuicHeapFreeARM64Fetch

namespace Quic.RecordGone.ARM64

open Arm64

def x (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
def offset (base : Reg) (amount : BitVec 64) : AddrMode := .Offset base amount

def instructions : List Instr :=
  [.stp .W64 (x 29) (x 30) (.PreIndex .sp (-128)),
   .addSubImm .W64 .ADD (x 29) .sp 0 false,
   .stp .W64 (x 19) (x 20) (offset .sp 16),
   .stp .W64 (x 21) (x 22) (offset .sp 32),
   .stp .W64 (x 23) (x 24) (offset .sp 48),
   .stp .W64 (x 25) (x 26) (offset .sp 64),
   .stp .W64 (x 27) (x 28) (offset .sp 80),
   .logicalShift .W64 .ORR (x 27) .xzr (x 0) .LSL 0,
   .ldp .W64 false (x 19) (x 20) (offset (x 1) 0),
   .ldr .W64 .X64 false (x 21) (offset (x 1) 16),
   .addSubShift .W64 .ADD (x 19) (x 27) (x 19) .LSL 0,
   .addSubShift .W64 .ADD (x 20) (x 27) (x 20) .LSL 0,
   .ldr .W64 .X64 false (x 22) (offset (x 20) 16),
   .logicalImm .W64 .AND (x 9) (x 22) 0xfffffffffeffffff,
   .str .X64 (x 9) (offset (x 20) 16),
   .logicalImm .W64 .ANDS .xzr (x 22) 0x4000000,
   .bCond .EQ 24,
   .logicalImm .W64 .AND (x 9) (x 22) 0xffff,
   .ldr .W64 .X64 false (x 10) (offset (x 19) 2224),
   .addSubShift .W64 .SUBS (x 10) (x 10) (x 9) .LSL 0,
   .condSelect .W64 .CSEL (x 10) .xzr (x 10) .CC,
   .str .X64 (x 10) (offset (x 19) 2224),
   .logicalImm .W64 .ANDS .xzr (x 22) 0x2000000,
   .bCond .EQ 48,
   .bitfield .W64 .UBFM (x 1) (x 22) 16 23,
   .str .X64 (x 1) (offset .sp 96),
   .addSubImm .W64 .ADD (x 0) .sp 96 false,
   .addSubImm .W64 .ADD (x 1) .sp 104 false,
   .bl (-2608#64),
   .ldr .W64 .X64 false (x 0) (offset .sp 104),
   .addSubShift .W64 .ADD (x 0) (x 19) (x 0) .LSL 0,
   .ldr .W64 .X64 false (x 9) (offset (x 0) 488),
   .addSubImm .W64 .SUBS (x 9) (x 9) 1 false,
   .condSelect .W64 .CSEL (x 9) .xzr (x 9) .CC,
   .str .X64 (x 9) (offset (x 0) 488),
   .bitfield .W64 .UBFM (x 24) (x 22) 32 39,
   .addSubImm .W64 .ADD (x 25) (x 20) 24 false,
   .cbz .W64 false (x 24) 60,
   .addSubShift .W64 .SUB (x 9) (x 25) (x 27) .LSL 0,
   .str .X64 (x 9) (offset .sp 96),
   .logicalShift .W64 .ORR (x 0) .xzr (x 27) .LSL 0,
   .addSubImm .W64 .ADD (x 1) .sp 96 false,
   .cbz .W64 false (x 21) 12,
   .bl 404,
   .b 20,
   .addSubShift .W64 .SUB (x 9) (x 19) (x 27) .LSL 0,
   .bitfield .W64 .UBFM (x 10) (x 22) 16 23,
   .stp .W64 (x 9) (x 10) (offset (x 1) 8),
   .bl 576,
   .addSubImm .W64 .ADD (x 25) (x 25) 16 false,
   .addSubImm .W64 .SUB (x 24) (x 24) 1 false,
   .b (-56#64),
   .moveWide .W64 .MOVZ (x 0) 0 0,
   .ldp .W64 false (x 27) (x 28) (offset .sp 80),
   .ldp .W64 false (x 25) (x 26) (offset .sp 64),
   .ldp .W64 false (x 23) (x 24) (offset .sp 48),
   .ldp .W64 false (x 21) (x 22) (offset .sp 32),
   .ldp .W64 false (x 19) (x 20) (offset .sp 16),
   .ldp .W64 false (x 29) (x 30) (.PostIndex .sp 128),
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

end Quic.RecordGone.ARM64
