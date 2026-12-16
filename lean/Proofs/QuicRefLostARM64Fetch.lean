import Expected.QuicRefLostARM64Image
import Proofs.QuicHeapFreeARM64Fetch

namespace Quic.RefLost.ARM64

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
   .ldp .W64 false (x 20) (x 21) (offset (x 1) 0),
   .addSubShift .W64 .ADD (x 20) (x 19) (x 20) .LSL 0,
   .addSubShift .W64 .ADD (x 21) (x 19) (x 21) .LSL 0,
   .ldr .W32 .B8 false (x 9) (offset (x 20) 0),
   .moveWide .W64 .MOVZ (x 22) 0 0,
   .addSubImm .W32 .SUBS .xzr (x 9) 2 false,
   .bCond .EQ 164,
   .addSubImm .W32 .SUBS .xzr (x 9) 1 false,
   .bCond .NE 64,
   .addSubImm .W64 .ADD (x 0) (x 1) 16 false,
   .addSubImm .W64 .ADD (x 1) .sp 64 false,
   .bl (-3332#64),
   .ldr .W64 .X64 false (x 0) (offset .sp 64),
   .addSubShift .W64 .ADD (x 0) (x 21) (x 0) .LSL 0,
   .ldr .W64 .X64 false (x 9) (offset (x 0) 0),
   .logicalImm .W64 .ANDS .xzr (x 9) 4,
   .bCond .NE 220,
   .ldr .W64 .X64 false (x 9) (offset (x 20) 8),
   .logicalImm .W64 .AND (x 9) (x 9) 0xffffffffffff,
   .ldr .W64 .X64 false (x 10) (offset (x 0) 384),
   .addSubShift .W64 .SUBS .xzr (x 9) (x 10) .LSL 0,
   .condSelect .W64 .CSEL (x 10) (x 9) (x 10) .CC,
   .str .X64 (x 10) (offset (x 0) 384),
   .b 192,
   .moveWide .W64 .MOVZ (x 10) 128 0,
   .addSubImm .W32 .SUBS .xzr (x 9) 3 false,
   .bCond .EQ 168,
   .moveWide .W64 .MOVZ (x 10) 256 0,
   .addSubImm .W32 .SUBS .xzr (x 9) 5 false,
   .bCond .EQ 156,
   .moveWide .W64 .MOVZ (x 10) 64 0,
   .addSubImm .W32 .SUBS .xzr (x 9) 6 false,
   .bCond .EQ 144,
   .addSubImm .W32 .SUBS .xzr (x 9) 9 false,
   .bCond .NE 16,
   .ldr .W32 .W32 false (x 10) (offset (x 20) 4),
   .str .X64 (x 10) (offset (x 21) 224),
   .b 136,
   .moveWide .W64 .MOVZ (x 22) 4096 0,
   .addSubImm .W32 .SUBS .xzr (x 9) 4 false,
   .bCond .EQ 28,
   .moveWide .W64 .MOVZ (x 22) 512 0,
   .addSubImm .W32 .SUBS .xzr (x 9) 7 false,
   .bCond .EQ 16,
   .moveWide .W64 .MOVZ (x 22) 1024 0,
   .addSubImm .W32 .SUBS .xzr (x 9) 8 false,
   .bCond .NE 100,
   .addSubImm .W64 .ADD (x 2) .sp 64 false,
   .bl 168,
   .ldr .W64 .X64 false (x 0) (offset .sp 64),
   .cbz .W64 false (x 0) 84,
   .addSubShift .W64 .ADD (x 0) (x 19) (x 0) .LSL 0,
   .cbz .W64 true (x 22) 48,
   .ldr .W64 .X64 false (x 9) (offset (x 20) 8),
   .logicalImm .W64 .AND (x 9) (x 9) 0xffffffffffff,
   .ldr .W32 .H16 false (x 10) (offset (x 20) 14),
   .addSubShift .W64 .ADD (x 10) (x 9) (x 10) .LSL 0,
   .ldr .W32 .B8 false (x 11) (offset (x 20) 1),
   .logicalImm .W32 .AND (x 11) (x 11) 0x100000001,
   .addSubImm .W64 .ADD (x 1) .sp 64 false,
   .stp .W64 (x 9) (x 10) (offset (x 1) 0),
   .str .X64 (x 11) (offset (x 1) 16),
   .bl 5712,
   .b 32,
   .ldr .W64 .X64 false (x 9) (offset (x 0) 48),
   .logicalShift .W64 .ORR (x 9) (x 9) (x 22) .LSL 0,
   .str .X64 (x 9) (offset (x 0) 48),
   .b 16,
   .ldr .W64 .X64 false (x 9) (offset (x 21) 72),
   .logicalShift .W64 .ORR (x 9) (x 9) (x 10) .LSL 0,
   .str .X64 (x 9) (offset (x 21) 72),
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

end Quic.RefLost.ARM64
