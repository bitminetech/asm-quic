import Expected.QuicConfirmARM64Local
import Proofs.QuicHeapFreeARM64Fetch

namespace Quic.Confirm.Machine.ARM64

open Arm64

def x (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
def offset (base : Reg) (amount : BitVec 64) : AddrMode := .Offset base amount

def instructions : List Instr :=
  [.stp .W64 (x 29) (x 30) (.PreIndex .sp (-112)),
   .addSubImm .W64 .ADD (x 29) .sp 0 false,
   .stp .W64 (x 19) (x 20) (offset .sp 16),
   .stp .W64 (x 21) (x 22) (offset .sp 32),
   .stp .W64 (x 23) (x 24) (offset .sp 48),
   .stp .W64 (x 25) (x 26) (offset .sp 64),
   .stp .W64 (x 27) (x 28) (offset .sp 80),
   .logicalShift .W64 .ORR (x 27) .xzr (x 0) .LSL 0,
   .ldr .W64 .X64 false (x 19) (offset (x 1) 0),
   .addSubShift .W64 .ADD (x 19) (x 27) (x 19) .LSL 0,
   .ldr .W64 .X64 false (x 9) (offset (x 19) 72),
   .logicalImm .W64 .ORR (x 9) (x 9) 8,
   .str .X64 (x 9) (offset (x 19) 72),
   .addSubShift .W64 .SUB (x 9) (x 19) (x 0) .LSL 0,
   .moveWide .W64 .MOVZ (x 10) 1 0,
   .stp .W64 (x 9) (x 10) (offset .sp 96),
   .addSubImm .W64 .ADD (x 1) .sp 96 false,
   .bl (-292#64),
   .ldr .W64 .X64 false (x 0) (offset (x 19) 2032),
   .str .X64 (x 0) (offset .sp 96),
   .addSubImm .W64 .ADD (x 1) .sp 96 false,
   .logicalShift .W64 .ORR (x 0) .xzr (x 27) .LSL 0,
   .bl (-40216#64),
   .str .X64 .xzr (offset (x 19) 2032),
   .moveWide .W64 .MOVZ (x 0) 0 0,
   .ldp .W64 false (x 27) (x 28) (offset .sp 80),
   .ldp .W64 false (x 25) (x 26) (offset .sp 64),
   .ldp .W64 false (x 23) (x 24) (offset .sp 48),
   .ldp .W64 false (x 21) (x 22) (offset .sp 32),
   .ldp .W64 false (x 19) (x 20) (offset .sp 16),
   .ldp .W64 false (x 29) (x 30) (.PostIndex .sp 112),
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

end Quic.Confirm.Machine.ARM64
