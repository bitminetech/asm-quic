import Expected.QuicStreamAdvanceARM64
import Proofs.QuicHeapFreeARM64Fetch

namespace Quic.StreamAdvance.ARM64

open Arm64

def x (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
def offset (base : Reg) (amount : BitVec 64) : AddrMode := .Offset base amount

def instructions : List Instr :=
  [.stp .W64 (x 29) (x 30) (.PreIndex .sp (-48)),
   .addSubImm .W64 .ADD (x 29) .sp 0 false,
   .ldr .W64 .X64 false (x 9) (offset (x 1) 0),
   .addSubShift .W64 .ADD (x 9) (x 0) (x 9) .LSL 0,
   .stp .W64 (x 0) (x 9) (offset .sp 16),
   .ldr .W64 .X64 false (x 9) (offset .sp 24),
   .ldr .W32 .B8 false (x 10) (offset (x 9) 200),
   .cbz .W32 false (x 10) 56,
   .ldp .W64 false (x 11) (x 12) (offset (x 9) 208),
   .ldr .W64 .X64 false (x 13) (offset (x 9) 112),
   .addSubShift .W64 .SUBS .xzr (x 11) (x 13) .LSL 0,
   .bCond .HI 40,
   .addSubShift .W64 .SUBS .xzr (x 12) (x 13) .LSL 0,
   .condSelect .W64 .CSEL (x 13) (x 12) (x 13) .HI,
   .str .X64 (x 13) (offset (x 9) 112),
   .addSubImm .W64 .ADD (x 0) (x 9) 200 false,
   .moveWide .W64 .MOVZ (x 1) 6 0,
   .stp .W64 .xzr (x 1) (offset .sp 32),
   .addSubImm .W64 .ADD (x 1) .sp 32 false,
   .bl 708,
   .b (-60),
   .ldr .W64 .X64 false (x 9) (offset .sp 24),
   .ldr .W64 .X64 false (x 10) (offset (x 9) 72),
   .cbz .W64 false (x 10) 72,
   .ldr .W64 .X64 false (x 0) (offset .sp 16),
   .addSubShift .W64 .ADD (x 11) (x 0) (x 10) .LSL 0,
   .ldr .W64 .X64 false (x 12) (offset (x 11) 8),
   .ldr .W64 .X64 false (x 13) (offset (x 9) 88),
   .addSubShift .W64 .ADD (x 12) (x 13) (x 12) .LSL 0,
   .ldr .W64 .X64 false (x 13) (offset (x 9) 112),
   .addSubShift .W64 .SUBS .xzr (x 12) (x 13) .LSL 0,
   .bCond .HI 40,
   .str .X64 (x 12) (offset (x 9) 88),
   .ldr .W64 .X64 false (x 11) (offset (x 11) 0),
   .str .X64 (x 11) (offset (x 9) 72),
   .cbz .W64 true (x 11) 8,
   .str .X64 .xzr (offset (x 9) 80),
   .str .X64 (x 10) (offset .sp 32),
   .addSubImm .W64 .ADD (x 1) .sp 32 false,
   .bl (-48156),
   .b (-76),
   .ldr .W64 .X64 false (x 10) (offset (x 9) 200),
   .tbz .W64 false (x 10) 63 32,
   .ldr .W64 .X64 false (x 10) (offset (x 9) 112),
   .ldr .W64 .X64 false (x 11) (offset (x 9) 96),
   .addSubShift .W64 .SUBS .xzr (x 10) (x 11) .LSL 0,
   .bCond .CC 16,
   .ldr .W64 .X64 false (x 10) (offset (x 9) 48),
   .logicalImm .W64 .ORR (x 10) (x 10) 64,
   .str .X64 (x 10) (offset (x 9) 48),
   .moveWide .W64 .MOVZ (x 0) 0 0,
   .ldp .W64 false (x 29) (x 30) (.PostIndex .sp 48),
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

theorem wrapperAt {base callee : BitVec 64} {s u t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (eval : (program base).evalInst (instruction i) s = u)
    (tail : Steps base callee events u t) : Steps base callee (observe base i.val s :: events) s t := by
  apply Steps.wrapper pc _ tail
  rw [← eval]
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

theorem steps_append {base callee : BitVec 64} {a b c : State} {xs ys}
    (left : Steps base callee xs a b) (right : Steps base callee ys b c) :
    Steps base callee (xs ++ ys) a c := by
  induction left with
  | stop => exact right
  | wrapper pc step _ ih => exact .wrapper pc step (ih right)
  | callee pc step _ ih => exact .callee pc step (ih right)

theorem embed_callee {base callee : BitVec 64} {s t : State} {events}
    (run : Quic.HeapFree.ARM64.Steps callee events s t) : Steps base callee events s t := by
  induction run with
  | nil => exact .stop _
  | next pc step _ ih => exact .callee pc step ih

end Quic.StreamAdvance.ARM64
