import Expected.QuicStreamResetLocalARM64Machine
import Proofs.QuicHeapFreeARM64Fetch

namespace Quic.StreamResetLocal.ARM64

open Arm64

def x (i : Nat) : Reg := .gpr (BitVec.ofNat 5 i)
def offset (base : Reg) (amount : BitVec 64) : AddrMode := .Offset base amount

def instructions : List Instr :=
  [.stp .W64 (x 29) (x 30) (.PreIndex .sp (-16)),
   .addSubImm .W64 .ADD (x 29) .sp 0 false,
   .ldr .W64 .X64 false (x 3) (offset (x 1) 0),
   .addSubShift .W64 .ADD (x 3) (x 0) (x 3) .LSL 0,
   .ldr .W64 .X64 false (x 4) (offset (x 2) 0),
   .str .X64 (x 4) (offset (x 3) 64),
   .ldr .W64 .X64 false (x 9) (offset (x 3) 48),
   .logicalImm .W64 .ANDS .xzr (x 9) 2048,
   .bCond .NE 40,
   .moveWide .W64 .MOVZ (x 10) 18944 0,
   .logicalShift .W64 .ORR (x 9) (x 9) (x 10) .LSL 0,
   .logicalImm .W64 .ANDS .xzr (x 9) 256,
   .bCond .NE 12,
   .moveWide .W64 .MOVZ (x 10) 1280 0,
   .logicalShift .W64 .ORR (x 9) (x 9) (x 10) .LSL 0,
   .logicalImm .W64 .AND (x 9) (x 9) (-13),
   .str .X64 (x 9) (offset (x 3) 48),
   .bl 44,
   .moveWide .W64 .MOVZ (x 0) 0 0,
   .ldp .W64 false (x 29) (x 30) (.PostIndex .sp 16),
   .ret (x 30)]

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

theorem wrapperAt {base : BitVec 64} {s u t : State} {events}
    (i : Fin words.length) (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (eval : (program base).evalInst (instruction i) s = u)
    (tail : Steps base events u t) : Steps base (observe base i.val s :: events) s t := by
  apply Steps.wrapper pc _ tail
  rw [← eval]
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

theorem steps_append {base : BitVec 64} {a b c : State} {xs ys}
    (left : Steps base xs a b) (right : Steps base ys b c) :
    Steps base (xs ++ ys) a c := by
  induction left with
  | stop => exact right
  | wrapper pc step _ ih => exact .wrapper pc step (ih right)

end Quic.StreamResetLocal.ARM64
