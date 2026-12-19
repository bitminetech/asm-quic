import Proofs.QuicOnLossTimerARM64Decode
import Proofs.QuicOnLossTimerARM64Engine
import Proofs.QuicOnLossTimerSite

namespace Quic.OnLossTimer.ARM64

open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open Arm64

def instructions : List Instr :=
  [(.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-128))),
   (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false),
   (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)),
   (.addSubShift .W64 .ADD (.gpr 19) (.gpr 24) (.gpr 19) .LSL 0),
   (.moveWide .W64 .MOVN (.gpr 21) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 20) 0 0),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 112 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false),
   (.bl (-6184)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 120)),
   (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 56)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 21) .LSL 0),
   (.bCond .CS 12),
   (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 9) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1 false),
   (.addSubImm .W64 .SUBS .xzr (.gpr 20) 3 false),
   (.bCond .CC (-56)),
   (.addSubImm .W64 .ADDS .xzr (.gpr 21) 1 false),
   (.bCond .EQ 56),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 24) .LSL 0),
   (.stp .W64 (.gpr 9) (.gpr 22) (.Offset .sp 96)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false),
   (.bl (-1436)),
   (.addSubImm .W64 .ADD (.gpr 0) (.gpr 19) 2200 false),
   (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 19) 2192)),
   (.addSubShift .W64 .ADD (.gpr 1) (.gpr 24) (.gpr 1) .LSL 0),
   (.bl (-3532)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) (.gpr 24) 208 false),
   (.bl (-616)),
   (.b 340),
   (.moveWide .W64 .MOVN (.gpr 22) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 20) 0 0),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 112 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false),
   (.bl (-6312)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 120)),
   (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 488)),
   (.cbz .W64 false (.gpr 9) 104),
   (.addSubImm .W64 .SUBS .xzr (.gpr 20) 2 false),
   (.bCond .NE 16),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72)),
   (.logicalImm .W64 .ANDS .xzr (.gpr 9) 8),
   (.bCond .EQ 84),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 20) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 96)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false),
   (.bl (-5976)),
   (.cbz .W64 true (.gpr 0) 12),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)),
   (.b 8),
   (.moveWide .W64 .MOVN (.gpr 0) 0 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 64)),
   (.addSubShift .W64 .ADDS (.gpr 9) (.gpr 9) (.gpr 0) .LSL 0),
   (.bCond .CS 12),
   (.addSubImm .W64 .ADDS .xzr (.gpr 9) 1 false),
   (.bCond .NE 8),
   (.moveWide .W64 .MOVN (.gpr 9) 1 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 21) .LSL 0),
   (.bCond .CS 12),
   (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 9) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 20) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1 false),
   (.addSubImm .W64 .SUBS .xzr (.gpr 20) 3 false),
   (.bCond .CC (-148)),
   (.addSubImm .W64 .ADDS .xzr (.gpr 22) 1 false),
   (.bCond .NE 60),
   (.moveWide .W64 .MOVZ (.gpr 22) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 1) 1 0),
   (.str .X64 (.gpr 1) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 112 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false),
   (.bl (-6476)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 120)),
   (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 0)),
   (.logicalImm .W64 .ANDS .xzr (.gpr 9) 2),
   (.bCond .EQ 16),
   (.logicalImm .W64 .ANDS .xzr (.gpr 9) 4),
   (.bCond .NE 8),
   (.moveWide .W64 .MOVZ (.gpr 22) 1 0),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 112 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 120 false),
   (.bl (-6528)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 120)),
   (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 0) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 23) 0)),
   (.logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 8),
   (.str .X64 (.gpr 9) (.Offset (.gpr 23) 0)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 22) 2 false),
   (.bCond .EQ 36),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 19) (.gpr 24) .LSL 0),
   (.stp .W64 (.gpr 9) (.gpr 22) (.Offset .sp 96)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 24) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 112 false),
   (.bl 72),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 112)),
   (.str .X64 (.gpr 9) (.Offset (.gpr 23) 384)),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2296)),
   (.addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false),
   (.bCond .CS 8),
   (.str .X64 (.gpr 9) (.Offset (.gpr 19) 2296)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) (.gpr 24) 208 false),
   (.bl (-956)),
   (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 128)),
   (.ret (.gpr 30))]

theorem decode_image : words.map Arm64.decode = instructions.map some := by decide +kernel

def instruction (i : Fin words.length) : Instr := instructions[i.val]'(by exact i.isLt)

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instruction i) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : Arm64.decode words[i.val] = some (instruction i) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem wrapperAt {prof : Profile} {p : Buffers} {s u t : State} {es}
    (geo : Geometry prof p) (size : (p.code prof).size = 516)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 129 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.OnLossTimer.ARM64
