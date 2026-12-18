import Proofs.QuicSegmentAddARM64Decode
import Proofs.QuicSegmentAddARM64Engine
import Proofs.QuicSegmentAddSite

namespace Quic.SegmentAdd.ARM64

open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open Arm64

def instructions : List Instr :=
  [(.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-112))),
   (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false),
   (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)),
   (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 3) .LSL 0),
   (.ldp .W64 false (.gpr 9) (.gpr 21) (.Offset (.gpr 1) 0)),
   (.ldp .W64 false (.gpr 23) (.gpr 10) (.Offset (.gpr 1) 16)),
   (.addSubShift .W64 .ADD (.gpr 22) (.gpr 2) (.gpr 10) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 24) (.gpr 27) (.gpr 9) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 304 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 23) .LSL 0),
   (.bCond .CS 196),
   (.ldr .W64 .X64 false (.gpr 25) (.Offset (.gpr 24) 0)),
   (.cbz .W64 false (.gpr 25) 76),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 25) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 8)),
   (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 9) 16)),
   (.addSubShift .W64 .ADD (.gpr 11) (.gpr 10) (.gpr 11) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 11) .LSL 0),
   (.bCond .CS 32),
   (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 10) .LSL 0),
   (.bCond .CC 32),
   (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0),
   (.bCond .CS 148),
   (.addSubShift .W64 .SUB (.gpr 12) (.gpr 11) (.gpr 21) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 22) (.gpr 22) (.gpr 12) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 11) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 9) .LSL 0),
   (.b (-72)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 10) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 26) (.gpr 23) (.gpr 10) .CC),
   (.b 8),
   (.logicalShift .W64 .ORR (.gpr 26) .xzr (.gpr 23) .LSL 0),
   (.addSubShift .W64 .SUB (.gpr 0) (.gpr 26) (.gpr 21) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 0) (.gpr 0) 24 false),
   (.str .X64 (.gpr 0) (.Offset .sp 96)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false),
   (.bl (-49996)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)),
   (.cbz .W64 false (.gpr 0) 68),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 0) .LSL 0),
   (.str .X64 (.gpr 25) (.Offset (.gpr 9) 0)),
   (.str .X64 (.gpr 21) (.Offset (.gpr 9) 8)),
   (.addSubShift .W64 .SUB (.gpr 10) (.gpr 26) (.gpr 21) .LSL 0),
   (.str .X64 (.gpr 10) (.Offset (.gpr 9) 16)),
   (.str .X64 (.gpr 0) (.Offset (.gpr 24) 0)),
   (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 9) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false),
   (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 22) 0)),
   (.str .B8 (.gpr 11) (.Offset (.gpr 9) 0)),
   (.addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false),
   (.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false),
   (.cbz .W64 true (.gpr 10) (-20)),
   (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 26) .LSL 0),
   (.b (-188)),
   (.moveWide .W64 .MOVZ (.gpr 9) 1 0),
   (.b 8),
   (.moveWide .W64 .MOVZ (.gpr 9) 0 0),
   (.str .X64 (.gpr 9) (.Offset (.gpr 19) 0)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)),
   (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 112)),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 296)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 74 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.SegmentAdd.ARM64
