import Proofs.QuicFrameStreamARM64Scalar
import Proofs.QuicFrameStreamARM64Engine
import Proofs.QuicFrameStreamSite

namespace Quic.FrameStream.ARM64

open Quic.Baseline Quic.FrameStream.Registered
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
   (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 2) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 3) .LSL 0),
   (.ldp .W64 false (.gpr 8) (.gpr 9) (.Offset (.gpr 1) 0)),
   (.ldp .W64 false (.gpr 1) (.gpr 22) (.Offset (.gpr 1) 16)),
   (.str .X64 (.gpr 8) (.Offset .sp 64)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false),
   (.moveWide .W64 .MOVZ (.gpr 10) 8 0),
   (.moveWide .W64 .MOVZ (.gpr 6) 0 0),
   (.logicalShift .W64 .ANDS .xzr (.gpr 22) (.gpr 10) .LSL 0),
   (.bCond .EQ 76),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0),
   (.bCond .CS 164),
   (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 6) (.gpr 3) 6 63),
   (.moveWide .W64 .MOVZ (.gpr 4) 1 0),
   (.dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 6)),
   (.addSubShift .W64 .SUB (.gpr 5) (.gpr 1) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0),
   (.bCond .CC 136),
   (.addSubShift .W64 .ADD (.gpr 4) (.gpr 9) (.gpr 4) .LSL 0),
   (.logicalImm .W64 .AND (.gpr 6) (.gpr 3) 63),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 4) .LSL 0),
   (.bCond .CS 20),
   (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0)),
   (.logicalShift .W64 .ORR (.gpr 6) (.gpr 3) (.gpr 6) .LSL 8),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false),
   (.b (-20)),
   (.str .X64 (.gpr 6) (.Offset (.gpr 2) 0)),
   (.addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 8 false),
   (.bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 1 63),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 1 false),
   (.bCond .NE (-100)),
   (.addSubShift .W64 .SUB (.gpr 8) (.gpr 1) (.gpr 9) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 88)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 8) .LSL 0),
   (.bCond .HI 64),
   (.logicalImm .W64 .ANDS .xzr (.gpr 22) 2),
   (.condSelect .W64 .CSEL (.gpr 11) (.gpr 8) (.gpr 11) .EQ),
   (.str .X64 (.gpr 11) (.Offset .sp 88)),
   (.addSubShift .W64 .ADD (.gpr 23) (.gpr 9) (.gpr 11) .LSL 0),
   (.logicalImm .W64 .AND (.gpr 8) (.gpr 9) 7),
   (.logicalImm .W64 .AND (.gpr 10) (.gpr 22) 1),
   (.stp .W64 (.gpr 8) (.gpr 10) (.Offset .sp 96)),
   (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) (-8)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false),
   (.addSubShift .W64 .ADD (.gpr 2) (.gpr 20) (.gpr 9) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 21) .LSL 0),
   (.bl (-10960)),
   (.str .X64 (.gpr 23) (.Offset (.gpr 21) 8)),
   (.b 8),
   (.moveWide .W64 .MOVZ (.gpr 0) 2 0),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 260)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 65 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.FrameStream.ARM64
