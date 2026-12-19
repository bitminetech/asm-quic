import Proofs.QuicAckFrameARM64Decode
import Proofs.QuicAckFrameARM64Engine
import Proofs.QuicAckFrameSite

namespace Quic.AckFrame.ARM64

open Quic.Baseline Quic.AckFrame.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open Arm64

def instructions : List Instr :=
  [(.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-96))),
   (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false),
   (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.addSubImm .W64 .SUB .sp .sp 48 false),
   (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 2) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 21) (.gpr 0) 80 false),
   (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 3) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 1) 0)),
   (.moveWide .W64 .MOVZ (.gpr 10) 1184 0),
   (.addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 40 false),
   (.bCond .CC 580),
   (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 0) 72)),
   (.addSubImm .W64 .SUB (.gpr 23) (.gpr 23) 1 false),
   (.addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 32 false),
   (.bitfield .W64 .UBFM (.gpr 10) (.gpr 10) 4 63),
   (.addSubShift .W64 .SUBS .xzr (.gpr 23) (.gpr 10) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 23) (.gpr 23) (.gpr 10) .LS),
   (.addSubShift .W64 .ADD (.gpr 0) (.gpr 19) (.gpr 9) .LSL 0),
   (.moveWide .W32 .MOVZ (.gpr 10) 2 0),
   (.str .B8 (.gpr 10) (.PostIndex (.gpr 0) 1)),
   (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 21) 8)),
   (.str .X64 (.gpr 1) (.Offset .sp 0)),
   (.moveWide .W64 .MOVZ (.gpr 2) 8 0),
   (.str .X64 (.gpr 2) (.Offset .sp 8)),
   (.str .X64 (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-64576)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)),
   (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0),
   (.bCond .NE (-12)),
   (.moveWide .W64 .MOVZ (.gpr 1) 0 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 16)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false),
   (.bCond .NE 36),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 20) 8)),
   (.ldr .W64 .X64 false (.gpr 10) (.UnscaledOffset (.gpr 21) (-48))),
   (.addSubShift .W64 .SUBS (.gpr 1) (.gpr 9) (.gpr 10) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 1) .xzr (.gpr 1) .CC),
   (.bitfield .W64 .UBFM (.gpr 1) (.gpr 1) 3 63),
   (.logicalImm .W64 .ORR (.gpr 9) .xzr 1073741823),
   (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 9) .LSL 0),
   (.condSelect .W64 .CSEL (.gpr 1) (.gpr 1) (.gpr 9) .LS),
   (.str .X64 (.gpr 1) (.Offset .sp 0)),
   (.moveWide .W64 .MOVZ (.gpr 2) 8 0),
   (.str .X64 (.gpr 2) (.Offset .sp 8)),
   (.str .X64 (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-64696)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)),
   (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0),
   (.bCond .NE (-12)),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 23) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 0)),
   (.moveWide .W64 .MOVZ (.gpr 2) 8 0),
   (.str .X64 (.gpr 2) (.Offset .sp 8)),
   (.str .X64 (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-64772)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)),
   (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0),
   (.bCond .NE (-12)),
   (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 21) 0)),
   (.addSubShift .W64 .SUB (.gpr 1) (.gpr 10) (.gpr 9) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 0)),
   (.moveWide .W64 .MOVZ (.gpr 2) 8 0),
   (.str .X64 (.gpr 2) (.Offset .sp 8)),
   (.str .X64 (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-64852)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)),
   (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0),
   (.bCond .NE (-12)),
   (.cbz .W64 false (.gpr 23) 180),
   (.ldr .W64 .X64 false (.gpr 9) (.PostIndex (.gpr 21) 16)),
   (.ldp .W64 false (.gpr 10) (.gpr 11) (.Offset (.gpr 21) 0)),
   (.addSubShift .W64 .SUB (.gpr 1) (.gpr 9) (.gpr 11) .LSL 0),
   (.addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 2 false),
   (.addSubShift .W64 .SUB (.gpr 24) (.gpr 11) (.gpr 10) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 0)),
   (.moveWide .W64 .MOVZ (.gpr 2) 8 0),
   (.str .X64 (.gpr 2) (.Offset .sp 8)),
   (.str .X64 (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-64948)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)),
   (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0),
   (.bCond .NE (-12)),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 24) .LSL 0),
   (.str .X64 (.gpr 1) (.Offset .sp 0)),
   (.moveWide .W64 .MOVZ (.gpr 2) 8 0),
   (.str .X64 (.gpr 2) (.Offset .sp 8)),
   (.str .X64 (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-65024)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 32)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 24 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 16)),
   (.addSubShift .W64 .ADD (.gpr 3) (.gpr 0) (.gpr 2) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 4) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 4) (.PostIndex (.gpr 0) 1)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 0) (.gpr 3) .LSL 0),
   (.bCond .NE (-12)),
   (.addSubImm .W64 .SUB (.gpr 23) (.gpr 23) 1 false),
   (.b (-176)),
   (.addSubShift .W64 .SUB (.gpr 0) (.gpr 0) (.gpr 19) .LSL 0),
   (.b 8),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.str .X64 (.gpr 0) (.Offset (.gpr 22) 0)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.addSubImm .W64 .ADD .sp .sp 48 false),
   (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 96)),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 672)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 168 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.AckFrame.ARM64
