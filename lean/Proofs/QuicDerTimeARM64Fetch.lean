import Proofs.QuicDerTimeARM64Scalar
import Proofs.QuicDerTimeARM64Engine
import Proofs.QuicDerTimeSite

namespace Quic.DerTime.ARM64

open Quic.Baseline Quic.DerTime.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open Arm64

def instructions : List Instr :=
  [(.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-160))),
   (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false),
   (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)),
   (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 2) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 1) 0)),
   (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset (.gpr 1) 8)),
   (.addSubShift .W64 .ADD (.gpr 19) (.gpr 0) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .SUB (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 23) 23 false),
   (.bCond .EQ 28),
   (.addSubImm .W64 .SUBS .xzr (.gpr 23) 24 false),
   (.bCond .NE 476),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 15 false),
   (.bCond .NE 468),
   (.moveWide .W64 .MOVZ (.gpr 20) 4 0),
   (.b 16),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 13 false),
   (.bCond .NE 452),
   (.moveWide .W64 .MOVZ (.gpr 20) 2 0),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 10) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 9) (.UnscaledOffset (.gpr 9) (-1))),
   (.addSubImm .W32 .SUBS .xzr (.gpr 9) 90 false),
   (.bCond .NE 432),
   (.addSubImm .W64 .ADD (.gpr 21) .sp 112 false),
   (.addSubImm .W64 .ADD (.gpr 22) .sp 160 false),
   (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 0)),
   (.str .B8 (.gpr 9) (.Offset .sp 104)),
   (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 1)),
   (.str .B8 (.gpr 9) (.Offset .sp 105)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 20) 4 false),
   (.bCond .NE 20),
   (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 2)),
   (.str .B8 (.gpr 9) (.Offset .sp 106)),
   (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 19) 3)),
   (.str .B8 (.gpr 9) (.Offset .sp 107)),
   (.str .X64 (.gpr 20) (.Offset .sp 96)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 104 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false),
   (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 21) .LSL 0),
   (.bl (-236)),
   (.addSubShift .W64 .ADD (.gpr 19) (.gpr 19) (.gpr 20) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 20) 2 0),
   (.addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 8 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0),
   (.bCond .NE (-76)),
   (.ldr .W64 .X64 false (.gpr 20) (.Offset .sp 112)),
   (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false),
   (.bCond .EQ 332),
   (.addSubImm .W64 .SUBS .xzr (.gpr 23) 23 false),
   (.bCond .NE 20),
   (.addSubImm .W64 .SUBS .xzr (.gpr 20) 50 false),
   (.bCond .CS 8),
   (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 100 false),
   (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 1900 false),
   (.cbz .W64 false (.gpr 20) 304),
   (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 120)),
   (.addSubImm .W64 .SUB (.gpr 9) (.gpr 21) 1 false),
   (.addSubImm .W64 .SUBS .xzr (.gpr 9) 11 false),
   (.bCond .HI 288),
   (.cbz .W64 false (.gpr 22) 284),
   (.addSubImm .W64 .SUBS .xzr (.gpr 21) 2 false),
   (.bCond .EQ 20),
   (.logicalShift .W64 .EOR (.gpr 9) (.gpr 21) (.gpr 21) .LSR 3),
   (.logicalImm .W64 .AND (.gpr 9) (.gpr 9) 1),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 30 false),
   (.b 36),
   (.moveWide .W64 .MOVZ (.gpr 9) 100 0),
   (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 20) (.gpr 9)),
   (.dataProc3 .W64 .MSUB (.gpr 11) (.gpr 10) (.gpr 9) (.gpr 20)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 11) 0 false),
   (.condSelect .W64 .CSEL (.gpr 10) (.gpr 10) (.gpr 20) .EQ),
   (.logicalImm .W64 .ANDS .xzr (.gpr 10) 3),
   (.condSelect .W64 .CSINC (.gpr 9) .xzr .xzr .NE),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 28 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 9) .LSL 0),
   (.bCond .HI 220),
   (.ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 136)),
   (.ldr .W64 .X64 false (.gpr 11) (.Offset .sp 152)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 9) 23 false),
   (.bCond .HI 204),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 59 false),
   (.bCond .HI 196),
   (.addSubImm .W64 .SUBS .xzr (.gpr 11) 59 false),
   (.bCond .HI 188),
   (.moveWide .W64 .MOVZ (.gpr 12) 3600 0),
   (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 9) (.gpr 12) (.gpr 11)),
   (.moveWide .W64 .MOVZ (.gpr 12) 60 0),
   (.dataProc3 .W64 .MADD (.gpr 23) (.gpr 10) (.gpr 12) (.gpr 23)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 21) 2 false),
   (.condSelect .W64 .CSINC (.gpr 9) .xzr .xzr .HI),
   (.addSubShift .W64 .SUB (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 9) 400 0),
   (.dataProc2 .W64 .UDIV (.gpr 10) (.gpr 20) (.gpr 9)),
   (.dataProc3 .W64 .MSUB (.gpr 11) (.gpr 10) (.gpr 9) (.gpr 20)),
   (.addSubImm .W64 .ADD (.gpr 12) (.gpr 21) 9 false),
   (.moveWide .W64 .MOVZ (.gpr 13) 12 0),
   (.dataProc2 .W64 .UDIV (.gpr 14) (.gpr 12) (.gpr 13)),
   (.dataProc3 .W64 .MSUB (.gpr 12) (.gpr 14) (.gpr 13) (.gpr 12)),
   (.moveWide .W64 .MOVZ (.gpr 13) 153 0),
   (.dataProc3 .W64 .MADD (.gpr 12) (.gpr 12) (.gpr 13) .xzr),
   (.addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 2 false),
   (.moveWide .W64 .MOVZ (.gpr 13) 5 0),
   (.dataProc2 .W64 .UDIV (.gpr 12) (.gpr 12) (.gpr 13)),
   (.addSubShift .W64 .ADD (.gpr 12) (.gpr 12) (.gpr 22) .LSL 0),
   (.addSubImm .W64 .SUB (.gpr 12) (.gpr 12) 1 false),
   (.moveWide .W64 .MOVZ (.gpr 13) 365 0),
   (.dataProc3 .W64 .MADD (.gpr 14) (.gpr 11) (.gpr 13) .xzr),
   (.addSubShift .W64 .ADD (.gpr 14) (.gpr 14) (.gpr 11) .LSR 2),
   (.moveWide .W64 .MOVZ (.gpr 13) 100 0),
   (.dataProc2 .W64 .UDIV (.gpr 15) (.gpr 11) (.gpr 13)),
   (.addSubShift .W64 .SUB (.gpr 14) (.gpr 14) (.gpr 15) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 14) (.gpr 14) (.gpr 12) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 13) 15025 0),
   (.moveWide .W64 .MOVK (.gpr 13) 2 16),
   (.moveWide .W64 .MOVK (.gpr 13) 0 32),
   (.moveWide .W64 .MOVK (.gpr 13) 0 48),
   (.dataProc3 .W64 .MADD (.gpr 15) (.gpr 10) (.gpr 13) .xzr),
   (.addSubShift .W64 .ADD (.gpr 15) (.gpr 15) (.gpr 14) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 13) 64108 0),
   (.moveWide .W64 .MOVK (.gpr 13) 10 16),
   (.moveWide .W64 .MOVK (.gpr 13) 0 32),
   (.moveWide .W64 .MOVK (.gpr 13) 0 48),
   (.addSubShift .W64 .SUB (.gpr 15) (.gpr 15) (.gpr 13) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 13) 20864 0),
   (.moveWide .W64 .MOVK (.gpr 13) 1 16),
   (.moveWide .W64 .MOVK (.gpr 13) 0 32),
   (.moveWide .W64 .MOVK (.gpr 13) 0 48),
   (.dataProc3 .W64 .MADD (.gpr 0) (.gpr 15) (.gpr 13) (.gpr 23)),
   (.moveWide .W64 .MOVZ (.gpr 9) 1 0),
   (.b 12),
   (.moveWide .W64 .MOVZ (.gpr 9) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.stp .W64 (.gpr 9) (.gpr 0) (.Offset (.gpr 24) 0)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)),
   (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 160)),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 580)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 145 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.DerTime.ARM64
