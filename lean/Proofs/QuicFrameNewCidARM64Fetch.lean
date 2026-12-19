import Proofs.QuicFrameNewCidARM64Decode
import Proofs.QuicFrameNewCidARM64Engine
import Proofs.QuicFrameNewCidSite

namespace Quic.FrameNewCid.ARM64

open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 30000000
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
   (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 16)),
   (.str .X64 (.gpr 8) (.Offset .sp 64)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 72 false),
   (.moveWide .W64 .MOVZ (.gpr 10) 16 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0),
   (.bCond .CS 536),
   (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 6) (.gpr 3) 6 63),
   (.moveWide .W64 .MOVZ (.gpr 4) 1 0),
   (.dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 6)),
   (.addSubShift .W64 .SUB (.gpr 5) (.gpr 1) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 4) .LSL 0),
   (.bCond .CC 508),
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
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 4 false),
   (.bCond .NE (-88)),
   (.ldr .W64 .X64 false (.gpr 22) (.Offset .sp 72)),
   (.ldr .W64 .X64 false (.gpr 8) (.Offset .sp 64)),
   (.addSubShift .W64 .ADD (.gpr 19) (.gpr 19) (.gpr 8) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 6) .LSL 0),
   (.bCond .CC 432),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 1) .LSL 0),
   (.bCond .CS 424),
   (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 0)),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false),
   (.cbz .W64 false (.gpr 3) 412),
   (.moveWide .W64 .MOVZ (.gpr 7) 20 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 3) .LSL 0),
   (.bCond .CC 400),
   (.addSubShift .W64 .SUB (.gpr 7) (.gpr 1) (.gpr 9) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) (.gpr 3) 16 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 1) .LSL 0),
   (.bCond .CC 384),
   (.addSubShift .W64 .ADD (.gpr 1) (.gpr 1) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 104)),
   (.cbz .W64 false (.gpr 7) 344),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 224)),
   (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 216)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 7) .LSL 0),
   (.bCond .CS 8),
   (.logicalShift .W64 .ORR (.gpr 6) .xzr (.gpr 7) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 19) 136)),
   (.ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 19) 192)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 6) .LSL 0),
   (.bCond .CS 28),
   (.addSubImm .W64 .ADDS .xzr (.gpr 2) 1 false),
   (.bCond .EQ 12),
   (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 22) .LSL 0),
   (.bCond .NE 300),
   (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 22) .LSL 0),
   (.b 272),
   (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 6) .LSL 0),
   (.bCond .CS 100),
   (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0),
   (.bCond .CC 276),
   (.addSubImm .W64 .ADDS .xzr (.gpr 2) 1 false),
   (.bCond .EQ 12),
   (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 4) .LSL 0),
   (.bCond .NE 260),
   (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 4) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 72)),
   (.logicalImm .W64 .ORR (.gpr 7) (.gpr 7) 65536),
   (.str .X64 (.gpr 7) (.Offset (.gpr 19) 72)),
   (.addSubImm .W64 .ADD (.gpr 8) (.gpr 19) 104 false),
   (.addSubImm .W64 .ADDS .xzr (.gpr 5) 1 false),
   (.bCond .EQ 128),
   (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 160)),
   (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 0)),
   (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 176)),
   (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 16)),
   (.ldp .W64 false (.gpr 7) (.gpr 10) (.Offset (.gpr 19) 192)),
   (.stp .W64 (.gpr 7) (.gpr 10) (.Offset (.gpr 8) 32)),
   (.ldr .W64 .X64 false (.gpr 7) (.Offset (.gpr 19) 208)),
   (.str .X64 (.gpr 7) (.Offset (.gpr 8) 48)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 5) .LSL 0),
   (.bCond .EQ 44),
   (.b 80),
   (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 6) .LSL 0),
   (.bCond .CS 44),
   (.addSubImm .W64 .ADDS .xzr (.gpr 2) 1 false),
   (.bCond .EQ 12),
   (.addSubShift .W64 .SUBS .xzr (.gpr 2) (.gpr 5) .LSL 0),
   (.bCond .NE 164),
   (.logicalShift .W64 .ORR (.gpr 2) .xzr (.gpr 5) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 4) .LSL 0),
   (.bCond .NE 44),
   (.moveWide .W64 .MOVN (.gpr 7) 0 0),
   (.str .X64 (.gpr 7) (.Offset (.gpr 19) 192)),
   (.b 120),
   (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 4) .LSL 0),
   (.bCond .EQ 112),
   (.addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 5) .LSL 0),
   (.bCond .EQ 104),
   (.addSubImm .W64 .ADDS .xzr (.gpr 5) 1 false),
   (.bCond .EQ 8),
   (.b 112),
   (.addSubImm .W64 .ADD (.gpr 8) (.gpr 19) 160 false),
   (.str .X64 (.gpr 3) (.Offset (.gpr 8) 0)),
   (.str .X64 .xzr (.Offset (.gpr 8) 8)),
   (.str .X64 .xzr (.Offset (.gpr 8) 16)),
   (.str .X64 .xzr (.Offset (.gpr 8) 24)),
   (.str .X64 (.gpr 22) (.Offset (.gpr 8) 32)),
   (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 8 false),
   (.moveWide .W64 .MOVZ (.gpr 9) 0 0),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 0)),
   (.str .B8 (.gpr 7) (.RegOffset (.gpr 8) (.gpr 9) .UXTX 0)),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 3) .LSL 0),
   (.bCond .CC (-16)),
   (.addSubShift .W64 .ADD (.gpr 20) (.gpr 20) (.gpr 3) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 8) (.gpr 8) 32 false),
   (.moveWide .W64 .MOVZ (.gpr 9) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 3) 16 0),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 20) (.gpr 9) .UXTX 0)),
   (.str .B8 (.gpr 7) (.RegOffset (.gpr 8) (.gpr 9) .UXTX 0)),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 3) .LSL 0),
   (.bCond .CC (-16)),
   (.stp .W64 (.gpr 6) (.gpr 2) (.Offset (.gpr 19) 216)),
   (.moveWide .W64 .MOVZ (.gpr 7) 0 0),
   (.b 16),
   (.moveWide .W64 .MOVZ (.gpr 7) 10 0),
   (.b 8),
   (.moveWide .W64 .MOVZ (.gpr 7) 9 0),
   (.stp .W64 (.gpr 7) (.gpr 1) (.Offset (.gpr 21) 0)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 620)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 155 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.FrameNewCid.ARM64
