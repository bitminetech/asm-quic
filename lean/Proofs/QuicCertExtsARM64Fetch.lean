import Proofs.QuicCertExtsARM64Decode
import Proofs.QuicCertExtsARM64Engine
import Proofs.QuicCertExtsSite

namespace Quic.CertExts.ARM64

open Quic.Baseline Quic.CertExts.Registered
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
   (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)),
   (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.addSubImm .W64 .SUB .sp .sp 1264 false),
   (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 0) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 2) .LSL 0),
   (.ldp .W64 false (.gpr 21) (.gpr 20) (.Offset (.gpr 1) 0)),
   (.str .X64 (.gpr 20) (.Offset .sp 40)),
   (.stp .W64 .xzr .xzr (.Offset .sp 48)),
   (.addSubShift .W64 .ADD (.gpr 21) (.gpr 20) (.gpr 21) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 24) .sp 96 false),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 20) .LSL 0),
   (.stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 0)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-3152)),
   (.cbz .W64 true (.gpr 0) 644),
   (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset .sp 16)),
   (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 32)),
   (.addSubShift .W64 .ADD (.gpr 4) (.gpr 20) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 5) (.gpr 20) (.gpr 5) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 3) 48 false),
   (.bCond .NE 620),
   (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 21) .LSL 0),
   (.bCond .NE 612),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 21) .LSL 0),
   (.bCond .EQ 584),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 21) (.gpr 20) .LSL 0),
   (.stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 0)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-3224)),
   (.cbz .W64 true (.gpr 0) 572),
   (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset .sp 16)),
   (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 32)),
   (.addSubShift .W64 .ADD (.gpr 4) (.gpr 20) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 5) (.gpr 20) (.gpr 5) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 3) 48 false),
   (.bCond .NE 548),
   (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 5) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 20) .LSL 0),
   (.stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 0)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-3284)),
   (.cbz .W64 true (.gpr 0) 512),
   (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset .sp 16)),
   (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 32)),
   (.addSubShift .W64 .ADD (.gpr 4) (.gpr 20) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 5) (.gpr 20) (.gpr 5) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 3) 6 false),
   (.bCond .NE 488),
   (.logicalShift .W64 .ORR (.gpr 25) .xzr (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUB (.gpr 26) (.gpr 5) (.gpr 4) .LSL 0),
   (.cbz .W64 false (.gpr 26) 476),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 5) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 9) .xzr (.gpr 25) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 10) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 28) 0 0),
   (.ldr .W32 .B8 false (.gpr 11) (.RegOffset (.gpr 19) (.gpr 9) .UXTX 0)),
   (.tbz .W32 true (.gpr 10) 7 12),
   (.addSubImm .W64 .SUBS .xzr (.gpr 11) 128 false),
   (.bCond .EQ 444),
   (.bitfield .W64 .UBFM (.gpr 28) (.gpr 28) 56 55),
   (.logicalShift .W64 .ORR (.gpr 28) (.gpr 28) (.gpr 11) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 11) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0),
   (.bCond .CC (-36)),
   (.tbz .W32 true (.gpr 10) 7 416),
   (.addSubImm .W64 .ADD (.gpr 9) .sp 96 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 24) .LSL 0),
   (.bCond .EQ 68),
   (.ldr .W32 .H16 false (.gpr 10) (.Offset (.gpr 9) 0)),
   (.ldr .W32 .H16 false (.gpr 11) (.Offset (.gpr 9) 2)),
   (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 4 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 26) .LSL 0),
   (.bCond .NE (-24)),
   (.addSubShift .W64 .ADD (.gpr 10) (.gpr 19) (.gpr 10) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 11) (.gpr 19) (.gpr 25) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 12) 0 0),
   (.ldr .W32 .B8 false (.gpr 13) (.RegOffset (.gpr 10) (.gpr 12) .UXTX 0)),
   (.ldr .W32 .B8 false (.gpr 14) (.RegOffset (.gpr 11) (.gpr 12) .UXTX 0)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0),
   (.bCond .NE (-52)),
   (.addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 1 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 26) .LSL 0),
   (.bCond .CC (-24)),
   (.b 340),
   (.moveWide .W64 .MOVZ (.gpr 27) 0 0),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 20) .LSL 0),
   (.stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 0)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-3488)),
   (.cbz .W64 true (.gpr 0) 308),
   (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset .sp 16)),
   (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 32)),
   (.addSubShift .W64 .ADD (.gpr 4) (.gpr 20) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 5) (.gpr 20) (.gpr 5) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 3) 1 false),
   (.bCond .NE 80),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 5) (.gpr 4) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false),
   (.bCond .NE 272),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 19) (.gpr 4) .UXTX 0)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 9) 255 false),
   (.bCond .NE 260),
   (.moveWide .W64 .MOVZ (.gpr 27) 1 0),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 5) .LSL 0),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 22) (.gpr 20) .LSL 0),
   (.stp .W64 (.gpr 9) (.gpr 20) (.Offset .sp 0)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.bl (-3572)),
   (.cbz .W64 true (.gpr 0) 224),
   (.ldp .W64 false (.gpr 3) (.gpr 4) (.Offset .sp 16)),
   (.ldr .W64 .X64 false (.gpr 5) (.Offset .sp 32)),
   (.addSubShift .W64 .ADD (.gpr 4) (.gpr 20) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 5) (.gpr 20) (.gpr 5) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 3) 4 false),
   (.bCond .NE 200),
   (.addSubShift .W64 .SUBS .xzr (.gpr 5) (.gpr 22) .LSL 0),
   (.bCond .NE 192),
   (.str .H16 (.gpr 25) (.Offset (.gpr 24) 0)),
   (.str .H16 (.gpr 26) (.Offset (.gpr 24) 2)),
   (.addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 4 false),
   (.addSubImm .W64 .SUBS .xzr (.gpr 26) 10 false),
   (.bCond .NE 76),
   (.moveWide .W64 .MOVZ (.gpr 9) 257 0),
   (.moveWide .W64 .MOVK (.gpr 9) 41562 16),
   (.moveWide .W64 .MOVK (.gpr 9) 387 32),
   (.moveWide .W64 .MOVK (.gpr 9) 260 48),
   (.addSubShift .W64 .SUBS .xzr (.gpr 28) (.gpr 9) .LSL 0),
   (.bCond .NE 52),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 25) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 9) 0)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 43 false),
   (.bCond .NE 36),
   (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 9) 1)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 10) 6 false),
   (.bCond .NE 24),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 40)),
   (.addSubShift .W64 .SUB (.gpr 4) (.gpr 4) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .SUB (.gpr 5) (.gpr 5) (.gpr 9) .LSL 0),
   (.stp .W64 (.gpr 4) (.gpr 5) (.Offset .sp 48)),
   (.b 76),
   (.cbz .W64 false (.gpr 27) 72),
   (.addSubImm .W64 .SUBS .xzr (.gpr 26) 3 false),
   (.bCond .NE 88),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 25) .LSL 0),
   (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 9) 0)),
   (.ldr .W32 .B8 false (.gpr 11) (.Offset (.gpr 9) 1)),
   (.ldr .W32 .B8 false (.gpr 12) (.Offset (.gpr 9) 2)),
   (.str .B8 (.gpr 10) (.Offset .sp 64)),
   (.str .B8 (.gpr 11) (.Offset .sp 65)),
   (.str .B8 (.gpr 12) (.Offset .sp 66)),
   (.str .X64 (.gpr 26) (.Offset .sp 72)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 64 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 72 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 80 false),
   (.bl 128),
   (.cbz .W64 true (.gpr 0) 36),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 80)),
   (.cbz .W64 false (.gpr 9) 28),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 22) .LSL 0),
   (.b (-584)),
   (.ldp .W64 false (.gpr 4) (.gpr 5) (.Offset .sp 48)),
   (.cbz .W64 false (.gpr 4) 12),
   (.moveWide .W64 .MOVZ (.gpr 3) 1 0),
   (.b 16),
   (.moveWide .W64 .MOVZ (.gpr 3) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 4) 0 0),
   (.moveWide .W64 .MOVZ (.gpr 5) 0 0),
   (.stp .W64 (.gpr 3) (.gpr 4) (.Offset (.gpr 23) 0)),
   (.str .X64 (.gpr 5) (.Offset (.gpr 23) 16)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.addSubImm .W64 .ADD .sp .sp 1264 false),
   (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 784)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 196 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.CertExts.ARM64
