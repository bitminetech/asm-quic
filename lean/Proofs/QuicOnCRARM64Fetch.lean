import Proofs.QuicOnCRARM64Decode
import Proofs.QuicOnCRARM64Engine
import Proofs.QuicOnCRSite

namespace Quic.OnCR.ARM64

open Quic.Baseline Quic.OnCR.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 30000000
set_option maxRecDepth 32000

open Arm64

def instructions : List Instr :=
  [(.ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 8)),
   (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 0)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 3) .LSL 0),
   (.bCond .CS 452),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)),
   (.moveWide .W64 .MOVZ (.gpr 8) 365 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 7) 0 false),
   (.bCond .EQ 8),
   (.moveWide .W64 .MOVZ (.gpr 8) 303 0),
   (.addSubShift .W64 .ADD (.gpr 1) (.gpr 1) (.gpr 7) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) (.gpr 1) 1 false),
   (.addSubImm .W64 .ADD (.gpr 4) (.gpr 1) 2 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 3) .LSL 0),
   (.bCond .HI 412),
   (.ldr .W32 .B8 false (.gpr 6) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 6) (.gpr 6) 56 55),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 1 false),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0),
   (.bCond .HI 380),
   (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0),
   (.bCond .EQ 8),
   (.moveWide .W64 .MOVZ (.gpr 8) 1 0),
   (.logicalShift .W64 .ORR (.gpr 3) .xzr (.gpr 6) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 1) (.gpr 3) .LSL 0),
   (.bCond .EQ 344),
   (.addSubImm .W64 .ADD (.gpr 6) (.gpr 1) 4 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0),
   (.bCond .HI 340),
   (.ldr .W32 .B8 false (.gpr 5) (.RegOffset (.gpr 0) (.gpr 1) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 5) (.gpr 5) 56 55),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 1 false),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.addSubShift .W64 .ADD (.gpr 5) (.gpr 5) (.gpr 9) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 2 false),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 7) (.gpr 7) 56 55),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 3 false),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 6) (.gpr 6) (.gpr 7) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 6) (.gpr 3) .LSL 0),
   (.bCond .HI 284),
   (.addSubImm .W64 .SUBS .xzr (.gpr 8) 303 false),
   (.bCond .EQ 260),
   (.logicalShift .W64 .ORR (.gpr 10) .xzr (.gpr 4) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 1) .LSL 0),
   (.bCond .EQ 68),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 10) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 7) (.gpr 7) 56 55),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 1 false),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 5) .LSL 0),
   (.bCond .EQ 216),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 2 false),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 7) (.gpr 7) 56 55),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 3 false),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 9) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 7) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 4 false),
   (.b (-68)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 8) 1 false),
   (.bCond .EQ 176),
   (.addSubImm .W64 .SUBS .xzr (.gpr 5) 13 false),
   (.bCond .EQ 44),
   (.addSubImm .W64 .SUBS .xzr (.gpr 5) 57 false),
   (.bCond .HI 160),
   (.moveWide .W64 .MOVZ (.gpr 7) 50179 0),
   (.moveWide .W64 .MOVK (.gpr 7) 57 16),
   (.moveWide .W64 .MOVK (.gpr 7) 15872 32),
   (.moveWide .W64 .MOVK (.gpr 7) 522 48),
   (.dataProc2 .W64 .LSRV (.gpr 7) (.gpr 7) (.gpr 5)),
   (.logicalImm .W64 .ANDS .xzr (.gpr 7) 1),
   (.bCond .NE 128),
   (.b 128),
   (.moveWide .W64 .MOVZ (.gpr 8) 306 0),
   (.addSubImm .W64 .ADD (.gpr 10) (.gpr 1) 8 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 6) .LSL 0),
   (.bCond .HI 112),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 4 false),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 7) (.gpr 7) 56 55),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 1) 5 false),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 9) .LSL 0),
   (.logicalImm .W64 .ANDS .xzr (.gpr 7) 1),
   (.bCond .NE 80),
   (.addSubImm .W64 .ADD (.gpr 10) (.gpr 1) 6 false),
   (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 10) .LSL 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 7) (.gpr 6) .LSL 0),
   (.bCond .NE 64),
   (.moveWide .W64 .MOVZ (.gpr 8) 296 0),
   (.ldr .W32 .B8 false (.gpr 7) (.RegOffset (.gpr 0) (.gpr 10) .UXTX 0)),
   (.bitfield .W64 .UBFM (.gpr 7) (.gpr 7) 56 55),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 10) 1 false),
   (.ldr .W32 .B8 false (.gpr 9) (.RegOffset (.gpr 0) (.gpr 11) .UXTX 0)),
   (.addSubShift .W64 .ADD (.gpr 7) (.gpr 7) (.gpr 9) .LSL 0),
   (.addSubImm .W64 .SUBS .xzr (.gpr 7) 1027 false),
   (.bCond .EQ 20),
   (.addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 2 false),
   (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 6) .LSL 0),
   (.bCond .NE (-36)),
   (.b 16),
   (.moveWide .W64 .MOVZ (.gpr 8) 0 0),
   (.b 8),
   (.moveWide .W64 .MOVZ (.gpr 8) 303 0),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 6) .LSL 0),
   (.b (-344)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 8) 1 false),
   (.bCond .NE 8),
   (.moveWide .W64 .MOVZ (.gpr 8) 306 0),
   (.str .X64 (.gpr 8) (.Offset (.gpr 2) 0)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 480)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 120 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.OnCR.ARM64
