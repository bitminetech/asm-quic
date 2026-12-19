import Proofs.QuicCryptoOutARM64Decode
import Proofs.QuicCryptoOutARM64Engine
import Proofs.QuicCryptoOutSite

namespace Quic.CryptoOut.ARM64

open Quic.Baseline Quic.CryptoOut.Registered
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
   (.logicalShift .W64 .ORR (.gpr 22) .xzr (.gpr 1) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 2) 0)),
   (.addSubShift .W64 .ADD (.gpr 21) (.gpr 19) (.gpr 21) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 2) 8)),
   (.addSubShift .W64 .ADD (.gpr 20) (.gpr 19) (.gpr 20) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 2) 16)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 23) 4080 false),
   (.bCond .HI 192),
   (.moveWide .W64 .MOVZ (.gpr 9) 7440 0),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 23) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 0)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0),
   (.bCond .HI 172),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 0)),
   (.cbz .W64 true (.gpr 9) 52),
   (.moveWide .W64 .MOVZ (.gpr 9) 4080 0),
   (.str .X64 (.gpr 9) (.Offset .sp 96)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 19) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false),
   (.bl (-21608)),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 104)),
   (.cbz .W64 false (.gpr 9) 124),
   (.str .X64 (.gpr 9) (.Offset (.gpr 21) 0)),
   (.str .X64 .xzr (.Offset (.gpr 21) 8)),
   (.str .X64 .xzr (.Offset (.gpr 21) 16)),
   (.b 24),
   (.moveWide .W64 .MOVZ (.gpr 9) 4080 0),
   (.addSubShift .W64 .SUB (.gpr 9) (.gpr 9) (.gpr 23) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 21) 8)),
   (.addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0),
   (.bCond .HI 96),
   (.str .X64 (.gpr 23) (.Offset .sp 96)),
   (.str .X64 .xzr (.Offset .sp 104)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 96 false),
   (.bl (-2300)),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 0)),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 9) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 21) 8)),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 23) .LSL 0),
   (.moveWide .W64 .MOVZ (.gpr 11) 0 0),
   (.addSubShift .W64 .SUBS .xzr (.gpr 11) (.gpr 23) .LSL 0),
   (.bCond .EQ 20),
   (.ldr .W32 .B8 false (.gpr 12) (.RegOffset (.gpr 22) (.gpr 11) .UXTX 0)),
   (.str .B8 (.gpr 12) (.RegOffset (.gpr 9) (.gpr 11) .UXTX 0)),
   (.addSubImm .W64 .ADD (.gpr 11) (.gpr 11) 1 false),
   (.b (-20)),
   (.str .X64 (.gpr 10) (.Offset (.gpr 21) 8)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.b 16),
   (.moveWide .W64 .MOVZ (.gpr 0) 2 0),
   (.b 8),
   (.moveWide .W64 .MOVZ (.gpr 0) 1 0),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 268)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 67 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.CryptoOut.ARM64
