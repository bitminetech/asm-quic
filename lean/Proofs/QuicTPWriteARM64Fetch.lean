import Proofs.QuicTPWriteARM64Decode
import Proofs.QuicTPWriteARM64Engine
import Proofs.QuicTPWriteSite

namespace Quic.TPWrite.ARM64

open Quic.Baseline Quic.TPWrite.Registered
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
   (.addSubImm .W64 .SUB .sp .sp 64 false),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 0) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 19) .xzr (.gpr 1) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 0) (.gpr 2) 8 false),
   (.moveWide .W64 .MOVZ (.gpr 9) 17 0),
   (.str .X64 (.gpr 9) (.Offset .sp 16)),
   (.moveWide .W64 .MOVZ (.gpr 1) 1 0),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 80)),
   (.str .X64 (.gpr 0) (.Offset .sp 24)),
   (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false),
   (.bl (-480)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.moveWide .W64 .MOVZ (.gpr 1) 3 0),
   (.moveWide .W64 .MOVZ (.gpr 2) 1452 0),
   (.str .X64 (.gpr 0) (.Offset .sp 24)),
   (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false),
   (.bl (-556)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.moveWide .W64 .MOVZ (.gpr 1) 4 0),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 104)),
   (.str .X64 (.gpr 0) (.Offset .sp 24)),
   (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false),
   (.bl (-632)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.moveWide .W64 .MOVZ (.gpr 1) 5 0),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 112)),
   (.str .X64 (.gpr 0) (.Offset .sp 24)),
   (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false),
   (.bl (-708)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.moveWide .W64 .MOVZ (.gpr 1) 6 0),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 112)),
   (.str .X64 (.gpr 0) (.Offset .sp 24)),
   (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false),
   (.bl (-784)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.moveWide .W64 .MOVZ (.gpr 1) 8 0),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 120)),
   (.str .X64 (.gpr 0) (.Offset .sp 24)),
   (.stp .W64 (.gpr 1) (.gpr 2) (.Offset .sp 0)),
   (.addSubImm .W64 .ADD (.gpr 0) .sp 0 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 8 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 16 false),
   (.addSubImm .W64 .ADD (.gpr 3) .sp 32 false),
   (.bl (-860)),
   (.cbz .W64 false (.gpr 0) 8),
   (.system true 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 24)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 40 false),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32)),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.moveWide .W32 .MOVZ (.gpr 9) 12 0),
   (.str .B8 (.gpr 9) (.PostIndex (.gpr 0) 1)),
   (.str .B8 .xzr (.PostIndex (.gpr 0) 1)),
   (.moveWide .W32 .MOVZ (.gpr 9) 15 0),
   (.str .B8 (.gpr 9) (.PostIndex (.gpr 0) 1)),
   (.moveWide .W32 .MOVZ (.gpr 9) 8 0),
   (.str .B8 (.gpr 9) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 96 false),
   (.moveWide .W64 .MOVZ (.gpr 2) 8 0),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 16)),
   (.cbz .W64 false (.gpr 9) 40),
   (.str .B8 .xzr (.PostIndex (.gpr 0) 1)),
   (.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 232)),
   (.str .B8 (.gpr 2) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .ADD (.gpr 1) (.gpr 19) 240 false),
   (.cbz .W64 false (.gpr 2) 20),
   (.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 1) 1)),
   (.str .B8 (.gpr 3) (.PostIndex (.gpr 0) 1)),
   (.addSubImm .W64 .SUBS (.gpr 2) (.gpr 2) 1 false),
   (.bCond .NE (-12)),
   (.addSubShift .W64 .SUB (.gpr 0) (.gpr 0) (.gpr 21) .LSL 0),
   (.addSubImm .W64 .SUB (.gpr 0) (.gpr 0) 8 false),
   (.str .X64 (.gpr 0) (.Offset (.gpr 21) 0)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.addSubImm .W64 .ADD .sp .sp 64 false),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 644)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 161 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.TPWrite.ARM64
