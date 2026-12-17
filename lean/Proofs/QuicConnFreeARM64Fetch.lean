import Proofs.QuicConnFreeARM64Scalar
import Proofs.QuicConnFreeARM64Engine
import Proofs.QuicConnFreeSite

namespace Quic.ConnFree.ARM64

open Quic.Baseline Quic.ConnFree.Registered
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
   (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)),
   (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)),
   (.addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 19) 2032)),
   (.str .X64 (.gpr 0) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.bl (-38728)),
   (.ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 2192)),
   (.cbz .W64 false (.gpr 22) 60),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 2200)),
   (.addSubShift .W64 .ADD (.gpr 10) (.gpr 27) (.gpr 22) .LSL 0),
   (.addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 7),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 10) 0)),
   (.cbz .W64 false (.gpr 0) 20),
   (.str .X64 (.gpr 0) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.bl (-38772)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 22) .LSL 0),
   (.str .X64 (.gpr 0) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.bl (-38792)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 19) 328)),
   (.str .X64 (.gpr 0) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.bl (-38812)),
   (.addSubImm .W64 .ADD (.gpr 20) (.gpr 19) 344 false),
   (.moveWide .W64 .MOVZ (.gpr 21) 3 0),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 368)),
   (.str .X64 (.gpr 0) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.bl (-38840)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset (.gpr 20) 392)),
   (.str .X64 (.gpr 0) (.Offset .sp 112)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.bl (-38860)),
   (.str .X64 .xzr (.Offset (.gpr 20) 368)),
   (.str .X64 .xzr (.Offset (.gpr 20) 392)),
   (.addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 496 false),
   (.addSubImm .W64 .SUBS (.gpr 21) (.gpr 21) 1 false),
   (.bCond .NE (-56)),
   (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 2184)),
   (.addSubImm .W64 .ADDS .xzr (.gpr 20) 1 false),
   (.bCond .EQ 52),
   (.str .X64 (.gpr 20) (.Offset .sp 96)),
   (.addSubImm .W64 .ADD (.gpr 0) (.gpr 27) 928 false),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 96 false),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 104 false),
   (.bl (-37440)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)),
   (.addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 0) 24)),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 104 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 27) .LSL 0),
   (.bl 7256),
   (.b (-52)),
   (.str .X64 .xzr (.Offset (.gpr 19) 2032)),
   (.str .X64 .xzr (.Offset (.gpr 19) 2192)),
   (.str .X64 .xzr (.Offset (.gpr 19) 328)),
   (.str .W32 .xzr (.Offset (.gpr 19) 4)),
   (.moveWide .W64 .MOVZ (.gpr 0) 0 0),
   (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)),
   (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)),
   (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 128)),
   (.ret (.gpr 30))]

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

def instruction (i : Fin words.length) : Instr := instructions[i.val]'(by exact i.isLt)

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instruction i) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instruction i) := by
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
    {check : Part → State → Prop} (geo : Geometry prof p) (size : (p.code prof).size = 320)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (ok : check .wrapper s) (tail : Path engine prof p check es u t) :
    Path engine prof p check (observe p.entry i.val s :: es) s t := by
  have small : i.val < 80 := i.isLt
  refine .cons (part := .wrapper) (congrArg some pc) (geo.site .wrapper ?_) ⟨?_, ?_⟩ ok tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.ConnFree.ARM64
