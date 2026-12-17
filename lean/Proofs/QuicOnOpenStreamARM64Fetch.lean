import Proofs.QuicOnOpenStreamARM64Scalar
import Proofs.QuicOnOpenStreamARM64Engine
import Proofs.QuicOnOpenStreamSite

namespace Quic.OnOpenStream.ARM64

open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)

set_option maxHeartbeats 9000000
set_option maxRecDepth 32000

open Arm64

def instructions : List Instr :=
  [(.stp .W64 (.gpr 29) (.gpr 30) (.PreIndex .sp (-144))),
   (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false),
   (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.logicalShift .W64 .ORR (.gpr 23) .xzr (.gpr 0) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 20) .xzr (.gpr 1) .LSL 0),
   (.logicalShift .W64 .ORR (.gpr 21) .xzr (.gpr 2) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) (.gpr 0) 16 false),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 64 false),
   (.bl (-45772)),
   (.ldr .W64 .X64 false (.gpr 0) (.Offset .sp 64)),
   (.cbz .W64 false (.gpr 0) 68),
   (.addSubShift .W64 .ADD (.gpr 19) (.gpr 20) (.gpr 0) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8)),
   (.addSubImm .W64 .SUBS .xzr (.gpr 9) 2 false),
   (.bCond .NE 52),
   (.moveWide .W64 .MOVN (.gpr 9) 0 0),
   (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 23) 24)),
   (.str .X64 (.gpr 9) (.Offset .sp 72)),
   (.str .X64 (.gpr 10) (.Offset .sp 80)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false),
   (.bl (-864)),
   (.cbz .W64 true (.gpr 0) 20),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 20) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 64 false),
   (.bl (-240)),
   (.b 60),
   (.moveWide .W64 .MOVZ (.gpr 0) 6 0),
   (.addSubImm .W64 .ADD (.gpr 1) .sp 112 false),
   (.moveWide .W64 .MOVZ (.gpr 9) 40 0),
   (.stp .W64 (.gpr 0) (.gpr 9) (.Offset (.gpr 1) 0)),
   (.logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0),
   (.addSubImm .W64 .ADD (.gpr 2) .sp 128 false),
   (.bl (-46144)),
   (.cbz .W64 true (.gpr 0) 28),
   (.ldr .W64 .X64 false (.gpr 9) (.Offset .sp 128)),
   (.addSubShift .W64 .ADD (.gpr 9) (.gpr 21) (.gpr 9) .LSL 0),
   (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 23) 16)),
   (.str .X64 (.gpr 10) (.Offset (.gpr 9) 24)),
   (.ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 23) 24)),
   (.str .X64 (.gpr 10) (.Offset (.gpr 9) 32)),
   (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)),
   (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)),
   (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)),
   (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 144)),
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
    (geo : Geometry prof p) (size : (p.code prof).size = 196)
    (i : Fin words.length) (loaded : HasImage p.entry s.mem) (running : s.status = .Running)
    (pc : s.pc = p.entry + BitVec.ofNat 64 (4 * i.val))
    (eval : (program p.entry).evalInst (instruction i) s = u)
    (tail : Path engine prof p es u t) :
    Path engine prof p (observe p.entry i.val s :: es) s t := by
  have small : i.val < 49 := i.isLt
  refine .cons (congrArg some pc) (geo.site ?_) ⟨?_, ?_⟩ tail
  · change 4 * i.val < (p.code prof).size
    omega
  · rw [← eval]
    apply Step.exec running
    rw [pc]
    exact fetch_instruction loaded i
  · change observe p.entry i.val s = observe p.entry ((s.pc - p.entry).toNat / 4) s
    rw [pc, site_offset (by omega), Nat.mul_div_cancel_left _ (by decide)]

end Quic.OnOpenStream.ARM64
