import Models.QuicRangesRemoveARM64

namespace Quic.RangesRemove.ARM64
open Arm64

theorem decode_image : words.map decode = instructions.map some := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (i : Fin words.length)
    (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s
      ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i


end Quic.RangesRemove.ARM64
