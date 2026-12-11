import Models.QuicCrxTouchesARM64

namespace Quic.CrxTouches.ARM64

open Arm64

theorem decode_image : words.map decode = instructions.map some := by decide +kernel

theorem fetch_instruction {base : Word} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (atSite base i.val) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have site := congrArg (fun list : List (Option Instr) => list[i.val]?) decode_image
    dsimp only at site
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at site
    exact Option.some.inj site
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [atSite, Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem stepAt {base : Word} {s : State} (loaded : HasImage base s.mem)
    (running : s.status = .Running) (i : Fin words.length) (pc : s.pc = atSite base i.val) :
    Step (program base) s
      ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

end Quic.CrxTouches.ARM64
