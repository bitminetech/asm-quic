import Expected.QuicSlotARM64Fetch
import Proofs.QuicSlotARM64
import Proofs.QuicRd8ARM64

namespace Quic.Slot.ARM64

open Arm64
open Quic.Rd8.ARM64 (stableCell stableAll)

set_option maxHeartbeats 4000000

theorem decodeAt (i : Fin words.length) : Arm64.decode words[i.val] = some (instructionsAt i) := by
  have atIndex := congrArg (fun l : List (Option Instr) => l[i.val]?) code_decodes.1
  have bound : i.val < instructions.length := i.isLt
  simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem bound, Option.map_some, Option.some.injEq] at atIndex
  simpa [instructionsAt, List.getElem?_eq_getElem bound] using atIndex

theorem fetch_lift : LiftExpected := by
  intro base s sites h
  induction sites generalizing s with
  | nil => exact .done _
  | cons i rest ih =>
    obtain ⟨running, pc, loaded, remaining⟩ := h
    obtain ⟨aligned, executable, word⟩ := loaded i
    have atInstruction : (program base).fetchMem s.mem s.pc = some (instructionsAt i) := by
      rw [pc]
      simp only [program, Program.fetchMem, aligned, executable, word, decodeAt, Bool.not_true]
      rfl
    exact .next running atInstruction (ih _ remaining)

theorem write_preserves_image : PreservedImageExpected := by
  intro base m output value loaded apart i
  obtain ⟨align, executable, word⟩ := loaded i
  let a := base + BitVec.ofNat 64 (4 * i.val)
  have cells (j : Nat) (hj : j < 4) :
      (m.write64 output value).cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j) := by
    apply stableCell
    intro k hk
    unfold a
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have h : i.val < 19 := i.isLt
    exact apart (4 * i.val + j) k (by omega) hk
  have ⟨perm, _⟩ := stableAll a 4 cells
  change a.toNat % 4 = 0 ∧ (m.write64 output value).canExec a 4 = true ∧
    (m.write64 output value).read32 a = _
  refine ⟨align, ?_, ?_⟩
  · simpa only [Memory.canExec, perm] using executable
  · change m.read32 a = _ at word
    rw [← word]
    simp only [Memory.read32, Memory.read8, cells 0 (by decide), cells 1 (by decide),
      cells 2 (by decide), cells 3 (by decide)]

end Quic.Slot.ARM64
