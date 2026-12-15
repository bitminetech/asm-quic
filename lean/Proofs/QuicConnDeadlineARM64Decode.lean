import Models.QuicConnDeadlineARM64

namespace Quic.ConnDeadline.ARM64

open Arm64
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem offsets_cover_image :
    Linked.offsets .linuxArm = (List.range words.length).map (4 * ·) ∧
    4 * words.length = (Linked.image .linuxArm).length := by
  decide +kernel

theorem decodes_lexical_image : (words.map decode).all Option.isSome = true := by
  decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin words.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      decode words[i.val] := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word]
  rfl

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem allDecode : ∀ i : Fin words.length, decode words[i.val] = some (instruction i.val) := by
  decide +kernel

theorem fetchAt {base : BitVec 64} {m : Memory} (loaded : HasImage base m) (i : Fin words.length) :
    (program base).fetchMem m (address base i.val) = some (instruction i.val) :=
  (fetch_instruction loaded i).trans (allDecode i)

theorem bodyBytes : (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = (Linked.image .linuxArm) := by
  decide +kernel

end Quic.ConnDeadline.ARM64
