import Models.QuicLookupARM64

namespace Quic.Lookup.ARM64

open Arm64
open Quic.Slot (TableKind)
variable (k : TableKind)

theorem offsets_cover_image :
    Linked.offsets .linuxArm k = (List.range (words k).length).map (4 * ·) ∧
    4 * (words k).length = (Linked.image .linuxArm k).length := by
  cases k <;> decide +kernel

theorem decodes_lexical_image : ((words k).map decode).all Option.isSome = true := by
  cases k <;> decide +kernel

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage k base memory) (i : Fin (words k).length) :
    (program k base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      decode (words k)[i.val] := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word]
  rfl

set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

theorem allDecode : ∀ i : Fin (words k).length, decode (words k)[i.val] = some (instruction k i.val) := by
  cases k <;> decide +kernel

theorem fetchAt {base : BitVec 64} {m : Memory} (loaded : HasImage k base m) (i : Fin (words k).length) :
    (program k base).fetchMem m (address base i.val) = some (instruction k i.val) :=
  (fetch_instruction k loaded i).trans (allDecode k i)

theorem bodyBytes : ((words k).flatMap Program.wordToBytesLE).map UInt8.ofBitVec = (Linked.image .linuxArm k) := by
  cases k <;> decide +kernel

end Quic.Lookup.ARM64
