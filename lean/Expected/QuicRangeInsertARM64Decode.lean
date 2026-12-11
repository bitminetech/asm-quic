import Models.QuicRangeInsertARM64

namespace Quic.RangeInsert.ARM64
open Arm64

def DecodeExpected : Prop := words.map decode = instructions.map some

def FetchExpected : Prop :=
  ∀ (base : Word) (memory : Memory), HasImage base memory → ∀ i : Fin words.length,
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt))

end Quic.RangeInsert.ARM64
