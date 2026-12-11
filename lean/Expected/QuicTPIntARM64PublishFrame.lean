import Expected.QuicTPIntARM64PublishLoop
import Expected.QuicTPIntARM64StageFrame

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def PublishFrameExpected : Prop :=
  ∀ (src dst : Word) (wide : Bool) (n : Nat) (m : Memory), n ≤ 24 →
    (∀ i, i < n → ¬ InSpan (copyAt src i) dst n) →
    (∀ i, i < n →
      (publicationMemory src dst wide n m).read8 (copyAt dst i) =
        m.read8 (copyAt src i)) ∧
    (∀ a, ¬ InSpan a dst n → (publicationMemory src dst wide n m).cells a = m.cells a)

end Quic.TPInt.ARM64
