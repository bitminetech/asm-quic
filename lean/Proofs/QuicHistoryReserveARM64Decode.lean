import Proofs.QuicHistoryReserveARM64Fetch

namespace Quic.HistoryReserve.ARM64
open Arm64
set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

theorem allDecode : ∀ i : Fin words.length, decode words[i.val] = some (instruction i.val) := by
  decide +kernel

theorem fetchAt {base : BitVec 64} {m : Memory} (loaded : HasImage base m) (i : Fin words.length) :
    (program base).fetchMem m (address base i.val) = some (instruction i.val) :=
  (fetch_instruction loaded i).trans (allDecode i)

theorem bodyBytes : (words.flatMap Program.wordToBytesLE).map UInt8.ofBitVec = Linked.armBytes := by
  decide +kernel

end Quic.HistoryReserve.ARM64
