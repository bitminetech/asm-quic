import Expected.QuicRecvPNContract

namespace Quic.RecvPN.ReferenceVectors

private def full : List Range := (List.range 12).map fun i => ⟨48 - 4*i, 48 - 4*i⟩

/-- Representative pure outcomes, including both sides of the retention boundary. -/
theorem outcomes :
    receive 0 [] 0 = .recorded false [⟨0,0⟩] ∧
    receive 2 [⟨19,22⟩,⟨14,17⟩] 18 = .recorded false [⟨14,22⟩] ∧
    receive 2 [⟨19,22⟩,⟨14,17⟩] 20 = .recorded true [⟨19,22⟩,⟨14,17⟩] ∧
    receive 1 [⟨19,22⟩] 18 = .recorded false [⟨18,22⟩] ∧
    receive 1 [⟨19,22⟩] 23 = .recorded false [⟨19,23⟩] ∧
    receive 1 [⟨19,22⟩] 15 = .recorded false [⟨19,22⟩,⟨15,15⟩] ∧
    receive 12 full 0 = .recorded false full ∧
    receive 12 full 52 = .recorded false (⟨52,52⟩ :: full.take 11) ∧
    receive 13 [⟨19,22⟩] 20 = .invalid := by decide +kernel

private def initial (a : Nat) : UInt8 :=
  if 72 ≤ a ∧ a < 80 then byteOf 2 (a - 72)
  else if 80 ≤ a ∧ a < 88 then byteOf 19 (a - 80)
  else if 88 ≤ a ∧ a < 96 then byteOf 22 (a - 88)
  else if 96 ≤ a ∧ a < 104 then byteOf 14 (a - 96)
  else if 104 ≤ a ∧ a < 112 then byteOf 17 (a - 104)
  else if 512 ≤ a ∧ a < 520 then byteOf 18 (a - 512)
  else 0xa5

/-- Bridging coalesces the active range, clears the seen word, and preserves the
vacated range and neighboring bytes. Invalid-count rollback preserves the word. -/
theorem byteResults :
    result initial 0 512 = .recorded false [⟨14,22⟩] ∧
    readWord (memoryAfter initial 0 520 (result initial 0 512)) 72 = 1 ∧
    decode (memoryAfter initial 0 520 (result initial 0 512)) 0 2 = [⟨14,22⟩,⟨14,17⟩] ∧
    readWord (memoryAfter initial 0 520 (result initial 0 512)) 520 = 0 ∧
    memoryAfter initial 0 520 (result initial 0 512) 528 = 0xa5 ∧
    readWord (memoryAfter initial 0 520 .invalid) 520 = readWord initial 520 := by decide +kernel

end Quic.RecvPN.ReferenceVectors
