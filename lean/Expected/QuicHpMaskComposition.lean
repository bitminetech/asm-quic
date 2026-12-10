import Expected.QuicHpMaskCallee

namespace Quic.HpMask

/-- Conditional bridge from the CTR execution projection to the AES header mask.
The wrapper must supply the original sample as the counter and a zero input
block, and copy the CTR payload to the output on the returned zero status. -/
def CtrMaskExpected : Prop :=
  ∀ profile slide code exec entry observation exit key sample,
    CtrGuarantee profile slide code exec →
    CtrReady profile slide entry → exec entry observation exit →
    readBlock entry.read entry.call.key.address = key →
    readBlock entry.read entry.call.counter.address = sample →
    readBlock entry.read (entry.call.input.address + 24) = Vector.replicate 16 0 →
    exit.status = 0 ∧
    readBlock exit.read (entry.call.output.address + 24) = block key sample

end Quic.HpMask
