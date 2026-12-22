import Expected.QuicFinishedMacARM64Outcome
import Expected.QuicStreamAdvanceARM64Memory

namespace Quic.FinishedMac.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64

def RunTo (os : OS) (base delta : Address) (s out : State) (log : Trace) : Prop :=
  ∃ a b c d f g h i,
    Path (win os) base s log.initial a ∧ log.initial.length = 35 ∧
    Quic.ExpandLabel.ARM64.Entry os (expandPC base) a ∧
    Quic.ExpandLabel.ARM64.RunTo os (expandPC base) a b log.expand ∧
    Path (win os) base b log.setup c ∧ log.setup.length = 2 ∧
    Native.Entry (hashPC base) delta c ∧ Native.countAt c = count s ∧
    Quic.MessageHash.ARM64.RunTo (hashPC base) delta c d log.beforeHash log.sha log.afterHash ∧
    Path (win os) base d log.transfer f ∧ log.transfer.length = 11 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.copy f g ∧ log.copy.length = 30 ∧
    Path (win os) base g log.prepare h ∧ log.prepare.length = 9 ∧
    Quic.HkdfExtract.ARM64.Run (hmacPC (win os) base) h log.hmac i ∧ log.hmac.length ≤ 21741 ∧
    Path (win os) base i log.final out ∧ log.final.length = 8 ∧ Exit base s out ∧
      Quic.StreamAdvance.ARM64.MemoryFrame (fun _ => True) s.mem out.mem ∧
      (∀ p, free s p → out.mem.cells p = s.mem.cells p)

end Quic.FinishedMac.ARM64
