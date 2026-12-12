import Reference.QuicAppendIn
import Proofs.QuicTlsAppendReference

namespace Quic.AppendIn

theorem ethLibAgrees : EthLibAgrees := by
  intro original header body retried used buffer _ fits old valid
  let message := encoded header body
  have size : message.toByteArray.size = message.length := by
    simp [ByteArray.size, List.data_toByteArray]
  have bytes : message.toByteArray.data.toList = message := by
    simp [List.data_toByteArray]
  have agreement := Quic.TlsAppend.storedAgrees original message.toByteArray retried used buffer
    (size.symm ▸ fits) old valid
  simpa only [reference, ← show message = encoded header body from rfl, size, bytes] using agreement

end Quic.AppendIn
