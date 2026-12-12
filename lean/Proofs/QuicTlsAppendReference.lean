import Expected.QuicTlsAppendReference

namespace Quic.TlsAppend

open EthLib.Networking.Quic.Tls

theorem ethLibAgrees : EthLibAgrees := by
  intro original encoded prior retried h
  obtain ⟨message, decoded, h⟩ := h
  cases retry : message.isRetry
  · simp only [retry, Bool.false_eq_true, if_false] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Transcript.append, decoded, retry, appendBytes, bind, Except.bind, pure, Except.pure]
  · simp only [retry, if_true] at h
    obtain ⟨first, hello, rfl, rfl⟩ := h
    simp [Transcript.append, decoded, retry, appendBytes, bind, Except.bind, pure, Except.pure,
      EthLib.Base.ensure, first, hello]

end Quic.TlsAppend

namespace Quic.TlsAppend

open EthLib.Networking.Quic.Tls

theorem storedAgrees : StoredAgrees := by
  intro original encoded retried used buffer room header valid
  have upstream := ethLibAgrees original encoded _ retried valid
  have len : (buffer.take used ++ encoded.data.toList).length = used + encoded.size := by
    simp only [List.length_append, List.length_take, Nat.min_eq_left header,
      Array.length_toList, ByteArray.size]
  unfold reference
  rw [if_pos room]
  change original.append encoded =
    .ok ⟨((buffer.take used ++ encoded.data.toList ++ buffer.drop (used + encoded.size)).take
      (used + encoded.size)).toByteArray, retried⟩
  rw [← len, List.take_left]
  rw [List.toByteArray_append]
  have same : encoded.data.toList.toByteArray = encoded := by
    apply ByteArray.ext
    simp only [List.data_toByteArray, Array.toArray_toList]
  rw [same]
  exact upstream

end Quic.TlsAppend
