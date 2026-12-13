import Init.Data.ByteArray.Lemmas
import Expected.QuicCertMessageReference

namespace Quic.CertMessage

open EthLib EthLib.Networking.Quic.Tls

theorem u24_agrees (n : Nat) (h : n < 65536) :
    (Base.ByteOrder.toBE 3 n).toList = u24 n := by
  simp [Base.ByteOrder.toBE, Base.ByteOrder.toBE.go, u24,
    Nat.div_eq_of_lt (show n / 256 < 256 by omega)]

private theorem blob (n : Nat) (data : List UInt8) (hmin : n ≤ data.length)
    (hmax : data.length < 65536) :
    Wire.encodeBlob 3 n (2 ^ 24 - 1) data = .ok (u24 data.length ++ data) := by
  simp [Wire.encodeBlob, hmin, show data.length ≤ (2 ^ 24 - 1) by omega,
    show data.length < 256 ^ 3 by omega, u24_agrees _ hmax]

@[simp] theorem header_length (n : Nat) : (header n).length = 11 := by
  simp [header, u24]

theorem wireAgrees : WireAgrees := by
  intro cert positive bounded
  change encodeList 32 (.certificate ⟨ByteArray.empty, [⟨cert.toByteArray, []⟩]⟩)
    = .ok (encoded cert)
  have bound : cert.length ≤ 512 := bounded
  have ext : encodeExtensions 0 [] = .ok [0, 0] := by rfl
  have certBlob := blob 1 cert (by omega) (by omega)
  have entry : encodeCertificateEntry ⟨cert.toByteArray, []⟩ =
    .ok (u24 cert.length ++ cert ++ [0, 0]) := by
    unfold encodeCertificateEntry
    simp only [List.data_toByteArray, List.toList_toArray]
    rw [certBlob, ext]
    rfl
  have chainBlob := blob 0 (u24 cert.length ++ cert ++ [0, 0]) (by omega)
    (by simp [u24]; omega)
  have chain : encodeBody 32 (.certificate ⟨ByteArray.empty, [⟨cert.toByteArray, []⟩]⟩) =
      .ok ([0] ++ u24 (cert.length + 5) ++ u24 cert.length ++ cert ++ [0, 0]) := by
    simp only [encodeBody]
    rw [show Wire.encodeBlob 1 0 255 ByteArray.empty.data.toList = .ok [0] by rfl]
    have entries : Wire.encodeEntries encodeCertificateEntry [⟨cert.toByteArray, []⟩] =
        .ok (u24 cert.length ++ cert ++ [0, 0]) := by
      simp only [Wire.encodeEntries, entry]
      change Except.ok ((u24 cert.length ++ cert ++ [0, 0]) ++ []) = _
      rw [List.append_nil]
    unfold Wire.encodeItems
    rw [entries]
    change (do
      let bytes ← Wire.encodeBlob 3 0 (2 ^ 24 - 1) (u24 cert.length ++ cert ++ [0, 0])
      return [0] ++ bytes) = _
    rw [chainBlob]
    have sz : (u24 cert.length ++ cert ++ [0, 0]).length = cert.length + 5 := by
      simp [u24]
    rw [sz]
    simp [List.append_assoc]
    rfl
  have bodyBlob := blob 0 ([0] ++ u24 (cert.length + 5) ++ u24 cert.length ++ cert ++ [0, 0])
    (by omega) (by simp [u24]; omega)
  unfold encodeList
  rw [chain]
  change (do return (11 : UInt8) :: (← Wire.encodeBlob 3 0 (2 ^ 24 - 1)
    ([0] ++ u24 (cert.length + 5) ++ u24 cert.length ++ cert ++ [0, 0]))) = _
  rw [bodyBlob]
  have sz : ([(0 : UInt8)] ++ u24 (cert.length + 5) ++ u24 cert.length ++ cert ++ [0, 0]).length =
      cert.length + 9 := by
    simp [u24]
  rw [sz]
  simp [encoded, header, List.append_assoc]
  rfl

end Quic.CertMessage
