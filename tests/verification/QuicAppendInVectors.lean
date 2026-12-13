import Reference.QuicAppendIn
import tests.verification.QuicTlsAppendReferenceVectors

open Quic.AppendIn EthLib.Networking.Quic.Tls

private def append (used : Nat) (buffer : List UInt8) (message : ByteArray) :=
  let bytes := message.data.toList
  reference used buffer (bytes.take headerSize) (bytes.drop headerSize)

private def appendWindow (used : Nat) (buffer : List UInt8) (window : ByteArray)
    (offset count : Nat) :=
  append used buffer ((window.data.toList.drop offset).take count).toByteArray

private def incomingVectors : IO Unit := do
  let cap := Quic.TlsAppend.capacity
  let pad := List.replicate cap (0xa5 : UInt8)
  let helloBytes := clientHello.data.toList
  let stored := append 0 pad clientHello
  check (stored == (0, clientHello.size, helloBytes ++ pad.drop clientHello.size))
    "ordinary append includes header and body verbatim"
  let .ok original := Transcript.append {} clientHello
    | throw (IO.userError "ClientHello does not decode")
  check (decide (⟨(stored.2.2.take stored.2.1).toByteArray, false⟩ = original))
    "ordinary append agrees with ETHLIB"
  let .ok retried := original.append retry
    | throw (IO.userError "HelloRetryRequest does not decode")
  check (decide (messageHash original.bytes = synthetic)) "independent synthetic prefix"
  let prepared := synthetic.data.toList ++ pad.drop synthetic.size
  let stored := append synthetic.size prepared retry
  check (decide (⟨(stored.2.2.take stored.2.1).toByteArray, true⟩ = retried))
    "retry append retains caller's synthetic prefix and agrees with ETHLIB"
  let header := [0x14, 0, 0, 0].toByteArray
  check (append (cap - 4) pad header == (0, cap, pad.take (cap - 4) ++ header.data.toList))
    "header-only capacity probe fills the buffer"
  check (append (cap - 3) pad header == (1, cap - 3, pad))
    "overflow by one preserves all storage"
  check (append (cap + 1) pad header == (1, cap + 1, pad)) "invalid old count rolls back"
  check (append (2^64 - 1) pad header == (1, 2^64 - 1, pad)) "largest old count rolls back"
  let offset := 63
  let padBefore := List.replicate offset (0xf1 : UInt8)
  let padAfter := List.replicate 16 (0xa8 : UInt8)
  let window (bytes : ByteArray) := (padBefore ++ bytes.data.toList ++ padAfter).toByteArray
  check (appendWindow 0 pad (window clientHello) offset clientHello.size ==
    append 0 pad clientHello) "aligned source with offset excludes both surrounding regions"
  check (appendWindow synthetic.size prepared (window retry) offset retry.size ==
    append synthetic.size prepared retry) "aligned retry borrows the complete offset message"
  check (appendWindow (cap - 4) pad (window header) offset header.size ==
    (0, cap, pad.take (cap - 4) ++ header.data.toList)) "offset header can fill the transcript"
  check (appendWindow (cap - 3) pad (window header) offset header.size ==
    (1, cap - 3, pad)) "offset message rolls back on overflow"
  IO.println "PASS incoming TLS append framing, offsets, capacity, rollback and ETHLIB reference vectors"

#eval incomingVectors
