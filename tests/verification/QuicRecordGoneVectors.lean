import Reference.QuicRecordGone

open Quic.RecordGone

set_option maxRecDepth 4000

private def connection := 1536
private def record := 4096

private def retireInput (acked : Nat) : Bytes :=
  putWord (putWord (putWord (fun _ => 0) 0 connection) 8 record) 16 acked

private def entryState (packedInfo inFlight eliciting : Nat) : Bytes :=
  putWord (putWord (putWord (fun _ => 0) (record + 16) packedInfo)
    (connection + 2224) inFlight) (connection + 1824) eliciting

-- Application-space ACK of a 1200-byte packet. The ACK-batch bit survives.
example :
    let s := entryState 0x000f0204b0 1500 7
    let (result, status) := retire (fun b _ => b) s (retireInput 1)
    (readLE result (record + 16) 8, readLE result (connection + 2224) 8,
      readLE result (connection + 1824) 8, status) = (0x000e0204b0, 300, 6, 0) := by
  decide +kernel

-- A loss whose flight and eliciting counters would underflow.
example :
    let s := entryState 0x00070204b0 17 0
    let (result, status) := retire (fun b _ => b) s (retireInput 0)
    (readLE result (record + 16) 8, readLE result (connection + 2224) 8,
      readLE result (connection + 1824) 8, status) = (0x00060204b0, 0, 0, 0) := by
  decide +kernel

-- An ACK-only, non-eliciting packet leaves both counters alone.
example :
    let s := entryState 0x0001020020 1500 7
    let (result, status) := retire (fun b _ => b) s (retireInput 1)
    (readLE result (record + 16) 8, readLE result (connection + 2224) 8,
      readLE result (connection + 1824) 8, status) = (0x0000020020, 1500, 7, 0) := by
  decide +kernel

-- The six references in a lost packet are visited in record order.
example :
    frameCalls (entryState 0x06070204b0 1500 7) (request (retireInput 0)) =
      [⟨1536, 2, 4120, false⟩, ⟨1536, 2, 4136, false⟩, ⟨1536, 2, 4152, false⟩,
       ⟨1536, 2, 4168, false⟩, ⟨1536, 2, 4184, false⟩, ⟨1536, 2, 4200, false⟩] := by
  decide +kernel

-- The frame handler observes the already retired record and updated counters.
example :
    let s := entryState 0x01070204b0 1500 7
    let (result, _) := retire
      (fun bytes call =>
        if call.acknowledged ∧ readLE bytes (record + 16) 8 = 0x01060204b0 ∧
          readLE bytes (connection + 2224) 8 = 300 ∧ readLE bytes (connection + 1824) 8 = 6
        then putWord bytes 80 call.reference else bytes)
      s (retireInput 1)
    readLE result 80 8 = 4120 := by
  decide +kernel
