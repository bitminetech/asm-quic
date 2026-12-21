import Expected.QuicOnAckRecordCall
import Expected.QuicOnAckARM64RecordImage

namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

def recordChildren {os : OS} (a : Invocation os) (rest : Children Arm64.State) :=
  withRecord rest (recordRaw a.b) fun s t es =>
    ∃ i : Site os.profile, (callSite i).kind = .recordAt ∧
      let d := recordLoad (a.calls i)
      let machine := RecordAt.ARM64.registered (recordOS os)
      machine.admitted d s ∧ machine.fetched d s es t ∧
        RecordAt.Registered.Footprint (recordOS os).profile (machine.publicKey d s)

end Quic.OnAck.ARM64
