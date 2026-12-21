import Expected.QuicOnAckRecordCall
import Expected.QuicOnAckX86RecordImage

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

def recordChildren {os : OS} (a : Invocation os) (rest : Children Cpu) :=
  withRecord rest (recordRaw a.b) fun s t es =>
    ∃ i : Site os.profile, (callSite i).kind = .recordAt ∧
      let d := recordLoad (a.calls i)
      let machine := RecordAt.X86_64.registered (recordOS os)
      machine.admitted d s ∧ machine.fetched d s es t ∧
        RecordAt.Registered.Footprint (recordOS os).profile (machine.publicKey d s)

end Quic.OnAck.X86_64
