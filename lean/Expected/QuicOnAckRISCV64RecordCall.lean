import Expected.QuicOnAckRecordCall
import Expected.QuicOnAckRISCV64RecordImage

noncomputable section
namespace Quic.OnAck.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.TPRead.Registered (readsImage)

def recordChildren (a : Invocation) (rest : Children RAMMachine) :=
  withRecord rest recordRaw fun s t es =>
    ∃ i : Site .linuxRV, (callSite i).kind = .recordAt ∧
      ∃ c : RecordAt.RISCV64.Context, c.p.entry = s ∧ c.mapping = mapping a s ∧
        c.p.physical = a.physical (a.b.fp .linuxRV + 168) ∧
        RecordAt.RISCV64.LoadedEntry (a.calls i) ⟨c,s⟩ ∧
        RecordAt.RISCV64.registered.fetched (a.calls i) ⟨c,s⟩ es ⟨c,t⟩ ∧
        RecordAt.Registered.Footprint .linuxRV (RecordAt.RISCV64.registered.publicKey (a.calls i) ⟨c,s⟩)

end Quic.OnAck.RISCV64
