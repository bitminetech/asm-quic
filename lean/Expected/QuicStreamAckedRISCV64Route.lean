import Expected.QuicStreamAckedRISCV64Insert
import Expected.QuicStreamAckedPart


noncomputable section

namespace Quic.StreamAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered


/-- A segment ending at the first call to stream advancement can visit
    either or both range-insertion sites. Each visit carries its invocation. -/
inductive Route {l : Load .linuxRV} (a : Invocation) (d : Children l) :
    List Part → RAMMachine → RAMMachine → Prop where
  | straight {es s t}
      (run : Steps (buffers a).entry es s t)
      (scope : ∀ ev ∈ es, allowed .linuxRV (buffers a) ev) :
      Route a d (localLog es) s t
  | child {es s t} (b : Bool)
      (run : InsertRun insertModel (d.load (addSite b)) (insertCall a s) es t) :
      Route a d (es.map Part.range) s t
  | append {s u t xs ys} (left : Route a d xs s u) (right : Route a d ys u t) :
      Route a d (xs ++ ys) s t

end Quic.StreamAcked.RISCV64
