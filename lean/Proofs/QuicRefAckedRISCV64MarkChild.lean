import Proofs.QuicStreamResetAckedRVBaseline
import Proofs.QuicRefAckedRISCV64MarkEntry
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {es : List StreamResetAcked.Registered.TraceEvent}

theorem MarkRun.raw (h : MarkRun a l s es t) : markRaw s t := by
  obtain ⟨_,_,_,_,go⟩ := h
  exact go.2.1

theorem markRaw_unique {u : RAMMachine} (left : markRaw s t) (right : markRaw s u) :
    t = u := by
  unfold markRaw at left right
  cases left.symm.trans right
  rfl

theorem MarkStart.total (h : MarkStart a s) (e : Loaded l a) (u : FindEnv a d) (z : MarkEnv a d)
    (f : FlagSlot (buffers a) (answer a)) :
    ∃ es t, MarkRun a (d.load .reset) s es t := by
  obtain ⟨c,call,map,_,entry⟩ := h.admit e u z f
  obtain ⟨t,run⟩ := StreamResetAcked.RISCV64.linux_equal.terminationAndBounds.1
    (d.load .reset) (markState c s) entry
  exact ⟨_,t.machine,c,call,map,entry,rfl,run.2⟩

end Quic.RefAcked.RISCV64
