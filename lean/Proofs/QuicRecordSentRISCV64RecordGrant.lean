import Proofs.QuicRecordSentRISCV64Ready
import Proofs.QuicRecordSentRecordLink

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subinside)


open Quic.RISCV64.WordRAM

theorem read_word (a : Invocation) (s : RAMMachine) (v : Address) (fit : v.toNat + 8 ≤ 2^64) :
    mappedBytes (mapping a s) v 8 = wordAt (bytes a s) v := by
  unfold wordAt
  rw [← mapped_readLE a s v 8 fit]
  simp

def ringState (a : Invocation) (s : RAMMachine) : Quic.RecordAt.RISCV64.CallState :=
  let x := lookupInput a.x
  ⟨s,a.b.record,a.b.conn a.x,a.b.conn a.x + 2216,a.b.locator .linuxRV,
    x.ringBase,x.head,x.capacity,x.index,a.physical (a.b.locator .linuxRV),a.b.entry + 56⟩

theorem recordWords (e : Loaded load a) (h : RecordReady a s) :
    mappedBytes (mapping a s) (a.b.conn a.x + 2192) 8 = (lookupInput a.x).ringBase ∧
    mappedBytes (mapping a s) (a.b.conn a.x + 2200) 8 = (lookupInput a.x).capacity ∧
    mappedBytes (mapping a s) (a.b.conn a.x + 2208) 8 = (lookupInput a.x).head ∧
    mappedBytes (mapping a s) (a.b.conn a.x + 2216) 8 = (lookupInput a.x).index := by

  have g := e.geometry
  obtain ⟨b,c,d,i⟩ := e.input.ringWords g h.held.view
  rw [read_word a s (a.b.conn a.x + 2192)
    ((e.input.connField g (d := 2192) (by decide) (by decide)).fit g),b]
  rw [read_word a s (a.b.conn a.x + 2200)
    ((e.input.connField g (d := 2200) (by decide) (by decide)).fit g),c]
  rw [read_word a s (a.b.conn a.x + 2208)
    ((e.input.connField g (d := 2208) (by decide) (by decide)).fit g),d]
  rw [read_word a s (a.b.conn a.x + 2216)
    ((e.input.connField g (d := 2216) (by decide) (by decide)).fit g),i]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Quic.RecordSent.RISCV64
