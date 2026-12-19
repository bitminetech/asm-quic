import Proofs.QuicFrameStreamBudget
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Scope

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

open Quic.FrameStream.Registered (Small smallWidths nextTags nextPos)
set_option maxHeartbeats 6000000

theorem idRunLogSafe (e : Loaded load a) (src dst n : Nat) (hi : src+n ≤ a.b.stop)
    (hd : dst+n ≤ 2520) : Safe .linuxRV a.b (6*n) (idRunLog a.b src dst n) := by
  induction n with
  | zero => exact Safe.nil
  | succ i ih =>
    exact (((ih (by omega) (by omega)).append
      (idByteLogSafe e (src := src) (dst := dst) (i := i) (by omega) (by omega))).append
      (idTestLogSafe e)).mono (by omega)

theorem tokenRunLogSafe (e : Loaded load a) (src dst n : Nat) (hi : src+n ≤ a.b.stop)
    (hd : dst+n ≤ 2520) : Safe .linuxRV a.b (6*n) (tokenRunLog a.b src dst n) := by
  induction n with
  | zero => exact Safe.nil
  | succ i ih =>
    exact (((ih (by omega) (by omega)).append
      (tokenByteLogSafe e (src := src) (dst := dst) (i := i) (by omega) (by omega))).append
      (tokenTestLogSafe e)).mono (by omega)

theorem repeatLogSafe (e : Loaded load a) (i n : Nat) (room : i+n < a.b.stop) :
    Safe .linuxRV a.b (7*n) (repeatLog a.b i n) := by
  induction n with
  | zero => exact Safe.nil
  | succ n ih =>
    exact ((((ih (by omega)).append (moreTestLogSafe e)).append
      (tailReadLogSafe e (i := i+(n+1)) (by omega))).append (appendLogSafe e)).mono (by omega)

theorem fieldLogSafe (e : Loaded load a) (i w : Nat) (hw : w ≤ 8) :
    Safe .linuxRV a.b 104 (fieldLog a.b a.b.stop i w) := by
  unfold fieldLog
  by_cases past : a.b.stop ≤ i
  · rw [if_pos past]
    exact ((nonemptyLogSafe e).append (Safe.nil (n := 0))).mono (by decide)
  rw [if_neg past]
  have read := ((leadReadLogSafe e (i := i) (by omega)).append (widthLogSafe e)).append (roomLogSafe e)
  by_cases short : a.b.stop < i+w
  · rw [if_pos short]
    exact ((nonemptyLogSafe e).append (read.append (Safe.nil (n := 0)))).mono (by decide)
  rw [if_neg short]
  have full := ((leadLogSafe e).append (repeatLogSafe e i (w-1) (by omega))).append (moreTestLogSafe e)
  exact ((nonemptyLogSafe e).append (read.append full)).mono (by omega)

theorem roundLogSafe (e : Loaded load a) (i n bound : Nat) (hn : n ≤ 3)
    (rest : Nat → List Nat → List Event)
    (safe : ∀ j ts, Small ts → Safe .linuxRV a.b bound (rest j ts))
    (ts : List Nat) (ok : Small ts) :
    Safe .linuxRV a.b (120+bound) (roundLog a.b a.b.stop n rest i ts) := by
  unfold roundLog
  have start := fieldLogSafe e i _ ok.head
  split
  · exact (start.append (Safe.nil (n := 0))).mono (by omega)
  · exact (start.append (((saveLogSafe e hn).append (advanceLogSafe e)).append
      (safe _ _ (ok.next true)))).mono (by omega)

theorem fieldsLogSafe (e : Loaded load a) {tail : List Event} {n : Nat}
    (safe : Safe .linuxRV a.b n tail) (ts : List Nat) (ok : Small ts) :
    Safe .linuxRV a.b (240+n) (fieldsLog a.b a.b.args tail ts) := by
  have prior : ∀ i ws, Small ws → Safe .linuxRV a.b (120+n) (priorLog a.b a.b.args tail i ws) :=
    fun i ws small => roundLogSafe e i 2 n (by decide) (fun _ _ => tail) (fun _ _ _ => safe) ws small
  exact (roundLogSafe e a.b.first 1 _ (by decide) _ prior ts ok).mono (by omega)

end Quic.FrameNewCid.RISCV64
