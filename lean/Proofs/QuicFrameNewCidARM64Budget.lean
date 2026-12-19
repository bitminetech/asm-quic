import Proofs.QuicFrameStreamBudget
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Scope

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

open Quic.FrameStream.Registered (Small smallWidths nextTags nextPos)
set_option maxHeartbeats 6000000

theorem idRunLogSafe (e : Loaded load a) (src dst n : Nat) (hi : src+n ≤ a.b.stop)
    (hd : dst+n ≤ 2520) : Safe os.profile a.b (5*n) (idRunLog a.b src dst n) := by
  induction n with
  | zero => exact Safe.nil
  | succ i ih =>
    exact (((ih (by omega) (by omega)).append
      (idByteLogSafe e (src := src) (dst := dst) (i := i) (by omega) (by omega))).append
      (idTestLogSafe e)).mono (by omega)

theorem tokenRunLogSafe (e : Loaded load a) (src dst n : Nat) (hi : src+n ≤ a.b.stop)
    (hd : dst+n ≤ 2520) : Safe os.profile a.b (5*n) (tokenRunLog a.b src dst n) := by
  induction n with
  | zero => exact Safe.nil
  | succ i ih =>
    exact (((ih (by omega) (by omega)).append
      (tokenByteLogSafe e (src := src) (dst := dst) (i := i) (by omega) (by omega))).append
      (tokenTestLogSafe e)).mono (by omega)

theorem repeatLogSafe (e : Loaded load a) (i n : Nat) (room : i+n < a.b.stop) :
    Safe os.profile a.b (6*n) (repeatLog a.b i n) := by
  induction n with
  | zero => exact Safe.nil
  | succ n ih =>
    exact ((((ih (by omega)).append (moreTestLogSafe e)).append
      (tailReadLogSafe e (i := i+(n+1)) (by omega))).append (appendLogSafe e)).mono (by omega)

theorem fieldLogSafe (e : Loaded load a) (i w : Nat) (hw : w ≤ 8) :
    Safe os.profile a.b 104 (fieldLog a.b a.b.stop i w) := by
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
    (safe : ∀ j ts, Small ts → Safe os.profile a.b bound (rest j ts))
    (ts : List Nat) (ok : Small ts) :
    Safe os.profile a.b (120+bound) (roundLog os a.b a.b.stop n rest i ts) := by
  unfold roundLog
  have start := fieldLogSafe e i _ ok.head
  split
  · exact (start.append (Safe.nil (n := 0))).mono (by omega)
  · exact (start.append (((saveLogSafe e hn).append (advanceLogSafe e)).append
      (safe _ _ (ok.next true)))).mono (by omega)

theorem fieldsLogSafe (e : Loaded load a) {tail : List Event} {n : Nat}
    (safe : Safe os.profile a.b n tail) (ts : List Nat) (ok : Small ts) :
    Safe os.profile a.b (240+n) (fieldsLog os a.b a.b.args tail ts) := by
  have prior : ∀ i ws, Small ws → Safe os.profile a.b (120+n) (priorLog os a.b a.b.args tail i ws) :=
    fun i ws small => roundLogSafe e i 2 n (by decide) (fun _ _ => tail) (fun _ _ _ => safe) ws small
  exact (roundLogSafe e a.b.first 1 _ (by decide) _ prior ts ok).mono (by omega)

end Quic.FrameNewCid.ARM64
