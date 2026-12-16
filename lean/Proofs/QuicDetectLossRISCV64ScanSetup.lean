import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SaveHistory
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

def toScan (a : Invocation) :=
  let p := buffers a
  let b := trailerPtr p a.input.ring
  toRing a ++ (ringWordsTrace p (connection a) ++ (trailerAtTrace p ++
    (historyWordsTrace p b ++ saveTrace p)))

theorem through_setup (e : Loaded l a) (present : Scratch a.initial)
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    (ne : a.input.x.occupied ≠ []) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun a (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toScan a) v t ∧
      ScanReady a t := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_size e present valid ack z
  rw [if_neg ne] at h
  obtain ⟨y,words,shape⟩ := ringWords_run e valid ne h
  obtain ⟨q,locate,ptr⟩ := trailerAt_run e shape
  obtain ⟨r,reads,history⟩ := historyWords_run e valid ne ptr
  obtain ⟨t,save,ready⟩ := saveHistory_run e history
  exact ⟨u,v,t,first,entered,child,rest.append (words.append (locate.append (reads.append save))),ready⟩

end Quic.DetectLoss.Machine.RISCV64
