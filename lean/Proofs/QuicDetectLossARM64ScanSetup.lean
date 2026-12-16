import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64SaveHistory
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

def toScan (a : Invocation os) :=
  let p := buffers a
  let b := trailerPtr p a.input.ring
  toRing a ++ (ringWordsTrace p (connection a) ++ (trailerAtTrace p ++
    (historyWordsTrace p b ++ saveTrace p)))

theorem through_setup (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    (ne : a.input.x.occupied ≠ []) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toScan a) v t ∧
      ScanReady a t := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_size e valid ack z
  rw [if_neg ne] at h
  obtain ⟨y,words,shape⟩ := ringWords_run e valid ne h
  obtain ⟨q,locate,ptr⟩ := trailerAt_run e shape
  obtain ⟨r,reads,history⟩ := historyWords_run e valid ne ptr
  obtain ⟨t,save,ready⟩ := saveHistory_run e history
  exact ⟨u,v,t,first,entered,child,rest.append (words.append (locate.append (reads.append save))),ready⟩

end Quic.DetectLoss.Machine.ARM64
