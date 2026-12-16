import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SaveHistory
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def toScan (a : Invocation os) :=
  let p := buffers a
  let b := trailerPtr p a.input.ring
  toRing a ++ (ringWordsTrace p (connection a) ++ (trailerAtTrace p b ++
    (historyWordsTrace p b ++ saveTrace p)))

theorem through_setup (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ack : a.input.x.largestAcked ≠ none)
    (ne : a.input.x.occupied ≠ []) {d : Children l} (z : SpaceEnv a d) :
    ∃ u v t, Steps (buffers a).entry (beforeSpace (buffers a)) a.initial u ∧ SpaceStart a u ∧
      SpaceRun (d.load .space) u (pnTrace a) v ∧
      Steps (buffers a).entry (toScan a) v t ∧
      ScanReady a t := by
  obtain ⟨u,v,w,first,entered,child,rest,h⟩ := through_size e targets valid ack z
  rw [if_neg ne] at h
  obtain ⟨y,words,shape⟩ := ringWords_run e targets valid ne h
  obtain ⟨q,locate,ptr⟩ := trailerAt_run e targets valid ne shape
  obtain ⟨r,reads,history⟩ := historyWords_run e targets valid ne ptr
  obtain ⟨t,save,ready⟩ := saveHistory_run e targets history
  exact ⟨u,v,t,first,entered,child,rest.append (words.append (locate.append (reads.append save))),ready⟩

end Quic.DetectLoss.Machine.X86_64
