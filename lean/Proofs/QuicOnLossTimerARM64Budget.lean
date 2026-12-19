import Proofs.QuicOnLossTimerARM64Bounds
import Expected.QuicOnLossTimerBudget
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


variable {z : Environment a} {job : Work} {es : List (Observation CallLog)}

theorem periodBound {log : PeriodEvents} (h : PeriodCase a q log) : log.length ≤ 30 := by
  cases h with
  | skip _ empty => rw [empty];decide
  | invoke _ called =>
    obtain ⟨_,_,run⟩ := called
    exact Nat.le_trans run.size (by decide)

theorem rewindBound {log : UnackedEvents} {r : SentRing}
    (h : RewindTrace a q r log) :
    log.length ≤ CryptoUnacked.workBound r.count := by
  unfold RewindTrace at h
  split at h
  · rw [h];exact Nat.zero_le _
  · obtain ⟨_,_,run⟩ := h
    exact run.size

theorem rearmBound {log : TimerEvents} {k : ArmSite} {m : Bytes}
    (h : TimerEventsFor a k m log) : log.length ≤ 390 := by
  obtain ⟨_,_,_,_,_,_,_,_,res⟩ := h
  exact Nat.le_trans res.bound (by decide)

theorem History.bounded (h : History a z job es) : cost charge es ≤ budget os.profile a.b job := by
  have start := priceFirst a z
  cases h with
  | @loss q x r m de te result =>
    have path := priceLoss a z de (tidyTrace a.b r x.occupied.length m os.profile) te
    have trim := result.bounded
    have timer := rearmBound result.timer
    obtain ⟨_,_,_,_,run⟩ := result.detect
    have detection := run.bound
    rw [priceAdd,budget]
    omega
  | @probe q r ei eh ea eu te result =>
    have path := priceProbe a z ei eh ea eu te
    have hi := periodBound result.fi
    have hh := periodBound result.fh
    have ha := periodBound result.fa
    have handshake := rewindBound result.rewind
    have timer := rearmBound result.timer
    rw [priceAdd,budget]
    omega

end Quic.OnLossTimer.ARM64
