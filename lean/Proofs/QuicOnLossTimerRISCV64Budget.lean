import Proofs.QuicOnLossTimerRISCV64Bounds
import Expected.QuicOnLossTimerBudget
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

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
    (h : RewindTrace a z.unacked q r log) :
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

theorem History.bounded (h : History a z job es) : cost charge es ≤ budget .linuxRV a.b job := by
  have start := priceFirst a z
  cases h with
  | @loss q x r m de te result =>
    have path := priceLoss a z de (tidyTrace a.b r x.occupied.length m .linuxRV) te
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

end Quic.OnLossTimer.RISCV64
