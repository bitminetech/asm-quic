import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Push

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

def pushedEvents (k : Public) :=
  [cpu k 0 (some (.write,(fp k.b),16)),
       cpu k 1 none,
       cpu k 2 (some (.write,(Offset (fp k.b) 16),16)),
       cpu k 3 (some (.write,(Offset (fp k.b) 32),16)),
       cpu k 4 (some (.write,(Offset (fp k.b) 48),16)),
       cpu k 5 (some (.write,(Offset (fp k.b) 64),16)),
       cpu k 6 (some (.write,(Offset (fp k.b) 80),16))]


theorem prologue (c : Call os) :
    ∃ s, At c c.d.a.readByte 7 s ∧ reg s 0 = c.d.b.state ∧ reg s 1 = c.d.b.request ∧
      Route c c.s (pushedEvents c.d.key) s := by
  obtain ⟨p0,h0⟩ := stackFirst c
  let a := stacked c
  let b := (set a 29 (fp c.d.b)).advancePC
  have p1 : Route c a [cpu c.d.key 1 none] b := by
    refine tick (i := 1) (op := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false)
      (by decide) h0.pcAt h0.live h0.frame.permits.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller (stacked c).pc none = _
      rw [h0.pcAt];rfl
    · change (set a 29 (AddWithCarry64 a.sp 0 false).1).advancePC = _
      rw [addCarry,show a.sp + 0 = a.sp by bv_omega];rfl
  have h1 : Saving c 2 2 b := by
    refine ⟨h0.view,h0.frame,h0.live,h0.sp,?_⟩
    change (stacked c).pc+4 = _
    rw [h0.pcAt,nextAddress]
  obtain ⟨p2,h2⟩ := savePair 2 2 19 20 h1 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p3,h3⟩ := savePair 4 3 21 22 h2 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p4,h4⟩ := savePair 6 4 23 24 h3 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p5,h5⟩ := savePair 8 5 25 26 h4 (by decide) (by decide) (by decide +kernel) rfl rfl
  obtain ⟨p6,h6⟩ := savePair 10 6 27 28 h5 (by decide) (by decide) (by decide +kernel) rfl rfl
  have path := p0.cons (p1.cons (p2.cons (p3.cons (p4.cons (p5.cons p6)))))
  exact ⟨_,⟨⟨h6.view,h6.frame.permits,h6.frame,h6.live,h6.sp,rfl,⟨rfl,rfl⟩⟩,h6.pcAt⟩,c.state,c.input,path⟩

end Quic.HistoryReserve.ARM64
