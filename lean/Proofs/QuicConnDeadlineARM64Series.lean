import Proofs.QuicConnDeadlineARM64Calls
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)


def normal (os : OS) (a : Args) (t : Timers) : List Obs :=
  (block a 1 ++ a.events os.profile 1 t.loss a.prior) ++
  (block a 2 ++ a.events os.profile 2 t.idle (WakeAt.deadline t.loss a.prior)) ++
  (block a 3 ++ a.events os.profile 3 t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))) ++
  (block a 4 ++ a.events os.profile 4 t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior)))) ++
  (block a 5 ++ a.events os.profile 5 t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))) ++
  (block a 6 ++ a.events os.profile 6 t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))))

def interim (a : Args) (t : Timers) := (WakeAt.deadline t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))))

theorem regular (k : Flow c s (c.d.entry+56) c.d.prior) :
    ∃ t, Route c s (normal os c.d.toArgs c.d.t) t ∧
      Back c t (c.d.entry+128) (interim c.d.toArgs c.d.t) := by
  obtain ⟨s1,p1,k1⟩ := call1 k
  obtain ⟨s2,p2,k2⟩ := call2 k1.toFlow
  obtain ⟨s3,p3,k3⟩ := call3 k2.toFlow
  obtain ⟨s4,p4,k4⟩ := call4 k3.toFlow
  obtain ⟨s5,p5,k5⟩ := call5 k4.toFlow
  obtain ⟨s6,p6,k6⟩ := call6 k5.toFlow
  exact ⟨s6,.append (.append (.append (.append (.append p1 p2) p3) p4) p5) p6,k6⟩

theorem traceBound (os : OS) (a : Args) (t : Timers) :
    (trace os a t.eligible).length ≤ 128 := by
  have h0 := traceLength a os.profile 0 t.now a.prior
  have h1 := traceLength a os.profile 1 t.loss a.prior
  have h2 := traceLength a os.profile 2 t.idle (WakeAt.deadline t.loss a.prior)
  have h3 := traceLength a os.profile 3 t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))
  have h4 := traceLength a os.profile 4 t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior)))
  have h5 := traceLength a os.profile 5 t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))
  have h6 := traceLength a os.profile 6 t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior)))))
  have h7 := traceLength a os.profile 7 t.handshake (WakeAt.deadline t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))))
  unfold Timers.eligible
  split
  · simp only [trace,block,List.length_append,List.length_cons,List.length_nil]
    omega
  · split <;> simp only [trace,block,List.cons_append,List.nil_append,List.length_append,
      List.length_cons,List.length_nil] <;> omega

end Quic.ConnDeadline.ARM64
