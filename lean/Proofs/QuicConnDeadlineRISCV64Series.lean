import Proofs.QuicConnDeadlineRISCV64Calls
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


def normal (a : Args) (t : Timers) : List Obs :=
  (block a 1 ++ a.events .linuxRV 1 t.loss a.prior) ++
  (block a 2 ++ a.events .linuxRV 2 t.idle (WakeAt.deadline t.loss a.prior)) ++
  (block a 3 ++ a.events .linuxRV 3 t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))) ++
  (block a 4 ++ a.events .linuxRV 4 t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior)))) ++
  (block a 5 ++ a.events .linuxRV 5 t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))) ++
  (block a 6 ++ a.events .linuxRV 6 t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))))

def interim (a : Args) (t : Timers) := (WakeAt.deadline t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))))

theorem regular (k : Flow c s (c.g.d.entry+38) c.g.d.prior) :
    ∃ t, Route c s (normal c.g.d.toArgs c.g.d.t) t ∧
      Back c t (c.g.d.entry+114) (interim c.g.d.toArgs c.g.d.t) := by
  obtain ⟨s1,p1,k1⟩ := call1 k
  obtain ⟨s2,p2,k2⟩ := call2 k1.toFlow
  obtain ⟨s3,p3,k3⟩ := call3 k2.toFlow
  obtain ⟨s4,p4,k4⟩ := call4 k3.toFlow
  obtain ⟨s5,p5,k5⟩ := call5 k4.toFlow
  obtain ⟨s6,p6,k6⟩ := call6 k5.toFlow
  exact ⟨s6,.append (.append (.append (.append (.append p1 p2) p3) p4) p5) p6,k6⟩

theorem traceBound (a : Args) (t : Timers) :
    (trace a t.eligible).length ≤ 128 := by
  have h0 := traceLength a .linuxRV 0 t.now a.prior
  have h1 := traceLength a .linuxRV 1 t.loss a.prior
  have h2 := traceLength a .linuxRV 2 t.idle (WakeAt.deadline t.loss a.prior)
  have h3 := traceLength a .linuxRV 3 t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))
  have h4 := traceLength a .linuxRV 4 t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior)))
  have h5 := traceLength a .linuxRV 5 t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))
  have h6 := traceLength a .linuxRV 6 t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior)))))
  have h7 := traceLength a .linuxRV 7 t.handshake (WakeAt.deadline t.ack (WakeAt.deadline t.previous (WakeAt.deadline t.ping (WakeAt.deadline t.close (WakeAt.deadline t.idle (WakeAt.deadline t.loss a.prior))))))
  unfold Timers.eligible
  split
  · simp only [trace,block,List.length_append,List.length_cons,List.length_nil]
    omega
  · split <;> simp only [trace,block,List.cons_append,List.nil_append,List.length_append,
      List.length_cons,List.length_nil] <;> omega

end Quic.ConnDeadline.RVBody
