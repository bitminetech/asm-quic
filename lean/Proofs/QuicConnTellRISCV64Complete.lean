import Proofs.QuicConnTellRISCV64Return
import Proofs.QuicConnTellRISCV64Body
import Proofs.QuicConnTellReport

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


variable {z : VisitLinks .linuxRV} {j : NoticeSite} {m t : Bytes}
    {slots : List (Nat × Address)} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat} {top : StreamFree.Shape}
    {v : RAMMachine}


def beforeLog (b : Buffers) : List Event :=
  ⟨b.entry,fetchWidth b.entry 0,[]⟩ :: initLog b

def afterLog (b : Buffers) : List Event :=
  zeroLog b ++ restoreLog b

theorem savedSpace (s : RAMMachine) : Space .linuxRV (saved s) := by
  constructor <;> intro d h <;> simp [saved] at h
  all_goals rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide

def script (b : Buffers) (q : Request) (c : Cursor) (xs : List Stream)
    (tx : Nat → List Nat) (top : StreamFree.Shape) : Script :=
  .seq (.steps (beforeLog b)) (.seq (.steps (setupLog b))
    (.seq (bodyScript b q c xs tx top) (.steps (afterLog b))))

theorem Segment.scalar {events : List Event} {n : Nat}
    (run : Route engine .linuxRV a.b (allCalls a z) (events.map Observation.step) s v)
    (len : events.length ≤ n) : Segment a z (.steps events) n s v := by
  refine ⟨events.map Observation.step,run,?_,?_⟩
  · rw [Seen]
  · rw [costSteps];exact len

theorem complete (e : Loaded l a) (image : Images a z)
    (input : Inputs a.b (bytes a a.initial) xs tx)
    (rq : readRequest a.b (bytes a a.initial) = q) (cur : readCursor a.b (bytes a a.initial) = c) :
    ∃ v dst, Segment a z (script a.b q.mask c (xs.map Stream.mask) tx (StreamFree.shape input.heap))
      (executionBudget tx xs) a.initial v ∧ restores a v ∧ HasWord v 10 0 ∧
      Installed .linuxRV a.b dst (bytes a v) (saved a.initial) ∧
      Reported .linuxRV a.b a.calls z (bytes a a.initial) dst q c xs tx (plan q c) := by
  obtain ⟨s,t,enter,init,bank,act⟩ := setup e input.conn (allCalls a z)
  obtain ⟨u,dst,run,au,bu,report⟩ := body e image act input rq cur bank (savedSpace _)
  obtain ⟨v,back,abi,zero,mem⟩ := completeReturn e (allCalls a z) au ⟨bu.value⟩
  have pre : (beforeLog a.b).length ≤ 32 := by simp [beforeLog,initLog]
  have mid : (setupLog a.b).length ≤ 16 := by simp [setupLog]
  have post : (afterLog a.b).length ≤ 32 := by simp [afterLog,zeroLog,restoreLog]
  have start := Segment.scalar enter pre
  have initial := Segment.steps (z := z) init (setupScope e) mid
  have finish : Segment a z (.steps (afterLog a.b)) 32 u v := by
    apply Segment.scalar _ post
    rw [afterLog,List.map_append]
    exact back
  refine ⟨v,dst,?_,abi,zero,?_,report⟩
  · exact (start.append (initial.append (run.append finish))).weaken (by unfold executionBudget;omega)
  · rw [mem];exact bu

end Quic.ConnTell.RISCV64
