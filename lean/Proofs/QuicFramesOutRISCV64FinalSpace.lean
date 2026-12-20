import Proofs.QuicFramesOutRISCV64Availability

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

def finalRoute (α : Type) (b : Buffers) : List (Observation (Sum SpaceLog α)) :=
  let first := (final2Log b).map Observation.step
  if b.space = 2 then first else
    let app := first ++ appRoute α b
    if b.appKeys &&& 2 ≠ 0 then app else
      let test := app ++ (final1Log b).map Observation.step
      if b.space = 1 then test else test ++ hsRoute α b

theorem lastSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (h : Emitted l a s 384) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (finalRoute rest.Log a.b) s t ∧
      Emitted l a t (closeExit a.b) := by
  by_cases app : a.b.space = 2
  · simp only [finalRoute,if_pos app]
    exact finalApplication e (spaceChildren a rest) h app
  obtain ⟨u,path,mem,go⟩ := final2Guard e h.1
  rw [if_neg app] at go
  obtain ⟨v,look,step⟩ := checkApp e z rest (h.next mem go)
  have start : Route engine .linuxRV a.b (spaceChildren a rest)
      ((final2Log a.b).map Observation.step ++ appRoute rest.Log a.b) s v :=
    .append (.block path (final2Scope e)) look
  simp only [finalRoute,if_neg app,closeExit,finalEarly app]
  by_cases pending : a.b.appKeys &&& 2 ≠ 0
  · rw [if_pos pending] at step
    simp only [if_pos pending,Bool.false_eq_true,if_false]
    exact ⟨v,start,step⟩
  rw [if_neg pending] at step
  simp only [if_neg pending]
  obtain ⟨w,branch,same,next⟩ := final1Guard e step.1
  have more := start.append (.block branch (final1Scope e))
  by_cases handshake : a.b.space = 1
  · rw [if_pos handshake] at next
    simp only [if_pos handshake,if_true]
    exact ⟨w,more,step.next same next⟩
  rw [if_neg handshake] at next
  simp only [if_neg handshake]
  obtain ⟨t,finish,done⟩ := checkHandshake e z rest (step.next same next)
  refine ⟨t,.append more finish,?_⟩
  have agree : hsEnd a.b =
      (if (if a.b.handshakeKeys &&& 2 = 0 then true else decide (a.b.handshakeKeys &&& 4 ≠ 0))
        then 460 else 970) := by
    by_cases key : a.b.handshakeKeys &&& 2 = 0
    · simp [hsEnd,key]
    · by_cases drop : a.b.handshakeKeys &&& 4 = 0 <;> simp [hsEnd,key,drop]
  rw [agree] at done
  exact done

end Quic.FramesOut.RISCV64
