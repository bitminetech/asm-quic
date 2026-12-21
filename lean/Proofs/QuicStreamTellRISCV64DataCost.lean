import Proofs.QuicStreamTellCostParts
import Proofs.QuicStreamTellRISCV64FullBlock
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellLoopReady
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

theorem dataCost (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (x : Segment) (count r : Nat) (rs : RoomLog) (ys : StreamLog)
    (weight : rest.Log → Nat) (checked : CheckedRoom a .data rs)
    (seen : DataSeen a inner count (portion r x.data.length) ys) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))) (dataLog a inner rest x count r rs ys) ≤
      120 + 4 * (dataBytes (portion r x.data.length) / 8 - 2) := by
  have h1 : (inspectLog a.b x).length ≤ 10 := by simp [inspectLog,headLog,gapLog]
  have h2 := decisionCost a .data (actionChildren a (bothChildren a inner rest)) rs
    (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))) checked
  have h3 := planLength a.b x r
  have h4 := allocateCost a .data (bothChildren a inner rest) count (dataBytes (portion r x.data.length))
    (Sum.elim List.length (Sum.elim List.length weight)) seen.action
  have h5 := streamCost a inner .data (connChildren a rest) ys (Sum.elim List.length weight) seen.length
  exact Nat.le_trans (costDataParts _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5) (by omega)

theorem transferCost (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (x : Segment) (count n : Nat) (weight : rest.Log → Nat)
    (bound : (copyEvents a (dataMove a.b count x) n).length ≤ 7*n+9) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))))) (transferLog a inner rest x count n) ≤ 7*n+16 := by
  have steps : (copySetupLog a.b (actionRecord a.b count)).length ≤ 6 := by simp [copySetupLog]
  have sub : cost (Sum.elim List.length weight)
      (copyLog a rest (dataMove a.b count x) n) ≤ 1+(7*n+9) := by
    change 1+((copyEvents a (dataMove a.b count x) n).length+0) ≤ _
    omega
  exact Nat.le_trans (costNestedParts (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))))
    (fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr x)))) _ _ steps sub) (by omega)

theorem Delivered.costBound (h : Delivered l a inner rest initial m start q state x rs ys s t)
    (weight : rest.Log → Nat) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight))))) (deliveredLog a inner rest x state.count (room q state) rs ys) ≤
      180 + 8 * selectedSize q state x := by
  have h1 := dataCost a inner (copyChildren a rest) x state.count (room q state) rs ys
    (Sum.elim List.length weight) h.checked h.seen
  have h2 := transferCost a inner rest x state.count (selectedSize q state x) weight h.bound
  have h3 : (counterLog a.b).length ≤ 8 := by simp [counterLog]
  have h4 : (splitBlockLog a.b x).length ≤ 5 := by simp [splitBlockLog]
  exact Nat.le_trans (costDeliveryParts _ _ _ _ _ h1 h2 h3 h4)
    (by unfold dataBytes selectedSize;omega)

theorem releaseCost (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (x : Segment) (zs : HeapLog) (weight : rest.Log → Nat) (bound : zs.length ≤ 2400) :
    cost (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length (Sum.elim List.length weight)))))) (releaseLog a inner rest x zs) ≤ 2410 := by
  change 1+(1+(1+(1+(1+(1+(1+(zs.length+(1+0)))))))) ≤ 2410
  omega

end Quic.StreamTell.RISCV64
