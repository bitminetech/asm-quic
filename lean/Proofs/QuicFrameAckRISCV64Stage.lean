import Proofs.QuicFrameAckRISCV64Prepare
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64FirstSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def firstStageLog (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  firstPrepareLog b wire ++
    (copyLog (byteLog .first b cur) 0 (window .first wire).length ++ firstArgumentsLog b)

theorem firstStage (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots} (c : Children RAMMachine)
    (seg : Segment a.b m cur last wire) (ne : wire.length ≠ 0)
    (act : Active l a q u0 162)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 10 (cur)) (stop : HasWord u0 11 (last)) :
    ∃ t, Route engine .linuxRV a.b c ((firstStageLog a.b cur wire).map Observation.step) u0 t ∧
      Active l a q t 214 ∧
      Working .linuxRV a.b m (bytes a t) ((120,clipped .first wire)::((144,cur)::xs)) ys ∧
      TPRead.Stores (byte (bytes a t)) (a.b.slot .linuxRV) (window .first wire) ∧
      HasWord t 10 (a.b.slot .linuxRV) ∧
      HasWord t 11 (arg .linuxRV a.b 8) ∧
      HasWord t 12 (arg .linuxRV a.b 16) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  obtain ⟨u,path,ready,words,src,ptr,len,ix,p0,p1,p2,p3,p4⟩ :=
    firstPrepare e seg act bank away cursor stop
  have spare : ∀ j ∈ ((120,clipped .first wire)::((144,cur)::xs)).map Prod.fst,
      sharedOffset .linuxRV + capacity .first ≤ j ∨ j+8 ≤ sharedOffset .linuxRV := by
    intro j hj
    rw [show sharedOffset .linuxRV = 112 by rfl,capacity]
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    all_goals first | decide | have := away j hj; omega
  obtain ⟨v,copy,after,bank',data,dest,c0,c1,c2,c3,c4⟩ :=
    copyBytes .first e c seg (window_pos _ ne) ready words spare src ptr len ix
  obtain ⟨t,setup,done,same,buf,num,out,a0,a1,a2,a3,a4⟩ :=
    firstArguments e after dest
  rw [firstStageLog,List.map_append,List.map_append]
  refine ⟨t,(Route.block path (firstPrepareScope e wire)).append
    (copy.append (.block setup (firstArgumentsScope e))),done,?_,?_,buf,num,out,
    fun v h => a0 v (c0 v (p0 v h)),
    fun v h => a1 v (c1 v (p1 v h)),
    fun v h => a2 v (c2 v (p2 v h)),
    fun v h => a3 v (c3 v (p3 v h)),
    fun v h => a4 v (c4 v (p4 v h))⟩
  · rw [same];exact bank'
  · rw [same];exact data

def extraStageLog (b : Buffers) (cur : Address) (wire : Wire) : List Event :=
  extraPrepareLog b wire ++
    (copyLog (byteLog .extra b cur) 0 (window .extra wire).length ++ extraArgumentsLog b)

theorem extraStage (e : Loaded l a) {q : Input} {u0 : RAMMachine} {cur last : Address}
    {m : Bytes} {wire : Wire} {xs ys : Slots} (c : Children RAMMachine)
    (seg : Segment a.b m cur last wire) (ne : wire.length ≠ 0)
    (act : Active l a q u0 274)
    (bank : Working .linuxRV a.b m (bytes a u0) xs ys)
    (away : ∀ j ∈ xs.map Prod.fst, 168 ≤ j ∨ j+8 ≤ 112)
    (cursor : HasWord u0 10 (cur)) (stop : HasWord u0 11 (last)) :
    ∃ t, Route engine .linuxRV a.b c ((extraStageLog a.b cur wire).map Observation.step) u0 t ∧
      Active l a q t 326 ∧
      Working .linuxRV a.b m (bytes a t) ((128,clipped .extra wire)::((160,cur)::xs)) ys ∧
      TPRead.Stores (byte (bytes a t)) (a.b.slot .linuxRV) (window .extra wire) ∧
      HasWord t 10 (a.b.slot .linuxRV) ∧
      HasWord t 11 (arg .linuxRV a.b 16) ∧
      HasWord t 12 (arg .linuxRV a.b 24) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) := by
  obtain ⟨u,path,ready,words,src,ptr,len,ix,p0,p1,p2,p3,p4⟩ :=
    extraPrepare e seg act bank away cursor stop
  have spare : ∀ j ∈ ((128,clipped .extra wire)::((160,cur)::xs)).map Prod.fst,
      sharedOffset .linuxRV + capacity .extra ≤ j ∨ j+8 ≤ sharedOffset .linuxRV := by
    intro j hj
    rw [show sharedOffset .linuxRV = 112 by rfl,capacity]
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|rfl|hj
    all_goals first | decide | have := away j hj; omega
  obtain ⟨v,copy,after,bank',data,dest,c0,c1,c2,c3,c4⟩ :=
    copyBytes .extra e c seg (window_pos _ ne) ready words spare src ptr len ix
  obtain ⟨t,setup,done,same,buf,num,out,a0,a1,a2,a3,a4⟩ :=
    extraArguments e after dest
  rw [extraStageLog,List.map_append,List.map_append]
  refine ⟨t,(Route.block path (extraPrepareScope e wire)).append
    (copy.append (.block setup (extraArgumentsScope e))),done,?_,?_,buf,num,out,
    fun v h => a0 v (c0 v (p0 v h)),
    fun v h => a1 v (c1 v (p1 v h)),
    fun v h => a2 v (c2 v (p2 v h)),
    fun v h => a3 v (c3 v (p3 v h)),
    fun v h => a4 v (c4 v (p4 v h))⟩
  · rw [same];exact bank'
  · rw [same];exact data

end Quic.FrameAck.RISCV64
