import Proofs.QuicConnTellRISCV64Fit

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.ConnTell.Registered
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

variable {q : Request} {state : Quic.ConnTell.Cursor} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

def decisionLog (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine) (log : RoomLog) :
    List (Observation (roomChildren a rest).Log) :=
  queryLog a j rest log ++ (fitLog a.b j).map Observation.step

def checkedPC (j : NoticeSite) (n : Nat) := if n < requiredSpace j then 504 else roomFitsPC j

def CheckedRoom (a : Invocation) (j : NoticeSite) (log : RoomLog) :=
  log.length ≤ 12 ∧ ∃ u v, RoomSeen a j.index u v log

theorem CheckedRoom.same {b : Invocation} {xs ys : RoomLog}
    (one : CheckedRoom a j xs) (two : CheckedRoom b j ys) (same : a.b = b.b)
    (links : a.calls = b.calls) : xs = ys := by
  obtain ⟨_,_,left⟩ := one.2
  obtain ⟨_,_,right⟩ := two.2
  exact left.pair right same links

theorem decisionCost (a : Invocation) (j : NoticeSite) (rest : Children RAMMachine)
    (log : RoomLog) (count : rest.Log → Nat) (seen : CheckedRoom a j log) :
    cost (Sum.elim List.length count) (decisionLog a j rest log) ≤ 19 := by
  change 1 + (1 + (1 + (1 + (log.length + (1 + (1 + (1 + 0))))))) ≤ 19
  have := seen.1
  omega

theorem checkRoom {xs : List Stream} {tx : Nat → List Nat} (e : Loaded l a) (z : RoomImage a) (rest : Children RAMMachine)
    (act : Active l a s (roomStart j))
    (input : Inputs a.b m xs tx)
    (rq : readRequest a.b m = q) (st : readCursor a.b m = state)
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset .linuxRV+8 ≤ d ∨ d+8 ≤ sharedOffset .linuxRV) :
    ∃ log t, Route engine .linuxRV a.b (roomChildren a rest) (decisionLog a j rest log) s t ∧
      Active l a t (checkedPC j (room q state)) ∧
      Installed .linuxRV a.b m (bytes a t) slots ∧
      HasWord t 10 (BitVec.ofNat 64 (room q state)) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧ (∀ v, HasWord s 20 v → HasWord t 20 v) ∧ CheckedRoom a j log := by
  obtain ⟨log,u,run,back,after,q1,q2,len,v,seen⟩ := queryRoom e z rest act input rq st bank fresh
  have cellValue := after.value _ _ List.mem_cons_self
  obtain ⟨t,path,ready,memory,value,f1,f2⟩ := fitPath e back cellValue
  have small : room q state < 2^64 := by
    unfold room Room.available
    rw [← rq,show (readRequest a.b m).extent = a.b.capacity from rfl]
    have := e.geometry.size
    omega
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at ready
  refine ⟨log,t,run.append (.block path (fitScope e j)),ready,?_,value,
    fun w h => f1 w (q1 w h),fun w h => f2 w (q2 w h),len,v,u,seen⟩
  rw [memory]
  exact ⟨after.outside,fun _ _ h => after.value _ _ (List.mem_cons_of_mem _ h),
    fun _ _ h => after.aligned _ _ (List.mem_cons_of_mem _ h)⟩

end Quic.ConnTell.RISCV64
