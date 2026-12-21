import Proofs.QuicConnTellARM64Fit

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.ConnTell.Cursor} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

def decisionLog (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State) (log : RoomLog) :
    List (Observation (roomChildren a rest).Log) :=
  queryLog a j rest log ++ (fitLog os.profile a.b j).map Observation.step

def checkedPC (j : NoticeSite) (n : Nat) := if n < requiredSpace j then 636 else roomFitsPC j

def CheckedRoom (a : Invocation os) (j : NoticeSite) (log : RoomLog) :=
  log.length ≤ 12 ∧ ∃ u v, RoomSeen a j.index u v log

theorem CheckedRoom.same {b : Invocation os} {xs ys : RoomLog}
    (one : CheckedRoom a j xs) (two : CheckedRoom b j ys) (same : a.b = b.b)
    (links : a.calls = b.calls) : xs = ys := by
  obtain ⟨_,_,left⟩ := one.2
  obtain ⟨_,_,right⟩ := two.2
  exact left.pair right same links

theorem decisionCost (a : Invocation os) (j : NoticeSite) (rest : Children Arm64.State)
    (log : RoomLog) (count : rest.Log → Nat) (seen : CheckedRoom a j log) :
    cost (Sum.elim List.length count) (decisionLog a j rest log) ≤ 19 := by
  change 1 + (1 + (1 + (1 + (log.length + (1 + (1 + (1 + 0))))))) ≤ 19
  have := seen.1
  omega

theorem checkRoom {xs : List Stream} {tx : Nat → List Nat} (e : Loaded l a) (z : RoomImage a) (rest : Children Arm64.State)
    (act : Active a s (roomStart j))
    (input : Inputs a.b m xs tx)
    (rq : readRequest a.b m = q) (st : readCursor a.b m = state)
    (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (fresh : ∀ d ∈ slots.map Prod.fst, sharedOffset os.profile+8 ≤ d ∨ d+8 ≤ sharedOffset os.profile) :
    ∃ log t, Route engine os.profile a.b (roomChildren a rest) (decisionLog a j rest log) s t ∧
      Active a t (checkedPC j (room q state)) ∧
      Installed os.profile a.b m (bytes t.mem) slots ∧
      reg t 0 = (BitVec.ofNat 64 (room q state)) ∧
      reg t 21 = reg s 21 ∧ reg t 22 = reg s 22 ∧ CheckedRoom a j log := by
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
    f1.trans q1,f2.trans q2,len,v,u,seen⟩
  rw [memory]
  exact ⟨after.outside,fun _ _ h => after.value _ _ (List.mem_cons_of_mem _ h),
    fun _ _ h => after.aligned _ _ (List.mem_cons_of_mem _ h)⟩

end Quic.ConnTell.ARM64
