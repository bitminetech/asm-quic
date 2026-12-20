import Proofs.QuicStreamOutDelivery
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Report

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {i : Nat}

def DataAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat) (q : Quic.StreamOut.State) :=
  Active l a s i q.wire.length ∧
    ∃ m : Bytes, Installed .linuxRV a.b m (bytes a s) (dataSlots a) ∧
      DataView .linuxRV a.b (bytes a a.initial) m q

theorem Scheduled.toData (e : Loaded l a)
    (h : Scheduled l a s i (controls a.b.q (startState a.b (bytes a a.initial)))) :
    DataAt l a s i (controls a.b.q (startState a.b (bytes a a.initial))) := by
  have prior : Views (fun v => mappedBytes (mapping a a.initial) v 8) (bytes a a.initial) := fun _ ok => mappedWord ok rfl
  obtain ⟨active,m,bank,view⟩ := h
  exact ⟨active,m,bank.drop,view.toData e.geometry prior e.fields⟩

theorem Returned.next (h : Returned l a q job sel ans s) :
    DataAt l a s (responsePC sel (reply ans)) (afterFrame a.b q job ans) := by
  have bank : Installed .linuxRV a.b (bytes a s) (bytes a s) (dataSlots a) :=
    ⟨h.saved.outside,fun _ _ hit => h.saved.value _ _ (List.mem_append_right _ hit),
      fun _ _ hit => h.saved.aligned _ _ (List.mem_append_right _ hit)⟩
  exact ⟨h.active,_,bank,h.data⟩

theorem Returned.stopped (h : Returned l a q job sel ans s) (no : reply ans ≠ .sent) :
    DataAt l a s 998 q := by
  have done := h.next
  rw [responsePC,if_neg no,noFrame no] at done
  exact done

def exitLog (α : Type) (b : Buffers) : List (Observation α) :=
  (reportLog b).map Observation.step ++ (restoreLog b).map Observation.step

theorem exitCost {α : Type} (charge : α → Nat) (b : Buffers) :
    cost charge (exitLog α b) ≤ 18 := by
  rw [exitLog,costAppend,costSteps,costSteps]
  exact Nat.le_of_ble_eq_true rfl

theorem completeExit (e : Loaded l a) (c : Children RAMMachine)
    (h : DataAt l a s 998 q) :
    ∃ t, Route engine .linuxRV a.b c (exitLog c.Log a.b) s t ∧ restores a t ∧
      HasWord t 10 0 ∧
      Delivery a.b (byteView (bytes a a.initial)) q 0 (wordAt (bytes a t)) (byteView (bytes a t)) ∧
      DataKeep .linuxRV a.b (bytes a a.initial) (bytes a t) := by
  obtain ⟨active,m,bank,data⟩ := h
  obtain ⟨u,head,ready,status,reportedEq⟩ := reportExit e c active bank
  obtain ⟨t,tailPath,restore,result,same⟩ := epilogue e ready c status
  refine ⟨t,head.append tailPath,restore,result,?_⟩
  rw [same]
  exact data.delivery e.geometry bank reportedEq

end Quic.StreamOut.RISCV64
