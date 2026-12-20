import Proofs.QuicStreamOutDelivery
import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutARM64Prefix
import Proofs.QuicStreamOutARM64Report

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {i : Nat}

def DataAt (a : Invocation os) (s : Arm64.State) (i : Nat) (q : Quic.StreamOut.State) :=
  Active a s i q.wire.length ∧
    ∃ m : Bytes, Installed os.profile a.b m (bytes s.mem) (dataSlots a) ∧
      DataView os.profile a.b (bytes a.initial.mem) m q

theorem Scheduled.toData (e : Loaded l a)
    (h : Scheduled a s i (controls a.b.q (startState a.b (bytes a.initial.mem)))) :
    DataAt a s i (controls a.b.q (startState a.b (bytes a.initial.mem))) := by
  have prior : Views a.initial.mem.read64 (bytes a.initial.mem) := fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok
  obtain ⟨active,m,bank,view⟩ := h
  exact ⟨active,m,bank.drop,view.toData e.geometry prior e.fields⟩

theorem Returned.next (h : Returned a q job sel ans s) :
    DataAt a s (responsePC sel (reply ans)) (afterFrame a.b q job ans) := by
  have bank : Installed os.profile a.b (bytes s.mem) (bytes s.mem) (dataSlots a) :=
    ⟨h.saved.outside,fun _ _ hit => h.saved.value _ _ (List.mem_append_right _ hit),
      fun _ _ hit => h.saved.aligned _ _ (List.mem_append_right _ hit)⟩
  exact ⟨h.active,_,bank,h.data⟩

theorem Returned.stopped (h : Returned a q job sel ans s) (no : reply ans ≠ .sent) :
    DataAt a s 1216 q := by
  have done := h.next
  rw [responsePC,if_neg no,noFrame no] at done
  exact done

def exitLog (α : Type) (p : Profile) (b : Buffers) : List (Observation α) :=
  (reportLog p b).map Observation.step ++ (restoreLog p b).map Observation.step

theorem exitCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) :
    cost charge (exitLog α p b) ≤ 18 := by
  rw [exitLog,costAppend,costSteps,costSteps]
  exact Nat.le_of_ble_eq_true rfl

theorem completeExit (e : Loaded l a) (c : Children Arm64.State)
    (h : DataAt a s 1216 q) :
    ∃ t, Route engine os.profile a.b c (exitLog c.Log os.profile a.b) s t ∧ restores a t ∧
      reg t 0 = 0 ∧
      Delivery a.b (byteView (bytes a.initial.mem)) q 0 (wordAt (bytes t.mem)) (byteView (bytes t.mem)) ∧
      DataKeep os.profile a.b (bytes a.initial.mem) (bytes t.mem) := by
  obtain ⟨active,m,bank,data⟩ := h
  obtain ⟨u,head,ready,status,reportedEq⟩ := reportExit e c active bank
  obtain ⟨t,tailPath,restore,result,same⟩ := epilogue e ready c status
  refine ⟨t,head.append tailPath,restore,result,?_⟩
  rw [same]
  exact data.delivery e.geometry bank reportedEq

end Quic.StreamOut.ARM64
