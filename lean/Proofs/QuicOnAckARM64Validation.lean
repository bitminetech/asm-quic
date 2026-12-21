import Proofs.QuicOnAckARM64ResetPTO
import Proofs.QuicOnAckPeerCheck
import Proofs.QuicOnAckCost

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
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

open Quic.TPWrite.ARM64 (read_word)
open Arm64
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : Arm64.State}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

def checkHandshakeLog (α : Type) (a : Invocation os) :=
  (askPeerLog os.profile a.b).map Observation.step ++ spaceRoute α a .evidence ++
    (peerPointerLog os.profile a.b).map Observation.step ++ (testPeerLog a.b).map Observation.step

theorem checkHandshake (e : Loaded l a) (code : SpaceImage a) (rest : Children Arm64.State)
    (h : Sweep a q k m u z s 780) :
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (checkHandshakeLog rest.Log a) s t ∧
      Late a q u t (if prior a.b u .evidence = -1 then 824 else 820) := by
  obtain ⟨s₁,prep,act,bank,arg,out⟩ := askPeer e h
  rw [show (160 : Nat) = spaceInOffset os.profile by cases os <;> rfl] at bank
  obtain ⟨s₂,call,back,slots,_⟩ := lookupSpace e code rest (slots := saved a.initial)
    .evidence act bank (by simp [saved]) arg out
  obtain ⟨s₃,read,next,ptr⟩ := peerPointer e back slots
  obtain ⟨t,test,done⟩ := testPeer e next ptr
  exact ⟨t,.append (.append (.append (.block prep (askPeerScope e)) call)
    (.block read (peerPointerScope e))) (.block test (testPeerScope e)),done⟩

def validationLog (α : Type) (a : Invocation os) (choice : PeerCheck) :
    List (Observation (Sum SpaceLog α)) :=
  let first := (resetRoleLog a.b).map Observation.step
  let both := first ++ (resetConfirmedLog a.b).map Observation.step
  let all := both ++ checkHandshakeLog α a
  let zero := (resetPTOLog a.b).map Observation.step
  match choice with
  | .server => first ++ zero
  | .confirmed => both ++ zero
  | .handshake => all ++ zero
  | .waiting => all

theorem validationBound {α : Type} (charge : α → Nat) (a : Invocation os) (choice : PeerCheck) :
    cost (spaceCharge charge) (validationLog α a choice) ≤ 48 := by
  cases choice <;> simp only [validationLog,checkHandshakeLog,costAppend,costSteps]
  all_goals cases os <;> exact of_decide_eq_true rfl

theorem validationPath (e : Loaded l a) (code : SpaceImage a) (rest : Children Arm64.State)
    (h : Sweep a q k m u z s 764) :
    ∃ t, Route engine os.profile a.b (spaceChildren a rest)
      (validationLog rest.Log a (peerCheck a.b u)) s t ∧
      Late a q ((peerCheck a.b u).apply a.b u) t 824 := by
  obtain ⟨s₁,role,next⟩ := resetRole e h
  have first : Route engine os.profile a.b (spaceChildren a rest) _ s s₁ :=
    .block role (resetRoleScope e)
  unfold peerCheck
  by_cases server : wordAt u (a.b.connection+16) ≠ 0
  · rw [if_pos server] at next ⊢
    obtain ⟨t,path,done⟩ := resetPTO e next.late
    exact ⟨t,first.append (.block path (resetPTOScope e)),done⟩
  rw [if_neg server] at next ⊢
  obtain ⟨s₂,conf,after⟩ := resetConfirmed e next
  have both := first.append (.block conf (resetConfirmedScope e))
  by_cases yes : wordAt u (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos yes] at after ⊢
    obtain ⟨t,path,done⟩ := resetPTO e after.late
    exact ⟨t,both.append (.block path (resetPTOScope e)),done⟩
  rw [if_neg yes] at after ⊢
  obtain ⟨s₃,test,seen⟩ := checkHandshake e code rest after
  by_cases no : prior a.b u .evidence = -1
  · rw [if_pos no] at seen ⊢
    exact ⟨s₃,both.append test,seen⟩
  rw [if_neg no] at seen ⊢
  obtain ⟨t,path,done⟩ := resetPTO e seen
  exact ⟨t,(both.append test).append (.block path (resetPTOScope e)),done⟩

end Quic.OnAck.ARM64
