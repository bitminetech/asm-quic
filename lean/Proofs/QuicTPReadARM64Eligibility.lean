import Proofs.QuicTPReadARM64Retry

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 500000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {j : Identity}

def sizeSite : Identity → Nat
  | .original => 780
  | .initial => 900
  | .retry => 988

def prepareSite : Identity → Nat
  | .original => 788
  | .initial => 908
  | .retry => 996

def eligibilityLog (b : Buffers) (j : Identity) (server : Bool) : List Event :=
  match j with
  | .original => originalRoleLog b
  | .initial => []
  | .retry => if server then retryRoleLog b else retryRoleLog b ++ retryFlagLog b

theorem eligibility (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s (handler j.key) cur wire q j.key)
    (args : Payload a s cur id n) (fresh : j.key ∉ q.seen) :
    ∃ t, Route engine os.profile a.b c
        ((eligibilityLog a.b j (peerContext a).server).map Observation.step) s t ∧
      LoopAt a t (if j.allowed (peerContext a) then sizeSite j else 1204)
        cur wire {q with seen := j.key :: q.seen} ∧ Payload a t cur id n := by
  cases j with
  | initial =>
    refine ⟨s,?_,h.note Identity.initial.known fresh Identity.initial.other,args⟩
    exact Route.block (es := []) (.nil _) (by simp)
  | original =>
    obtain ⟨u,path,role,data⟩ := originalRoleCheck e c h args
    have done := role.note Identity.original.known fresh Identity.original.other
    refine ⟨u,path,?_,data⟩
    simp only [Identity.allowed,show ∀ x : Bool, (!x) = true ↔ x = false from by decide,sizeSite,peerContext]
    exact done
  | retry =>
    obtain ⟨u,path,role,data⟩ := retryRoleCheck e c h args
    cases server : (context (view (bytes a.initial.mem) a.b.connection)).server with
    | true =>
      simp only [server,Bool.true_eq_false,if_false] at role
      refine ⟨u,?_,?_,data⟩
      · simp only [eligibilityLog,peerContext,server,if_true];exact path
      · simp only [Identity.allowed,peerContext,server,Bool.not_true,Bool.false_and,
          Bool.false_eq_true,if_false]
        exact role.note Identity.retry.known fresh Identity.retry.other
    | false =>
      rw [if_pos server] at role
      obtain ⟨w,guarded,checked,args'⟩ := retryFlagCheck e c role data
      refine ⟨w,?_,?_,args'⟩
      · simp only [eligibilityLog,peerContext,server,Bool.false_eq_true,if_false,List.map_append]
        exact path.append guarded
      · have done := checked.note Identity.retry.known fresh Identity.retry.other
        cases retry : (context (view (bytes a.initial.mem) a.b.connection)).retried <;>
          simp [sizeSite,Identity.allowed,peerContext,server,retry] at done ⊢ <;> exact done

def identitySizeLog (b : Buffers) (j : Identity) : List Event :=
  match j with
  | .original => originalSizeLog b
  | .initial => initialSizeLog b
  | .retry => retrySizeLog b

theorem sizeGuard (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s (sizeSite j) cur wire q) (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((identitySizeLog a.b j).map Observation.step) s t ∧
      LoopAt a t (if 20 < n.val then 1204 else prepareSite j) cur wire q ∧
      reg t 26 = cur + BitVec.ofNat 64 n.val ∧
      reg t 25 = (BitVec.ofNat 64 n.val) := by
  cases j with
  | original => exact originalSizeCheck e c h args.finish args.len
  | initial => exact initialSizeCheck e c h args.finish args.len
  | retry => exact retrySizeCheck e c h args.finish args.len

end Quic.TPRead.ARM64
