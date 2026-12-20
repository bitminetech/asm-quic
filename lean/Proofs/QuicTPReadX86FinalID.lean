import Proofs.QuicTPReadX86FinalRole

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def requiredLog (p : Profile) (b : Buffers) (seen : List Nat) (server retry : Bool) :=
  guardLog b ++ initialLog p b ++
    (if 15 ∈ seen then finalRoleLog b ++
      (if server = false then odcidLog p b ++
        (if 0 ∈ seen then finalRetryLog b ++
          (if retry = false then [] else retryIDLog p b)
        else [])
      else [])
    else [])

def readyToCommit (seen : List Nat) (server retry : Bool) : Bool :=
  seen.contains 15 && (server || (seen.contains 0 && (!retry || seen.contains 16)))

theorem requiredBound (p : Profile) (b : Buffers) (seen : List Nat) (server retry : Bool) :
    (requiredLog p b seen server retry).length ≤ 16 := by
  unfold requiredLog
  by_cases h : 15 ∈ seen <;> by_cases g : 0 ∈ seen <;> cases server <;> cases retry <;>
    simp [h,g,guardLog,initialLog,finalRoleLog,odcidLog,finalRetryLog,retryIDLog]

theorem required (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 108 cur [] q)
    {server retry : Bool} (role : (peerContext a).server = server) (flag : (peerContext a).retried = retry) :
    ∃ t, Route engine os.profile a.b c ((requiredLog os.profile a.b q.seen server retry).map Observation.step) s t ∧
      LoopAt a t (if readyToCommit q.seen server retry then 1365 else 1441) cur [] q := by
  obtain ⟨u,r0,h0⟩ := loopGuard e h c
  change LoopAt a u 1318 cur [] q at h0
  obtain ⟨w,r1,h1⟩ := initialGuard e h0 c
  have first := r0.append r1
  by_cases has : 15 ∈ q.seen
  · rw [if_pos has] at h1
    obtain ⟨x,r2,h2⟩ := finalRoleCheck e c h1
    unfold peerContext at role flag
    rw [role] at h2
    cases server with
    | true =>
      refine ⟨x,?_,?_⟩
      · simp only [requiredLog,if_pos has,Bool.true_eq_false,if_false,List.append_nil,List.map_append]
        exact first.append r2
      · simpa [readyToCommit,has] using h2
    | false =>
      rw [if_pos rfl] at h2
      obtain ⟨z,r3,h3⟩ := odcidGuard e h2 c
      by_cases original : 0 ∈ q.seen
      · rw [if_pos original] at h3
        obtain ⟨y,r4,h4⟩ := finalRetryCheck e c h3
        rw [flag] at h4
        cases retry with
        | false =>
          refine ⟨y,?_,?_⟩
          · simp only [requiredLog,if_pos has,if_true,if_pos original,List.append_nil,List.map_append]
            exact first.append (r2.append (r3.append r4))
          · simpa [readyToCommit,has,original] using h4
        | true =>
          simp only [Bool.true_eq_false,if_false] at h4
          obtain ⟨t,r5,h5⟩ := retryIDGuard e h4 c
          refine ⟨t,?_,?_⟩
          · simp only [requiredLog,if_pos has,if_true,if_pos original,Bool.true_eq_false,if_false,List.map_append]
            exact first.append (r2.append (r3.append (r4.append r5)))
          · simpa [readyToCommit,has,original] using h5
      · refine ⟨z,?_,?_⟩
        · simp only [requiredLog,if_pos has,if_true,if_neg original,List.append_nil,List.map_append]
          exact first.append (r2.append r3)
        · simpa [readyToCommit,has,original] using h3
  · refine ⟨w,?_,?_⟩
    · simp only [requiredLog,if_neg has,List.append_nil,List.map_append]
      exact first
    · simpa [readyToCommit,has] using h1

end Quic.TPRead.X86_64
