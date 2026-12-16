import Expected.QuicStreamAckedARM64Checked
import Proofs.QuicStreamAckedARM64Jump
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a}

noncomputable def leadLog (os : OS) (k : Public) (b : Bool) :=
  let p := k.buffers
  localLog (openTrace p k.request.stream) ++ (localLog (finTrace p k.request) ++
    (stageLog os p k.request k.ack k.intervals ++ moveLog p b))

def skipLog (p : Buffers) (q : Request) :=
  localLog (openTrace p q.stream) ++ localLog (returnTrace p)

def exitLog (p : Buffers) := localLog [skipAdvance p] ++ localLog (returnTrace p)

theorem attempt_bound (os : OS) (p : Buffers) (q : Request) (b : Bool) (xs : List Interval) :
    (attemptLog os p q b xs).length ≤ 257 := by
  unfold attemptLog
  rw [List.length_append]
  exact Nat.add_le_add (Nat.le_refl 1) (publicInsert_bound _)

theorem swap_bound (os : OS) (p : Buffers) (q : Request) (xs : List Interval) :
    (swapLog os p q xs).length ≤ 300 := by
  have lim := attempt_bound os p q true (xs.take 5)
  unfold swapLog
  split <;> simp only [List.length_append,localLog,List.length_map,lastTrace,replaceTrace,
    List.length_cons,List.length_nil] <;> omega

theorem over_bound (os : OS) (p : Buffers) (q : Request) (f : Address) (xs : List Interval) :
    (overLog os p q f xs).length ≤ 320 := by
  have lim := swap_bound os p q xs
  unfold overLog
  split
  · unfold bumpTrace
    simp only [List.length_append,localLog,List.length_map,frontTrace,List.length_cons,List.length_nil] <;> omega
  · simp only [List.length_append,localLog,List.length_map,frontTrace,List.length_cons,List.length_nil]
    omega

theorem stage_bound (os : OS) (p : Buffers) (q : Request) (f : Address) (xs : List Interval) :
    (stageLog os p q f xs).length ≤ 620 := by
  have first := attempt_bound os p q false xs
  have more := over_bound os p q f xs
  unfold stageLog
  split <;> simp only [List.length_append,localLog,List.length_map,argsTrace,decisionTrace,
    List.length_cons,List.length_nil] <;> omega

theorem lead_bound (os : OS) (k : Public) (b : Bool) :
    (leadLog os k b).length ≤ 720 := by
  have lim := stage_bound os k.buffers k.request k.ack k.intervals
  simp only [leadLog,List.length_append,localLog,List.length_map,moveLog,
    movingTrace,finTrace,openTrace,firstTrace,fieldTrace,testTrace,branchTrace,markTrace]
  cases b <;> split <;> simp <;> omega

theorem skip_bound (p : Buffers) (q : Request) :
    (skipLog p q).length ≤ 96 := by
  simp [skipLog,localLog,openTrace,returnTrace,firstTrace,fieldTrace,testTrace]

theorem return_bound (p : Buffers) :
    (localLog (returnTrace p)).length ≤ 24 := by simp [localLog,returnTrace]

theorem exit_bound (p : Buffers) :
    (retryLog p).length + (exitLog p).length ≤ 48 := by
  simp [retryLog,exitLog,retryTrace,localLog,returnTrace]

end Quic.StreamAcked.ARM64
