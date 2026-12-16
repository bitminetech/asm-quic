import Expected.QuicStreamAckedRISCV64Checked
import Proofs.QuicStreamAckedRISCV64Jump
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a}

noncomputable def leadLog (k : Public) (b : Bool) :=
  let p := k.buffers
  localLog (openTrace p k.request.stream) ++ (localLog (finTrace p k.request) ++
    (stageLog p k.request k.ack k.intervals ++ moveLog p b))

def skipLog (p : Buffers) (q : Request) :=
  localLog (openTrace p q.stream) ++ localLog (returnTrace p)

def exitLog (p : Buffers) := localLog [skipAdvance p] ++ localLog (returnTrace p)

theorem attempt_bound (p : Buffers) (q : Request) (b : Bool) (xs : List Interval) :
    (attemptLog p q b xs).length ≤ 257 := by
  unfold attemptLog
  rw [List.length_append]
  exact Nat.add_le_add (Nat.le_refl 1) (publicInsert_bound _)

theorem swap_bound (p : Buffers) (q : Request) (xs : List Interval) :
    (swapLog p q xs).length ≤ 300 := by
  have lim := attempt_bound p q true (xs.take 5)
  unfold swapLog
  split <;> simp only [List.length_append,localLog,List.length_map,lastTrace,replaceTrace,
    List.length_cons,List.length_nil] <;> omega

theorem over_bound (p : Buffers) (q : Request) (f : Address) (xs : List Interval) :
    (overLog p q f xs).length ≤ 320 := by
  have lim := swap_bound p q xs
  unfold overLog
  split
  · unfold bumpTrace
    split <;> simp only [List.length_append,localLog,List.length_map,frontTrace,List.length_cons,List.length_nil] <;> omega
  · simp only [List.length_append,localLog,List.length_map,frontTrace,List.length_cons,List.length_nil]
    omega

theorem stage_bound (p : Buffers) (q : Request) (f : Address) (xs : List Interval) :
    (stageLog p q f xs).length ≤ 620 := by
  have first := attempt_bound p q false xs
  have more := over_bound p q f xs
  unfold stageLog
  split <;> simp only [List.length_append,localLog,List.length_map,argsTrace,decisionTrace,
    List.length_cons,List.length_nil] <;> omega

theorem lead_bound (k : Public) (b : Bool) :
    (leadLog k b).length ≤ 720 := by
  have lim := stage_bound k.buffers k.request k.ack k.intervals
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

end Quic.StreamAcked.RISCV64
