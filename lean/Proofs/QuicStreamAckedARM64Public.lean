import Proofs.QuicStreamAckedARM64Limit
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

def omitted (k : Public) :=
  (StreamAcknowledged.acknowledge k.ack k.intervals k.request.incoming).retransmit.head?

theorem skip_public (a : Invocation os) :
    (publicKey a.input).reset = skipped a := rfl

private theorem head_of_list {v : Option Interval} {rs : List Interval} (eq : v.toList = rs) :
    rs.head? = v := by rw [← eq];cases v <;> rfl

set_option maxHeartbeats 250000 in
private theorem phase_eq {m : Bytes} {p : Buffers} (a : Input m p) :
    omitted (publicKey a) = (phase m p).2 := by
  have eq := head_of_list a.stage.retry
  unfold acknowledged at eq
  simp only [omitted,publicKey]
  exact eq

theorem omitted_public (a : Invocation os) :
    omitted (publicKey a.input) = (phase (bytes a.initial.mem) (buffers a)).2 := by
  exact phase_eq a.input

def Visible (os : OS) (k : Public) (h : History) : Prop :=
  if k.reset then h = ⟨skipLog k.buffers k.request,[],[],[],[]⟩
  else
    match omitted k with
    | none => ∃ es, visibleMotion k os false es ∧
        h = ⟨leadLog os k false,es,[],[],localLog (returnTrace k.buffers)⟩
    | some r => ∃ es fs, visibleMotion k os true es ∧ lossLog k os r fs ∧
        h = ⟨leadLog os k true,es,retryLog k.buffers,fs,exitLog k.buffers⟩

theorem Visible.unique {k : Public} {h j : History} (x : Visible os k h) (y : Visible os k j) :
    h = j := by
  unfold Visible at x y
  split at x
  next yes => rw [if_pos yes] at y;exact x.trans y.symm
  next no =>
    rw [if_neg no] at y
    cases eq : omitted k with
    | none =>
      rw [eq] at x y
      obtain ⟨es,u,rfl⟩ := x
      obtain ⟨fs,v,rfl⟩ := y
      rw [StreamAdvance.ARM64.FullLog.unique u v]
    | some r =>
      rw [eq] at x y
      obtain ⟨es,fs,u,b,rfl⟩ := x
      obtain ⟨gs,hs,v,c,rfl⟩ := y
      rw [StreamAdvance.ARM64.FullLog.unique u v,b.unique c]

structure Completed (a : Invocation os) (z : Deployment l a) (h : History) (t : State) : Prop where
  path : Checked a z h t
  abi : Returned a t
  result : Registered.Outcome a.input (arena a t)
  trace : Visible os (publicKey a.input) h
  limit : h.count ≤ 2048 + 2448 * a.input.offsets.length

end Quic.StreamAcked.ARM64
