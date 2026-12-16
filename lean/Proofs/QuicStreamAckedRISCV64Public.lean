import Proofs.QuicStreamAckedRISCV64Limit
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

def omitted (k : Public) :=
  (StreamAcknowledged.acknowledge k.ack k.intervals k.request.incoming).retransmit.head?

theorem skip_public (a : Invocation) :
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

theorem omitted_public (a : Invocation) :
    omitted (publicKey a.input) = (phase (bytes a a.initial) (buffers a)).2 := by
  exact phase_eq a.input

def Visible (k : Public) (h : History) : Prop :=
  if k.reset then h = ⟨skipLog k.buffers k.request,[],[],[],[]⟩
  else
    match omitted k with
    | none => ∃ es, visibleMotion k false es ∧
        h = ⟨leadLog k false,es,[],[],localLog (returnTrace k.buffers)⟩
    | some r => ∃ es fs, visibleMotion k true es ∧ lossLog k r fs ∧
        h = ⟨leadLog k true,es,retryLog k.buffers,fs,exitLog k.buffers⟩

theorem Visible.unique {k : Public} {h j : History} (x : Visible k h) (y : Visible k j) :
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
      rw [StreamAdvance.RISCV64.FullLog.unique u v]
    | some r =>
      rw [eq] at x y
      obtain ⟨es,fs,u,b,rfl⟩ := x
      obtain ⟨gs,hs,v,c,rfl⟩ := y
      rw [StreamAdvance.RISCV64.FullLog.unique u v,b.unique c]

structure Completed (a : Invocation) (z : Deployment l a) (h : History) (t : RAMMachine) : Prop where
  path : Checked a z h t
  abi : Returned a t
  result : Registered.Outcome a.input (arena a t)
  trace : Visible (publicKey a.input) h
  limit : h.count ≤ 2048 + 2448 * a.input.offsets.length

end Quic.StreamAcked.RISCV64
