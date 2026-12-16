import Expected.QuicRefAckedRISCV64
import Proofs.QuicRefAckedRISCV64Det
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



open Quic.StreamAcked.Registered (Path Forced)
variable {z : Deployment l a} {u : RAMMachine}


def Visible (k : Public) (h : History) : Prop :=
  let p := k.buffers
  let r := k.frame
  let lead := prefixTrace p r k.tag
  let lookup := RefStream.Registered.trace .linuxRV
  match k.route with
  | .ignored => h = .ignored (openTrace p r k.tag ++ returnTrace p)
  | .stale key => h = .stale lead (lookup key) (selectTrace p ++ returnTrace p)
  | .reset key mark => h = .reset lead (lookup key) (resetTrace p r)
      (StreamResetAcked.Registered.trace .linuxRV mark) (returnTrace p)
  | .stream key info => ∃ log, StreamAcked.RISCV64.Visible info log ∧
      h = .stream lead (lookup key) (streamTrace p r) log (backTrace p ++ returnTrace p)

theorem Visible.unique {k : Public} {h j : History} (x : Visible k h) (y : Visible k j) :
    h = j := by
  unfold Visible at x y
  dsimp only at x y
  cases route : k.route <;> rw [route] at x y
  all_goals first | exact x.trans y.symm | skip
  obtain ⟨l,vis,rfl⟩ := x
  obtain ⟨m,other,rfl⟩ := y
  rw [vis.unique other]

theorem expose (a : Invocation) :
    publicKey .linuxRV a.input =
      ⟨buffers a,frameRef a,tag a,
        if tag a = 2 ∨ tag a = 7 then
          if answer a = 0 then .stale (lookupKey a)
          else if tag a = 7 then .reset (lookupKey a) (markKey a)
          else .stream (lookupKey a) (streamKey a.input (streamLayout .linuxRV (buffers a)) (packet a))
        else .ignored⟩ := by
  rfl

theorem stream_layout (e : Loaded l a) (d : Children l) :
    streamBuffers d (buffers a) = streamLayout .linuxRV (buffers a) := by
  unfold streamBuffers streamLayout
  rw [(bound_calls e d).dest,(bound_calls e d).ret]

/-- Keep the route match abstract when eliminating a completed run. -/
structure TraceEvidence (k : Public) (h : History) : Prop where
  visible : Visible k h

structure Completed (a : Invocation) (z : Deployment l a) (log : History) (t : RAMMachine) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (arena a t)
  trace : TraceEvidence (publicKey .linuxRV a.input) log
  limit : log.count ≤ 2176 + 2448 * a.input.offsets.length

end Quic.RefAcked.RISCV64
