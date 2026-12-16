import Proofs.QuicStreamAckedRISCV64Safe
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


def openTrace (p : Buffers) (k : Nat) := firstTrace p ++ fieldTrace p ++ testTrace p k

theorem open_safe (g : Geometry .linuxRV p) {k : Nat} (fit : k + 352 ≤ p.extent) :
    ∀ ev ∈ openTrace p k, allowed .linuxRV p ev := by
  intro ev seen
  simp only [openTrace,List.mem_append] at seen
  rcases seen with (before | fields) | test
  · exact firstSafe g ev before
  · exact fieldSafe g ev fields
  · exact testSafe g fit ev test

theorem start_run (e : Loaded l a) (present : Scratch a.initial) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (input a).stream) a.initial t ∧ Tested a t := by
  obtain ⟨s,enter,b⟩ := boot e present
  obtain ⟨u,parse,q⟩ := field_run e b
  obtain ⟨t,branch,r⟩ := test_run e q
  exact ⟨t,(enter.append parse).append branch,r⟩

theorem reset_run (e : Loaded l a) (h : Tested a s)
    (skip : skipped a = true) :
    let p := buffers a
    ∃ t, Steps p.entry (returnTrace p) s t ∧ Returned a t ∧
      View p (arena a t) (arena a a.initial) := by
  have pc := h.pc
  rw [skip,if_pos rfl] at pc
  obtain ⟨t,run,abi,mem⟩ := return_run e h.toControl pc (by
    intro q member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.scratch _ (by decide))
  refine ⟨t,run,abi,?_⟩
  unfold arena
  rw [mem]
  exact h.stackOnly.state e.geometry

theorem return_safe (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), allowed .linuxRV (buffers a) ev :=
  returnSafe e.geometry (by rw [buffer_entry e]; exact e.codeAligned)

end Quic.StreamAcked.RISCV64
