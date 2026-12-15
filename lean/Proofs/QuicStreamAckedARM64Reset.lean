import Proofs.QuicStreamAckedARM64Safe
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


def openTrace (p : Buffers) (k : Nat) := firstTrace p ++ fieldTrace p ++ testTrace p k

theorem open_safe (g : Geometry os.profile p) {k : Nat} (fit : k + 352 ≤ p.extent) :
    ∀ ev ∈ openTrace p k, allowed os.profile p ev := by
  intro ev seen
  simp only [openTrace,List.mem_append] at seen
  rcases seen with (before | fields) | test
  · exact firstSafe g ev before
  · exact fieldSafe g ev fields
  · exact testSafe g fit ev test

theorem start_run (e : Loaded l a) :
    let p := buffers a
    ∃ t, Steps p.entry (openTrace p (input a).stream) a.initial t ∧ Tested a t := by
  obtain ⟨s,enter,b⟩ := boot e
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
  obtain ⟨t,run,abi,mem⟩ := return_run e h.toControl pc
  refine ⟨t,run,abi,?_⟩
  unfold arena
  rw [mem]
  exact keep_state h.stackOnly e.geometry.stateValid fun _ st sp => e.geometry.stateApart _ st (stack_in sp)

theorem return_safe (e : Loaded l a) :
    ∀ ev ∈ returnTrace (buffers a), allowed os.profile (buffers a) ev :=
  returnSafe e.geometry

end Quic.StreamAcked.ARM64
