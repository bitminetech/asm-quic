import Proofs.QuicStreamAckedView
import Proofs.QuicStreamAckedRISCV64Fields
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

structure Control (a : Invocation) (s : RAMMachine) : Prop where
  sp : HasWord s 2 (frame (buffers a))
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) (bytes a s)
  writes : MemoryFrame (mutable .linuxRV (buffers a)) (bytes a a.initial) (bytes a s)

theorem Fields.control (h : Fields a s) : Control a s :=
  ⟨h.sp,h.fixed,h.saved,h.writes.weaken fun _ => Or.inr⟩

theorem Fields.view (h : Fields a s) (g : Geometry .linuxRV (buffers a)) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.writes.state g

theorem slot_fit (a : Invocation) : (input a).stream + 352 ≤ (buffers a).extent :=
  Input.slot_fit a.input

theorem streamAddr (a : Invocation) (d : Nat) :
    streamPtr a + BitVec.ofNat 64 d = ptr (buffers a) ((input a).stream+d) := by
  simp only [streamPtr,key,ptr,BitVec.add_assoc,BitVec.ofNat_add]

theorem stream_scope (e : Loaded l a) (d n : Nat) (fit : d+n ≤ 352) (pos : 0 < n) :
    inside (buffers a).ram (streamPtr a + BitVec.ofNat 64 d) n := by
  rw [streamAddr]
  exact inside_offset e.geometry.stateValid (d := (input a).stream + d)
    (by have := slot_fit a; change _ ≤ (buffers a).extent; omega) pos

theorem field_word (e : Loaded l a) {u : Bytes}
    (h : View (buffers a) (arena a s) u) (d : Nat) (fit : d+8 ≤ 352) :
    wordAt (bytes a s) (streamPtr a + BitVec.ofNat 64 d) =
      readWord u ((input a).stream+d) := by
  have bound : (input a).stream + d + 8 ≤ (buffers a).extent := by have := slot_fit a; omega
  rw [streamAddr,← h.word bound]
  rw [stateWord e.geometry _ bound,← StreamAdvance.wordNat]
  simp [arena]

end Quic.StreamAcked.RISCV64
