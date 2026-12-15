import Proofs.QuicStreamAckedARM64Store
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


def markedFlags (a : Invocation os) := flags a ||| 32
def markedHeader (a : Invocation os) :=
  readWord (arena a a.initial) ((input a).stream+200) ||| (1 <<< 63)

def putFlags (a : Invocation os) (m : Memory) :=
  m.write64 (streamPtr a + 48) (markedFlags a)

def putHeader (a : Invocation os) (m : Memory) :=
  m.write64 (streamPtr a + 200) (markedHeader a)

theorem mark_step (e : Loaded l a)
    (same : View (buffers a) (arena a s) (arena a a.initial)) (fin : (input a).fin ≠ 0) :
    let p := buffers a
    let m := putFlags a s.mem
    let u := putHeader a m
    MemoryFrame p.ram.Contains s.mem m ∧
    MemoryFrame p.ram.Contains m u ∧
    m.read64 (streamPtr a + 200) ||| 0x8000000000000000 = markedHeader a ∧
    View p (stateBytes (bytes u) p) (mark (arena a a.initial) (input a)) := by
  let p := buffers a
  let k := (input a).stream
  let mid := putFlags a s.mem
  let w₁ := Write.mk (k+48) 8 (flags a ||| 32).toNat
  have bound : k+200+8 ≤ p.extent := by have fit : k+352 ≤ p.extent := slot_fit a; omega
  obtain ⟨w,h⟩ := write_field e s.mem 48 (by decide) (markedFlags a)
  have intermediate : View p (stateBytes (bytes mid) p) (w₁.apply (arena a a.initial)) := by
    have v : stateBytes (bytes mid) p = w₁.apply (arena a s) := h
    rw [v]
    exact same.write _
  have read : mid.read64 (streamPtr a + 200) =
      readWord (arena a a.initial) (k+200) := by
    have eq := (intermediate.word bound).trans (header_after_flag _ _ _)
    apply BitVec.eq_of_toNat_eq
    rw [← eq,StreamAdvance.wordNat]
    rw [show streamPtr a + 200 = ptr p (k+200) from streamAddr a 200]
    exact read_arena mid e.geometry.stateValid bound
  obtain ⟨w',h'⟩ := write_field e mid 200 (by decide) (markedHeader a)
  refine ⟨w,w',?_,?_⟩
  · dsimp only
    rw [read]; rfl
  · unfold mark
    rw [if_neg fin]
    have final : stateBytes (bytes (putHeader a mid)) p =
        (Write.mk (k+200) 8 (readWord (arena a a.initial) (k+200) ||| (1 <<< 63)).toNat).apply
          (stateBytes (bytes mid) p) := h'
    rw [final]
    exact intermediate.write _

end Quic.StreamAcked.ARM64
