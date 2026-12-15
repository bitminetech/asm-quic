import Proofs.QuicStreamAckedX86Patch
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)


def putFlags (a : Invocation os) (m : Mem) := patchByte m (streamPtr a + 48) 32
def putHeader (a : Invocation os) (m : Mem) := patchByte m (streamPtr a + 200 + 7) 128

theorem mark_step (e : Loaded l a)
    (same : View (buffers a) (arena a s) (arena a a.initial)) (fin : (input a).fin ≠ 0) :
    let p := buffers a
    let m := putFlags a s.mem
    let u := putHeader a m
    MemoryFrame p.ram.Contains s.mem m ∧
    MemoryFrame p.ram.Contains m u ∧
    View p (stateBytes (bytes u) p) (mark (arena a a.initial) (input a)) := by
  let p := buffers a
  let k := (input a).stream
  let mid := putFlags a s.mem
  let w₁ := Write.mk (k+48) 8 (flags a ||| 32).toNat
  have bound : k+200+8 ≤ p.extent := by have fit : k+352 ≤ p.extent := slot_fit a; omega
  have low := patch_field e s.mem 48 (by decide) 32 32 0 (by decide) (by decide +kernel)
  dsimp only at low
  rw [show streamPtr a + BitVec.ofNat 64 48 + BitVec.ofNat 64 0 =
    streamPtr a + BitVec.ofNat 64 48 by simp,field_word e same 48 (by decide)] at low
  obtain ⟨w,h⟩ := low
  have intermediate : View p (stateBytes (bytes mid) p) (w₁.apply (arena a a.initial)) := by
    have v : stateBytes (bytes mid) p = w₁.apply (arena a s) := h
    rw [v]
    exact same.write _
  have read : mid.readSize .q (streamPtr a + 200) =
      readWord (arena a a.initial) (k+200) := by
    have eq := (intermediate.word bound).trans (header_after_flag _ _ _)
    apply BitVec.eq_of_toNat_eq
    rw [← eq,StreamAdvance.wordNat]
    rw [show streamPtr a + 200 = ptr p (k+200) from streamAddr a 200]
    exact read_arena mid e.geometry.stateValid bound
  have high := patch_field e mid 200 (by decide) (1 <<< 63) 128 7 (by decide) (by decide +kernel)
  dsimp only at high
  rw [show BitVec.ofNat 64 200 = (200 : Address) from rfl,read] at high
  obtain ⟨w',h'⟩ := high
  refine ⟨w,w',?_⟩
  · unfold mark
    rw [if_neg fin]
    have final : stateBytes (bytes (putHeader a mid)) p =
        (Write.mk (k+200) 8 (readWord (arena a a.initial) (k+200) ||| (1 <<< 63)).toNat).apply
          (stateBytes (bytes mid) p) := h'
    rw [final]
    exact intermediate.write _

end Quic.StreamAcked.X86_64
