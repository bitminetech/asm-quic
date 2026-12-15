import Proofs.QuicStreamAckedRISCV64Store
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


def markedFlags (a : Invocation) := flags a ||| 32
def markedHeader (a : Invocation) :=
  readWord (arena a a.initial) ((input a).stream+200) ||| (1 <<< 63)

def putFlags (a : Invocation) (m : Bytes) :=
  written m (streamPtr a + 48) (markedFlags a)

def putHeader (a : Invocation) (m : Bytes) :=
  written m (streamPtr a + 200) (markedHeader a)

theorem mark_step (e : Loaded l a)
    (same : View (buffers a) (arena a s) (arena a a.initial)) (fin : (input a).fin ≠ 0) :
    let p := buffers a
    let m := putFlags a (bytes a s)
    let u := putHeader a m
    MemoryFrame p.ram.Contains (bytes a s) m ∧
    MemoryFrame p.ram.Contains m u ∧
    wordAt m (streamPtr a + 200) ||| 0x8000000000000000 = markedHeader a ∧
    View p (stateBytes u p) (mark (arena a a.initial) (input a)) := by
  let p := buffers a
  let k := (input a).stream
  let mid := putFlags a (bytes a s)
  let w₁ := Write.mk (k+48) 8 (flags a ||| 32).toNat
  have bound : k+200+8 ≤ p.extent := by have fit : k+352 ≤ p.extent := slot_fit a; omega
  obtain ⟨w,h⟩ := write_field e (bytes a s) 48 (by decide) (markedFlags a)
  have intermediate : View p (stateBytes mid p) (w₁.apply (arena a a.initial)) := by
    have v : stateBytes mid p = w₁.apply (arena a s) := h
    rw [v]
    exact same.write _
  have read : wordAt mid (streamPtr a + 200) =
      readWord (arena a a.initial) (k+200) := by
    have eq := (intermediate.word bound).trans (header_after_flag _ _ _)
    apply BitVec.eq_of_toNat_eq
    rw [← eq,StreamAdvance.wordNat]
    rw [show streamPtr a + 200 = ptr p (k+200) from streamAddr a 200]
    rw [stateWord e.geometry _ bound,← StreamAdvance.wordNat]
    simp [p]
  obtain ⟨w',h'⟩ := write_field e mid 200 (by decide) (markedHeader a)
  refine ⟨w,w',?_,?_⟩
  · dsimp only
    rw [read]; rfl
  · unfold mark
    rw [if_neg fin]
    have final : stateBytes (putHeader a mid) p =
        (Write.mk (k+200) 8 (readWord (arena a a.initial) (k+200) ||| (1 <<< 63)).toNat).apply
          (stateBytes mid p) := h'
    rw [final]
    exact intermediate.write _

end Quic.StreamAcked.RISCV64
