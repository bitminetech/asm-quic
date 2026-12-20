import Expected.QuicRefStreamRV
import Proofs.QuicRefLostRISCV64Store
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




open Quic.HeapAlloc (readLE)
open Quic.RangesAdd (readWord)

theorem frame_field (e : Loaded l a)
    (view : View (buffers a) (arena a s) (arena a a.initial)) {i w : Nat}
    (fit : i+w ≤ (buffers a).extent) (positive : 0 < w) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    v.toNat + w ≤ 2^64 ∧
    readLE (bytes a s) v.toNat w = readLE (arena a a.initial) i w := by
  let p := buffers a
  have pos : (p.state + BitVec.ofNat 64 i).toNat = p.state.toNat + i :=
    offset_nat e.geometry.stateValid fit positive
  have bound : p.state.toNat + p.extent ≤ 2^64 := e.geometry.stateValid
  intro v
  rw [show v.toNat = _ from pos]
  refine ⟨by rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left fit _) bound,?_⟩
  apply StreamDrop.readLE_agree
  intro j hj
  rw [Nat.add_assoc]
  exact view _ (by omega)

theorem state_read16 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+2 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 2 = BitVec.ofNat 16 (readLE (arena a a.initial) i 2) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 2 room]
  simp

theorem state_read32 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+4 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 4 = BitVec.ofNat 32 (readLE (arena a a.initial) i 4) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 4 room]
  simp

theorem state_read64 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+8 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 8 = BitVec.ofNat 64 (readLE (arena a a.initial) i 8) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 8 room]
  simp

open Sail.ConcurrencyInterfaceV1.PreSail

def retireIndex (a : Invocation) :=
  BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat+8) 8)

theorem retire_read (e : Loaded l a) (h : Gate a s) :
    mappedBytes (mapping a s) (frameRef a + 8) 8 = retireIndex a := by
  have fit := ref_fit a
  have eq := state_read64 (i := (input a).toNat+8) (h.view e) e (by omega)
  have pos : (buffers a).state + BitVec.ofNat 64 ((input a).toNat+8) = frameRef a + 8 := by
    simp [frameRef,BitVec.ofNat_add,BitVec.add_assoc]
  dsimp only at eq
  rw [pos] at eq
  exact eq

end Quic.RefLost.RISCV64
