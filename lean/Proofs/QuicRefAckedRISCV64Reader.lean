import Expected.QuicRefStreamRV
import Proofs.QuicRefAckedRISCV64Start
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




open Quic.HeapAlloc (readLE)
open Quic.RangesAdd (readWord)

theorem FindStart.view (h : FindStart a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.stack.state e.geometry

theorem FindStart.ref (h : FindStart a s) (e : Loaded l a) :
    mappedBytes (mapping a s) (buffers a).request 8 = input a := by
  have rd : wordAt (bytes a s) (buffers a).request = input a := by
    simpa [input,refOffset] using input_read e.geometry h.stack 0 (by decide)
  rw [← rd]
  apply BitVec.eq_of_toNat_eq
  rw [mapped_readLE a s (buffers a).request 8 e.geometry.inputValid]
  exact (Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8)).symm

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

theorem FindStart.read16 (h : FindStart a s) (e : Loaded l a) {i : Nat}
    (fit : i+2 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 2 = BitVec.ofNat 16 (readLE (arena a a.initial) i 2) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e (h.view e) fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 2 room]
  simp

theorem FindStart.read32 (h : FindStart a s) (e : Loaded l a) {i : Nat}
    (fit : i+4 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 4 = BitVec.ofNat 32 (readLE (arena a a.initial) i 4) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e (h.view e) fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 4 room]
  simp

theorem FindStart.read64 (h : FindStart a s) (e : Loaded l a) {i : Nat}
    (fit : i+8 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    mappedBytes (mapping a s) v 8 = BitVec.ofNat 64 (readLE (arena a a.initial) i 8) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e (h.view e) fit (by decide)
  rw [← field]
  rw [← mapped_readLE a s v 8 room]
  simp

end Quic.RefAcked.RISCV64
