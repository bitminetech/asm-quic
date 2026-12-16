import Proofs.QuicRefAckedARM64Reader
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




open Quic.HeapAlloc (readLE)
open Quic.RangesAdd (readWord)

theorem field_pos (p : Buffers) (q : Address) (n : Nat) :
    p.state + q + BitVec.ofNat 64 n = p.state + BitVec.ofNat 64 (q.toNat + n) := by
  simp [BitVec.ofNat_add,BitVec.add_assoc]

theorem FindStart.matchesKey (h : FindStart a s) (e : Loaded l a) :
    Corresponds (RefStream.ARM64.input s) a.input.key := by
  let p := buffers a
  let y := a.input.key
  have head : 1480 ≤ (buffers a).extent := a.input.header
  have fit := ref_fit a
  have tab : s.mem.read64 (p.state + 928) = y.table :=
    h.read64 e (i := 928) (by omega)
  have cnt : s.mem.read64 (p.state + 936) = y.count :=
    h.read64 e (i := 936) (by omega)
  have idx : s.mem.read32 (p.state + input a + 4) = y.index := by
    erw [field_pos p (input a) 4]
    exact h.read32 e (i := (input a).toNat+4) (by omega)
  have gen : s.mem.read16 (p.state + input a + 2) = y.refGeneration := by
    erw [field_pos p (input a) 2]
    exact h.read16 e (i := (input a).toNat+2) (by omega)
  have used (ok : y.index.toNat < y.count.toNat) :
      s.mem.read32 (p.state + y.slotOffset + 4) = y.used := by
    have room : y.slotOffset.toNat + 352 ≤ (buffers a).extent := (a.input.slot ok).1
    erw [field_pos p y.slotOffset 4]
    exact h.read32 e (i := y.slotOffset.toNat+4) (by omega)
  have ver (ok : y.index.toNat < y.count.toNat) :
      s.mem.read16 (p.state + y.slotOffset) = y.generation := by
    have room : y.slotOffset.toNat + 352 ≤ (buffers a).extent := (a.input.slot ok).1
    have eq := h.read16 e (i := y.slotOffset.toNat) (by omega)
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using eq
  have st : RefStream.ARM64.state s = p.state := h.state
  have off : RefStream.ARM64.refOffset s = input a := by
    have arg : RefStream.ARM64.refWord s = p.request := h.arg
    rw [RefStream.ARM64.refOffset,arg]
    exact h.ref e
  simp only [RefStream.ARM64.input,RefStream.ARM64.slotAddr,RefStream.ARM64.table,
    RefStream.ARM64.count,RefStream.ARM64.index,RefStream.ARM64.refAddr,off,st]
  rw [tab,cnt,idx,gen]
  exact ⟨rfl,rfl,rfl,rfl,used,fun ok _ => ver ok,rfl⟩

theorem FindStart.size (h : FindStart a s) (e : Loaded l a) :
    RefStream.ARM64.stateSize s = (buffers a).extent := by
  have head : 1480 ≤ (buffers a).extent := a.input.header
  have read := h.read64 e (i := 0) (by omega)
  have size : readLE (arena a a.initial) 0 8 = (buffers a).extent := a.input.heap.sizeWord
  have pos : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
  have lt := StreamDropRx.readLE_bound (arena a a.initial) 0 8
  have state : RefStream.ARM64.state s = (buffers a).state := h.state
  dsimp only at read
  rw [show (buffers a).state + BitVec.ofNat 64 0 = (buffers a).state from BitVec.add_zero _] at read
  rw [RefStream.ARM64.stateSize,state,read,BitVec.toNat_ofNat]
  omega

end Quic.RefAcked.ARM64
