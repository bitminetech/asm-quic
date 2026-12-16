import Expected.QuicRefStreamARM64
import Proofs.QuicRefLostARM64Store
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




open Quic.HeapAlloc (readLE)
open Quic.RangesAdd (readWord)

theorem le16 (m : Memory) (v : Address) (fit : v.toNat + 2 ≤ 2^64) :
    (m.read16 v).toNat = readLE (bytes m) v.toNat 2 := by
  have next : (v + 1#64).toNat = v.toNat + 1 := by
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  rw [StreamDropRx.readLE_succ _ _ 1,StreamDropRx.readLE_succ _ _ 0]
  rw [show readLE (bytes m) (v.toNat+1+1) 0 = 0 by rfl,← next,bytes_address,bytes_address]
  simp only [Memory.read16,UInt8.toNat,BitVec.toNat_append,BitVec.add_zero]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (m.read8 v).isLt, Nat.shiftLeft_eq]
  omega

theorem frame_field (e : Loaded l a)
    (view : View (buffers a) (arena a s) (arena a a.initial)) {i w : Nat}
    (fit : i+w ≤ (buffers a).extent) (positive : 0 < w) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    v.toNat + w ≤ 2^64 ∧
    readLE (bytes s.mem) v.toNat w = readLE (arena a a.initial) i w := by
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
    s.mem.read16 v = BitVec.ofNat 16 (readLE (arena a a.initial) i 2) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  have eq : readLE (bytes s.mem) v.toNat 2 = (s.mem.read16 v).toNat := (le16 s.mem v room).symm
  rw [eq]
  simp

theorem state_read32 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+4 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    s.mem.read32 v = BitVec.ofNat 32 (readLE (arena a a.initial) i 4) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  have eq : readLE (bytes s.mem) v.toNat 4 = (s.mem.read32 v).toNat := Quic.HeapAlloc.ARM64.le32 s.mem v room
  rw [eq]
  simp

theorem state_read64 (h : View (buffers a) (arena a s) (arena a a.initial)) (e : Loaded l a) {i : Nat}
    (fit : i+8 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    s.mem.read64 v = BitVec.ofNat 64 (readLE (arena a a.initial) i 8) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e h fit (by decide)
  rw [← field]
  have eq : readLE (bytes s.mem) v.toNat 8 = (s.mem.read64 v).toNat := Quic.HeapAlloc.ARM64.le64 s.mem v room
  rw [eq]
  simp

def retireIndex (a : Invocation os) :=
  BitVec.ofNat 64 (readLE (arena a a.initial) ((input a).toNat+4) 4)

theorem retire_read (e : Loaded l a) (h : Gate a s) :
    (s.mem.read32 (frameRef a + 4)).setWidth 64 = retireIndex a := by
  have fit := ref_fit a
  have eq := state_read32 (i := (input a).toNat+4) (h.view e) e (by omega)
  have pos : (buffers a).state + BitVec.ofNat 64 ((input a).toNat+4) = frameRef a + 4 := by
    simp [frameRef,BitVec.ofNat_add,BitVec.add_assoc]
  dsimp only at eq
  rw [pos] at eq
  have bound := StreamDropRx.readLE_bound (arena a a.initial) ((input a).toNat+4) 4
  change _ < 2^32 at bound
  rw [eq]
  apply BitVec.eq_of_toNat_eq
  simp only [retireIndex,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]

end Quic.RefLost.ARM64
