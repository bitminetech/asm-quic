import Expected.QuicRefStreamX86
import Proofs.QuicRefAckedX86Start
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


open Quic.HeapAlloc (readLE)
open Quic.RangesAdd (readWord)

theorem FindStart.view (h : FindStart a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

theorem FindStart.ref (h : FindStart a s) (e : Loaded l a) :
    s.mem.readSize .q (buffers a).request = input a := by
  simpa [input,refOffset] using input_read e.geometry h.stack 0 (by decide)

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

theorem FindStart.read16 (h : FindStart a s) (e : Loaded l a) {i : Nat}
    (fit : i+2 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    (s.mem.readSize .w v).setWidth 16 = BitVec.ofNat 16 (readLE (arena a a.initial) i 2) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e (h.view e) fit (by decide)
  rw [← field]
  have eq : readLE (bytes s.mem) v.toNat 2 = (s.mem.readSize .w v).toNat :=
    (Quic.HeapFree.X86_64.readN_le s.mem v 2 (by decide) room).1
  rw [eq]
  simp

theorem FindStart.read32 (h : FindStart a s) (e : Loaded l a) {i : Nat}
    (fit : i+4 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    (s.mem.readSize .d v).setWidth 32 = BitVec.ofNat 32 (readLE (arena a a.initial) i 4) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e (h.view e) fit (by decide)
  rw [← field]
  have eq : readLE (bytes s.mem) v.toNat 4 = (s.mem.readSize .d v).toNat :=
    (Quic.HeapFree.X86_64.readN_le s.mem v 4 (by decide) room).1
  rw [eq]
  simp

theorem FindStart.read64 (h : FindStart a s) (e : Loaded l a) {i : Nat}
    (fit : i+8 ≤ (buffers a).extent) :
    let v := (buffers a).state + BitVec.ofNat 64 i
    s.mem.readSize .q v = BitVec.ofNat 64 (readLE (arena a a.initial) i 8) := by
  intro v
  obtain ⟨room,field⟩ := frame_field e (h.view e) fit (by decide)
  rw [← field]
  have eq : readLE (bytes s.mem) v.toNat 8 = (s.mem.readSize .q v).toNat :=
    (Quic.HeapFree.X86_64.readN_le s.mem v 8 (by decide) room).1
  rw [eq]
  simp

end Quic.RefAcked.X86_64
