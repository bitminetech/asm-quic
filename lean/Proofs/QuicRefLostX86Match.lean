import Proofs.QuicRefLostX86Start
import Proofs.QuicRefLostX86Reader
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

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

theorem field_pos (p : Buffers) (q : Address) (n : Nat) :
    p.state + q + BitVec.ofNat 64 n = p.state + BitVec.ofNat 64 (q.toNat + n) := by
  simp [BitVec.ofNat_add,BitVec.add_assoc]

theorem FindStart.matchesKey (h : FindStart a s) (e : Loaded l a) :
    Corresponds (RefStream.X86_64.input s) a.input.key := by
  let p := buffers a
  let y := a.input.key
  have head : 1480 ≤ (buffers a).extent := a.input.header
  have fit := ref_fit a
  have tab : s.mem.readSize .q (p.state + 928) = y.table :=
    state_read64 (h.view e) e (i := 928) (by omega)
  have cnt : s.mem.readSize .q (p.state + 936) = y.count :=
    state_read64 (h.view e) e (i := 936) (by omega)
  have idx : (s.mem.readSize .d (p.state + input a + 4)).setWidth 32 = y.index := by
    erw [field_pos p (input a) 4]
    exact state_read32 (h.view e) e (i := (input a).toNat+4) (by omega)
  have gen : (s.mem.readSize .w (p.state + input a + 2)).setWidth 16 = y.refGeneration := by
    erw [field_pos p (input a) 2]
    exact state_read16 (h.view e) e (i := (input a).toNat+2) (by omega)
  have used (ok : y.index.toNat < y.count.toNat) :
      (s.mem.readSize .d (p.state + y.slotOffset + 4)).setWidth 32 = y.used := by
    have room : y.slotOffset.toNat + 352 ≤ (buffers a).extent := (a.input.slot_fit ok).1
    erw [field_pos p y.slotOffset 4]
    exact state_read32 (h.view e) e (i := y.slotOffset.toNat+4) (by omega)
  have ver (ok : y.index.toNat < y.count.toNat) :
      (s.mem.readSize .w (p.state + y.slotOffset)).setWidth 16 = y.generation := by
    have room : y.slotOffset.toNat + 352 ≤ (buffers a).extent := (a.input.slot_fit ok).1
    have eq := state_read16 (h.view e) e (i := y.slotOffset.toNat) (by omega)
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using eq
  simp only [RefStream.X86_64.input,RefStream.X86_64.slotAddr,RefStream.X86_64.table,
    RefStream.X86_64.count,RefStream.X86_64.index,RefStream.X86_64.refAddr,
    RefStream.X86_64.refOffset,h.state,h.arg,h.ref e]
  rw [tab,cnt,idx,gen]
  exact ⟨rfl,rfl,rfl,rfl,used,fun ok _ => ver ok,rfl⟩

theorem FindStart.size (h : FindStart a s) (e : Loaded l a) :
    RefStream.X86_64.stateSize s = (buffers a).extent := by
  have head : 1480 ≤ (buffers a).extent := a.input.header
  have read := state_read64 (h.view e) e (i := 0) (by omega)
  have size : readLE (arena a a.initial) 0 8 = (buffers a).extent := a.input.sizeWord
  have pos : (buffers a).state.toNat + (buffers a).extent ≤ 2^64 := e.geometry.stateValid
  have lt := StreamDropRx.readLE_bound (arena a a.initial) 0 8
  have state := h.state
  dsimp only at read
  rw [show (buffers a).state + BitVec.ofNat 64 0 = (buffers a).state from BitVec.add_zero _] at read
  rw [RefStream.X86_64.stateSize,state,read,BitVec.toNat_ofNat]
  omega

end Quic.RefLost.X86_64
