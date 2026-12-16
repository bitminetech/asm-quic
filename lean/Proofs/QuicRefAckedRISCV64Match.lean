import Proofs.QuicRefAckedRISCV64Reader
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

def findCall (a : Invocation) (s : RAMMachine) : RefStream.RISCV64.CallState :=
  let p := buffers a
  ⟨s,childEntry p .find,p.state,p.extent,p.request,p.arg .linuxRV,
    a.physical (p.arg .linuxRV),linkPC p .find⟩

theorem field_pos (p : Buffers) (q : Address) (n : Nat) :
    p.state + q + BitVec.ofNat 64 n = p.state + BitVec.ofNat 64 (q.toNat + n) := by
  simp [BitVec.ofNat_add,BitVec.add_assoc]

theorem FindStart.matchesKey (h : FindStart a s) (e : Loaded l a) :
    Corresponds (RefStream.RISCV64.inputFrom (findCall a s) (mapping a s)) a.input.key := by
  let p := buffers a
  let y := a.input.key
  have head : 1480 ≤ (buffers a).extent := a.input.header
  have fit := ref_fit a
  have tab : mappedBytes (mapping a s) (p.state + 928) 8 = y.table :=
    h.read64 e (i := 928) (by omega)
  have cnt : mappedBytes (mapping a s) (p.state + 936) 8 = y.count :=
    h.read64 e (i := 936) (by omega)
  have idx : mappedBytes (mapping a s) (p.state + input a + 4) 4 = y.index := by
    erw [field_pos p (input a) 4]
    exact h.read32 e (i := (input a).toNat+4) (by omega)
  have gen : mappedBytes (mapping a s) (p.state + input a + 2) 2 = y.refGeneration := by
    erw [field_pos p (input a) 2]
    exact h.read16 e (i := (input a).toNat+2) (by omega)
  have used (ok : y.index.toNat < y.count.toNat) :
      mappedBytes (mapping a s) (p.state + y.slotOffset + 4) 4 = y.used := by
    have room : y.slotOffset.toNat + 352 ≤ (buffers a).extent := (a.input.slot ok).1
    erw [field_pos p y.slotOffset 4]
    exact h.read32 e (i := y.slotOffset.toNat+4) (by omega)
  have ver (ok : y.index.toNat < y.count.toNat) :
      mappedBytes (mapping a s) (p.state + y.slotOffset) 2 = y.generation := by
    have room : y.slotOffset.toNat + 352 ≤ (buffers a).extent := (a.input.slot ok).1
    have eq := h.read16 e (i := y.slotOffset.toNat) (by omega)
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using eq
  simp only [RefStream.RISCV64.inputFrom,findCall,h.ref e]
  rw [tab,cnt,idx,gen]
  exact ⟨rfl,rfl,rfl,rfl,used,fun ok _ => ver ok,rfl⟩

end Quic.RefAcked.RISCV64
