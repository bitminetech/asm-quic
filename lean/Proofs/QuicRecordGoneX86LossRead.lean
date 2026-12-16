import Proofs.QuicRecordGoneX86Choose
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


theorem asByte (b : BitVec 8) :
    b.setWidth 64 &&& 255 = b.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h : i < 8
  · have bit : (255#64).getLsbD i = true := by
      have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [bit]
  · simp [BitVec.getLsbD_setWidth,BitVec.getLsbD_of_ge b i (by omega)]

theorem loss_byte (e : Loaded l a) {i : Nat}
    (mode : (req a).acknowledged = false) (res : Resident a.input) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a s)) :
    s.mem.readSize .b (recordPtr a + 18) &&& 255 = pn a := by
  let p := buffers a
  let v := recordPtr a + 18
  have bound : (req a).record+128 ≤ p.extent := a.input.valid.2.2.2.2.2.2.2.1.2
  have off : (req a).record+18+1 ≤ p.extent := by omega
  have pos : v.toNat = p.state.toNat + ((req a).record + 18) := by
    have recNat : (record a).toNat = (req a).record := record_nat _ _
    change (p.state + record a + 18).toNat = _
    have eq : p.state + record a + 18 = p.state + BitVec.ofNat 64 ((req a).record+18) := by
      rw [← recNat,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc];rfl
    rw [eq];exact offset_nat e.geometry.stateValid off (by decide : 0 < 1)
  have b : s.mem.readSize .b v = (s.mem.read v).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  have val : (arena a s ((req a).record+18)).toNat = (pn a).toNat :=
    (loss_space a.input res mode prev).trans (index_eq _ _).symm
  change (bytes s.mem (p.state.toNat + ((req a).record + 18))).toNat = _ at val
  rw [← pos,bytes_address] at val
  rw [b,asByte]
  change (s.mem.read v).setWidth 64 = _
  have eq : (s.mem.read v).toNat = (pn a).toNat := val
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,eq,Nat.mod_eq_of_lt (pn a).isLt]

end Quic.RecordGone.X86_64