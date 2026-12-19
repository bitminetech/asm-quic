import Proofs.QuicTPWriteRISCV64Segment

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64

def slot (a : Invocation) (j : Nat) := a.physical (temp a.b j)

theorem temp_step (b : Buffers) (i j : Nat) :
    temp b (i+j) = temp b i + BitVec.ofNat 64 j := by
  rw [temp,temp,BitVec.add_assoc,← BitVec.ofNat_add]

theorem Loaded.slot_ne (e : Loaded l a) {j m : Nat} (hj : j < 192) (hm : m < 192)
    (neq : j ≠ m) : (slot a j).toNat ≠ (slot a m).toNat := by
  intro bad
  have step := e.inFrame (j := j) (n := 1) hj (by decide)
  have w : canWrite a.b (temp a.b j) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr step.1)⟩
  have eq : a.physical (temp a.b j) = a.physical (temp a.b m) := BitVec.eq_of_toNat_eq bad
  have alias : temp a.b j = temp a.b m := by
    simpa using e.writeInjective _ (temp a.b m) _ w 0 (by decide) (by simpa using eq)
  have jval := step.2
  have mval := (e.inFrame (j := m) (n := 1) hm (by decide)).2
  rw [alias,mval] at jval
  omega

theorem Loaded.slot_step (e : Loaded l a) {m : Nat} (fit : m+8 ≤ 192) (al : m % 8 = 0)
    (j : Nat) (hj : j < 8) : slot a m + BitVec.ofNat 64 j = slot a (m+j) := by
  unfold slot
  rw [temp_step, e.writeLinear _ _ (e.localSlot fit al).write j hj]

variable {i : Fin 3} {x : Address} {n : Nat} {p : StagePlan}

structure Locations (a : Invocation) (p : StagePlan) (n : Nat) : Prop where
  dest : ∀ j, p.material.physical j = slot a (112+n+j)
  leaf : ∀ j < 8+p.material.wire.length, p.leaf.physical + BitVec.ofNat 64 j = slot a (160+j)
  val : ∀ j < 8, p.data.valuePhysical + BitVec.ofNat 64 j = slot a (144+j)
  cap : ∀ j < 8, p.data.capacityPhysical + BitVec.ofNat 64 j = slot a (152+j)
  cur : ∀ j < 8, p.data.cursorPhysical + BitVec.ofNat 64 j = slot a (176+j)

theorem Segment.locations (h : Segment a s i n x p) (e : Loaded l a) (z : Environment a) :
    Locations a p n := by
  constructor
  · intro j
    rw [h.material,slot,temp_step a.b (112+n)]
    rfl
  · intro j hj
    have := h.size
    rw [h.physical,slot,temp_step a.b 160,z.contiguous j (by omega)]
  all_goals rw [h.data]
  · exact e.slot_step (m := 144) (by decide) (by decide)
  · exact e.slot_step (m := 152) (by decide) (by decide)
  · exact e.slot_step (m := 176) (by decide) (by decide)

def Outside (p : StagePlan) (q : Nat) : Prop :=
  (∀ k < p.material.wire.length, q ≠ (p.material.physical k).toNat) ∧
  (∀ k < 8+p.material.wire.length, q ≠ (p.leaf.physical + BitVec.ofNat 64 k).toNat) ∧
  (∀ k < 8, q ≠ (p.data.valuePhysical + BitVec.ofNat 64 k).toNat) ∧
  (∀ k < 8, q ≠ (p.data.capacityPhysical + BitVec.ofNat 64 k).toNat) ∧
  (∀ k < 8, q ≠ (p.data.cursorPhysical + BitVec.ofNat 64 k).toNat)

theorem Segment.free (h : Segment a s i n x p) (e : Loaded l a) (z : Environment a)
    (j : Nat) (hj : j < 112+n ∨ 136 ≤ j ∧ j < 144) : Outside p (slot a j).toNat := by
  have f := h.locations e z
  have := h.start
  have := h.size
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals intro m hm
  · rw [f.dest]
    exact e.slot_ne (by omega) (by omega) (by omega)
  · rw [f.leaf m hm]
    exact e.slot_ne (by omega) (by omega) (by omega)
  · rw [f.val m hm]
    exact e.slot_ne (by omega) (by omega) (by omega)
  · rw [f.cap m hm]
    exact e.slot_ne (by omega) (by omega) (by omega)
  · rw [f.cur m hm]
    exact e.slot_ne (by omega) (by omega) (by omega)

end Quic.TPWrite.RISCV64
