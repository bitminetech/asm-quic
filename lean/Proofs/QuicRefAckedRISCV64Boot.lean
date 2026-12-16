import Proofs.QuicRefAckedRISCV64Return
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


theorem input_read {m t : Bytes} (g : Geometry .linuxRV p)
    (h : MemoryFrame (p.stackWrite .linuxRV).Contains m t)
    (off : Nat) (fit : off + 8 ≤ 8) :
    wordAt t (p.request + BitVec.ofNat 64 off) =
      RangesAdd.readWord m (p.request.toNat + off) := by
  have nat := offset_nat g.inputValid fit (by decide : 0 < 8)
  change (p.request + BitVec.ofNat 64 off).toNat = p.request.toNat + off at nat
  have valid : p.request.toNat + 8 ≤ 2^64 := g.inputValid
  have repr (v : Address) : BitVec.ofNat 64 v.toNat = v := by simp
  rw [wordAt, nat, ← repr (RangesAdd.readWord m (p.request.toNat + off)), StreamAdvance.wordNat]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDrop.readLE_agree
  intro i hi
  have same : (p.request + BitVec.ofNat 64 off + BitVec.ofNat 64 i).toNat =
      p.request.toNat + off + i := by
    rw [BitVec.toNat_add, nat, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [← same]
  exact h _ (g.inputApart _ (offset_in g.inputValid
    (inside_offset g.inputValid fit (by decide : 0 < 8)) hi))

structure Boot (a : Invocation) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (address (buffers a).entry 22)
  sp : HasWord s 2 (frame (buffers a))
  state : HasWord s 10 (buffers a).state
  arg : HasWord s 11 (buffers a).request
  fixed : Fixed a s
  scratch : Scratch s
  spills : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

theorem boot (e : Loaded l a) (present : Scratch a.initial) :
    ∃ s, Steps (buffers a).entry (firstTrace (buffers a)) a.initial s ∧ Boot a s := by
  obtain ⟨spills,writes⟩ := saved e.geometry a.initial (bytes a a.initial)
  obtain ⟨s,path,pc,bank,mem⟩ := first_run e present
  rw [← mem] at spills writes
  rw [← buffer_entry e] at path
  exact ⟨s,path,by rw [buffer_entry e]; exact pc.pc,bank.sp,bank.r10,bank.r11,pc.frame,bank.scratch,spills,writes⟩

def frameRef (a : Invocation) := (buffers a).state + input a

def tag (a : Invocation) := arena a a.initial (input a).toNat

theorem ref_fit (a : Invocation) : (input a).toNat + 16 ≤ (buffers a).extent :=
  a.input.ref_fit

theorem ref_nat (e : Loaded l a) : (frameRef a).toNat = (buffers a).state.toNat + (input a).toNat := by
  have h := e.geometry.stateValid
  change (buffers a).state.toNat + (buffers a).extent ≤ 2^64 at h
  have f := ref_fit a
  unfold frameRef
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem ref_scope (e : Loaded l a) (d n : Nat) (fit : d+n ≤ 16) (pos : 0 < n) :
    inside (buffers a).ram (frameRef a + BitVec.ofNat 64 d) n := by
  have f := ref_fit a
  have v := e.geometry.stateValid
  have shift : frameRef a + BitVec.ofNat 64 d = (buffers a).state + BitVec.ofNat 64 ((input a).toNat + d) := by
    simp [frameRef,BitVec.ofNat_add,BitVec.add_assoc]
  rw [shift]
  all_goals
    exact inside_offset v (by change (input a).toNat + d + n ≤ (buffers a).extent; omega) pos

end Quic.RefAcked.RISCV64
