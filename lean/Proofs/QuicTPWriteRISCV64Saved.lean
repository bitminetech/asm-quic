import Proofs.QuicTPWriteRISCV64Chain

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

def Spilled (a : Invocation) (s t : RAMMachine) :=
  ∀ i < 13, ∀ j < 8, t.mem[(slot a (8 * i+j)).toNat]? =
    some ((savedWords s i >>> (8 * j)).setWidth 8)

theorem Loaded.saveByte (e : Loaded l a) (s : RAMMachine) (n : Nat) (hn : n ≤ 13)
    (i : Nat) (hi : i < n) (j : Nat) (hj : j < 8) :
    (savedState a s n).mem[(slot a (8 * i+j)).toNat]? =
      some ((savedWords s i >>> (8 * j)).setWidth 8) := by
  induction n with
  | zero => omega
  | succ n ih =>
    let q := put (savedState a s n) .nextPC (savePC (a.b.child .integer) n+2)
    change (patchWord q (slot a (8*n)) (savedWords s n)).mem[_]? = _
    by_cases hit : i = n
    · subst i
      rw [← e.slot_step (m := 8*n) (by omega) (by omega) j hj]
      exact patchWord_byte _ _ _ _ hj
    · rw [patchWord_outside]
      · exact ih (by omega) (by omega)
      intro b hb
      rw [e.slot_step (m := 8*n) (by omega) (by omega) b hb]
      exact e.slot_ne (by omega) (by omega) (by omega)

theorem AfterLength.spilled (h : AfterLength a s key v t) (e : Loaded l a) :
    Spilled a s t := by
  intro i hi j hj
  rw [h.mem,patchWord_outside]
  · exact e.saveByte _ _ (by decide) _ hi _ hj
  intro b hb
  rw [← e.writeLinear _ _ (e.localSlot (j := 136) (by decide) (by decide)).write b hb,
    ← temp_step]
  exact e.slot_ne (m := 136+b) (by omega) (by omega) (by omega)

theorem StageResult.spilled {u : RAMMachine} {i : Fin 3} {n : Nat}
    (h : StageResult a t u i n) (spill : Spilled a s t) : Spilled a s u := by
  intro m hm j hj
  rw [h.stable _ (.inl (by omega)),spill m hm j hj]

structure Assembled (a : Invocation) (s t : RAMMachine) (bs : List (BitVec 8)) : Prop where
  frame : PlatformFrame a t
  pc : t.regs.get? .PC = some (capacityPC (a.b.child .integer) 0)
  sp : t.regs.get? .x2 = some (frameBase a.b)
  dst : t.regs.get? .x10 = some (cursor a.b bs.length)
  cap : t.regs.get? .x19 = some 17
  out : t.regs.get? .x20 = some (field .linuxRV a.b 32)
  spilled : Spilled a s t
  small : bs.length ≤ 24
  pos : 0 < bs.length

theorem Chain.done {p : CallPlan} (h : Chain a key v p) (e : Loaded l a) (z : Environment a)
    (w : AfterLength a s key v (widthReturn p.width)) :
    Assembled a s (stageDone (a.b.child .integer) 2 (p.stage 2)) (assembled p.stage) := by
  have f := (h 0).result e z
  have g := (h 1).result e z
  have r := (h 2).result e z
  have size : (assembled p.stage).length = stageOffset p 2 + (p.stage 2).material.wire.length := by
    rw [assembled,List.length_append,List.length_append]
    rfl
  refine ⟨r.frame,r.pc,r.sp.trans (g.sp.trans (f.sp.trans w.sp)),?_,
    r.cap.trans (g.cap.trans (f.cap.trans w.cap)),r.out.trans (g.out.trans (f.out.trans w.out)),
    r.spilled (g.spilled (f.spilled (w.spilled e))),?_,?_⟩
  · rw [size]; exact r.dst
  · rw [size]; have := (h 2).start; have := (h 2).size; omega
  · have pos : 0 < (p.stage 2).material.wire.length := by
      rw [(h 2).material]
      exact (wireValid (h 2).valid).1
    rw [size]; omega

end Quic.TPWrite.RISCV64
