import Proofs.QuicOnStopSendingRISCV64Guard


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Marked (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  status : HasWord s 10 0
  state : HasWord s 9 a.b.state
  output : HasWord s 18 a.b.output
  errorCode : HasWord s 19 (BitVec.ofNat 64 a.input.errorCode.val)
  ptr : HasWord s 11 (pointer a.input)
  mask : HasWord s 5 (notify a.input)

def put56Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 60, 4, [(.write,loc,8)]⟩]

theorem put56 (e : Loaded load a) (k : Guarded a s 60) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put56Log a.b (location a.input 56)) s t ∧
      Guarded a t 64 ∧ bytes a t = written (bytes a s) (location a.input 56) (codeWord a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 56 (by decide) (by decide)
  have q := c.atPC e (off := 60) k.pc
  have allowed : canWrite a.b (location a.input 56) 8 :=
    ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩
  have step := one_store8 e q (by decide) (base := 11) (src := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (codeWord a.input) _ k.ptr k.errorCode 56 rfl rfl allowed f.aligned
  let t := storeStep load.actualEntry 60 s (a.physical (location a.input 56)) 8
    ((codeWord a.input).setWidth (8*8))
  have pt : At (a := a) load t 64 := step.2
  have mem : bytes a t = written (bytes a s) (location a.input 56) (codeWord a.input) :=
    store_bytes (s := s) e f.fit allowed (codeWord a.input)
  have frame := c.frame.word pt.frame allowed mem
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.sp.storeKeep⟩,?_,k.status.storeKeep,k.state.storeKeep,
    k.output.storeKeep,k.errorCode.storeKeep,k.ptr.storeKeep,k.mask.storeKeep⟩,mem⟩
  · have log : put56Log a.b (location a.input 56) =
        [observe (address load.actualEntry 60) 60 s] := by
      simp only [put56Log,observe,e.entry,e.width,reg11 k.ptr]
      rfl
    rw [log]
    exact step.1
  · rw [e.entry]
    exact pt.pc

def put64Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 64, 4, [(.write,loc,8)]⟩]

theorem put64 (e : Loaded load a) (k : Guarded a s 64) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put64Log a.b (location a.input 64)) s t ∧
      Guarded a t 68 ∧ bytes a t = written (bytes a s) (location a.input 64) (codeWord a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 64 (by decide) (by decide)
  have q := c.atPC e (off := 64) k.pc
  have allowed : canWrite a.b (location a.input 64) 8 :=
    ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩
  have step := one_store8 e q (by decide) (base := 11) (src := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (codeWord a.input) _ k.ptr k.errorCode 64 rfl rfl allowed f.aligned
  let t := storeStep load.actualEntry 64 s (a.physical (location a.input 64)) 8
    ((codeWord a.input).setWidth (8*8))
  have pt : At (a := a) load t 68 := step.2
  have mem : bytes a t = written (bytes a s) (location a.input 64) (codeWord a.input) :=
    store_bytes (s := s) e f.fit allowed (codeWord a.input)
  have frame := c.frame.word pt.frame allowed mem
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.sp.storeKeep⟩,?_,k.status.storeKeep,k.state.storeKeep,
    k.output.storeKeep,k.errorCode.storeKeep,k.ptr.storeKeep,k.mask.storeKeep⟩,mem⟩
  · have log : put64Log a.b (location a.input 64) =
        [observe (address load.actualEntry 64) 64 s] := by
      simp only [put64Log,observe,e.entry,e.width,reg11 k.ptr]
      rfl
    rw [log]
    exact step.1
  · rw [e.entry]
    exact pt.pc

def put48Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 92, 4, [(.write,loc,8)]⟩]

theorem put48 (e : Loaded load a) (k : Marked a s 92) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put48Log a.b (location a.input 48)) s t ∧
      Marked a t 96 ∧ bytes a t = written (bytes a s) (location a.input 48) (notify a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have q := c.atPC e (off := 92) k.pc
  have allowed : canWrite a.b (location a.input 48) 8 :=
    ⟨.inr (.inr rfl),f.aligned,.inr (.inl f.scope)⟩
  have step := one_store8 e q (by decide) (base := 11) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (notify a.input) _ k.ptr k.mask 48 rfl rfl allowed f.aligned
  let t := storeStep load.actualEntry 92 s (a.physical (location a.input 48)) 8
    ((notify a.input).setWidth (8*8))
  have pt : At (a := a) load t 96 := step.2
  have mem : bytes a t = written (bytes a s) (location a.input 48) (notify a.input) :=
    store_bytes (s := s) e f.fit allowed (notify a.input)
  have frame := c.frame.word pt.frame allowed mem
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes a t) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.sp.storeKeep⟩,?_,k.status.storeKeep,k.state.storeKeep,
    k.output.storeKeep,k.errorCode.storeKeep,k.ptr.storeKeep,k.mask.storeKeep⟩,mem⟩
  · have log : put48Log a.b (location a.input 48) =
        [observe (address load.actualEntry 92) 92 s] := by
      simp only [put48Log,observe,e.entry,e.width,reg11 k.ptr]
      rfl
    rw [log]
    exact step.1
  · rw [e.entry]
    exact pt.pc

end Quic.OnStopSending.RISCV64
