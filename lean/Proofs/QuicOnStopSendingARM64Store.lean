import Proofs.QuicOnStopSendingARM64Guard


namespace Quic.OnStopSending.ARM64

open Arm64
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Marked (a : Invocation os) (s : State) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 off
  status : reg s 0 = 0
  state : reg s 19 = a.b.state
  output : reg s 20 = a.b.output
  errorCode : reg s 21 = BitVec.ofNat 64 a.input.errorCode.val
  ptr : reg s 10 = pointer a.input
  mask : reg s 9 = notify a.input

def put56Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 60, 4, [(.write,loc,8)]⟩]

theorem put56 (e : Loaded load a) (k : Guarded a s 60) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put56Log a.b (location a.input 56)) s t ∧
      Guarded a t 64 ∧ bytes t.mem = written (bytes s.mem) (location a.input 56) (codeWord a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 56 (by decide) (by decide)
  have q := c.atPC (off := 60) k.pc
  have dest : reg s 10 + 56 = location a.input 56 := by rw [k.ptr]; rfl
  let t := opf9001d55 s
  have step : Runs a _ s t := site15 e q (by rw [dest]; exact Framed.write e c.frame _ _ (.inr (.inl f.scope)))
  have store : t.mem = s.mem.write64 (location a.input 56) (codeWord a.input) := by
    unfold codeWord; rw [← dest,← k.errorCode]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 56) (codeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,
    ?_,k.status,k.state,k.output,k.errorCode,k.ptr,k.mask⟩,mem⟩
  · simp only [observe,dest] at step
    exact step
  · change s.pc+4 = _
    rw [q.pc,BitVec.add_assoc]
    rfl

def put64Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 64, 4, [(.write,loc,8)]⟩]

theorem put64 (e : Loaded load a) (k : Guarded a s 64) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put64Log a.b (location a.input 64)) s t ∧
      Guarded a t 68 ∧ bytes t.mem = written (bytes s.mem) (location a.input 64) (codeWord a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 64 (by decide) (by decide)
  have q := c.atPC (off := 64) k.pc
  have dest : reg s 10 + 64 = location a.input 64 := by rw [k.ptr]; rfl
  let t := opf9002155 s
  have step : Runs a _ s t := site16 e q (by rw [dest]; exact Framed.write e c.frame _ _ (.inr (.inl f.scope)))
  have store : t.mem = s.mem.write64 (location a.input 64) (codeWord a.input) := by
    unfold codeWord; rw [← dest,← k.errorCode]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 64) (codeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,
    ?_,k.status,k.state,k.output,k.errorCode,k.ptr,k.mask⟩,mem⟩
  · simp only [observe,dest] at step
    exact step
  · change s.pc+4 = _
    rw [q.pc,BitVec.add_assoc]
    rfl

def put48Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 88, 4, [(.write,loc,8)]⟩]

theorem put48 (e : Loaded load a) (k : Marked a s 88) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put48Log a.b (location a.input 48)) s t ∧
      Marked a t 92 ∧ bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have q := c.atPC (off := 88) k.pc
  have dest : reg s 10 + 48 = location a.input 48 := by rw [k.ptr]; rfl
  let t := opf9001949 s
  have step : Runs a _ s t := site22 e q (by rw [dest]; exact Framed.write e c.frame _ _ (.inr (.inl f.scope)))
  have store : t.mem = s.mem.write64 (location a.input 48) (notify a.input) := by
    rw [← dest,← k.mask]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,
    ?_,k.status,k.state,k.output,k.errorCode,k.ptr,k.mask⟩,mem⟩
  · simp only [observe,dest] at step
    exact step
  · change s.pc+4 = _
    rw [q.pc,BitVec.add_assoc]
    rfl

end Quic.OnStopSending.ARM64
