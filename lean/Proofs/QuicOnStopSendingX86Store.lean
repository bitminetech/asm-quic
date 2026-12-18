import Proofs.QuicOnStopSendingX86Guard


namespace Quic.OnStopSending.X86_64

open X86
open Quic.Baseline Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Marked (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  base : Epilogue a (bytes s.mem) s
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 off
  status : s.regs.rax = 0
  state : s.regs.rbx = a.b.state
  output : s.regs.rbp = a.b.output
  errorCode : s.regs.r12 = BitVec.ofNat 64 a.input.errorCode.val
  ptr : s.regs.rcx = pointer a.input
  mask : s.regs.rdx = notify a.input

def put56Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 43, 4, [(.write,loc,8)]⟩]

theorem put56 (e : Loaded load a) (k : Guarded a s 43) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put56Log a.b (location a.input 56)) s t ∧
      Guarded a t 47 ∧ bytes t.mem = written (bytes s.mem) (location a.input 56) (codeWord a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 56 (by decide) (by decide)
  have q := c.atPC (off := 43) k.pc
  have dest : s.regs.rcx + 56 = location a.input 56 := by rw [k.ptr]; rfl
  let t := op4c896138 s
  have step : Runs a _ s t := site14 e q
  have store : t.mem = s.mem.writeSize .q (location a.input 56) (codeWord a.input) := by
    unfold codeWord; rw [← dest,← k.errorCode]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 56) (codeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    ?_,k.status,k.state,k.output,k.errorCode,k.ptr,k.mask⟩,mem⟩
  · simp only [observe,q.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,dest] at step
    exact step
  · change s.rip+4 = _
    rw [q.pc,BitVec.add_assoc]
    rfl

def put64Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 47, 4, [(.write,loc,8)]⟩]

theorem put64 (e : Loaded load a) (k : Guarded a s 47) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put64Log a.b (location a.input 64)) s t ∧
      Guarded a t 51 ∧ bytes t.mem = written (bytes s.mem) (location a.input 64) (codeWord a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 64 (by decide) (by decide)
  have q := c.atPC (off := 47) k.pc
  have dest : s.regs.rcx + 64 = location a.input 64 := by rw [k.ptr]; rfl
  let t := op4c896140 s
  have step : Runs a _ s t := site15 e q
  have store : t.mem = s.mem.writeSize .q (location a.input 64) (codeWord a.input) := by
    unfold codeWord; rw [← dest,← k.errorCode]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 64) (codeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    ?_,k.status,k.state,k.output,k.errorCode,k.ptr,k.mask⟩,mem⟩
  · simp only [observe,q.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,dest] at step
    exact step
  · change s.rip+4 = _
    rw [q.pc,BitVec.add_assoc]
    rfl

def put48Log (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 70, 4, [(.write,loc,8)]⟩]

theorem put48 (e : Loaded load a) (k : Marked a s 70) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (put48Log a.b (location a.input 48)) s t ∧
      Marked a t 74 ∧ bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
  have c := k.base
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have q := c.atPC (off := 70) k.pc
  have dest : s.regs.rcx + 48 = location a.input 48 := by rw [k.ptr]; rfl
  let t := op48895130 s
  have step : Runs a _ s t := site20 e q
  have store : t.mem = s.mem.writeSize .q (location a.input 48) (notify a.input) := by
    rw [← dest,← k.mask]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (e.geometry.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    ?_,k.status,k.state,k.output,k.errorCode,k.ptr,k.mask⟩,mem⟩
  · simp only [observe,q.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,dest] at step
    exact step
  · change s.rip+4 = _
    rw [q.pc,BitVec.add_assoc]
    rfl

end Quic.OnStopSending.X86_64
