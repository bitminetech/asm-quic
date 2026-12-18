import Proofs.QuicOnResetStreamX86Charge


namespace Quic.OnResetStream.X86_64

open X86
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def sizeStoreLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 112, 7, [(.write,loc,8)]⟩]

theorem sizeStore (e : Loaded load a) (k : Active a s 112)
    (nz : (resolved a.input).offset ≠ 0)
    (value : s.regs.rax = sizeWord a.input) :
    ∃ t, Runs a (sizeStoreLog a.b (location a.input 312)) s t ∧ Active a t 119 ∧
      bytes t.mem = written (bytes s.mem) (location a.input 312) (sizeWord a.input) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := deliveredCell a.input g nz
  have src : s.regs.rdi + 312 = location a.input 312 := by rw [k.ptr]; rfl
  have dest := src
  have p30 := c.atPC (off := 112) pc
  have r30 := site30 e p30
  let t := op48898738010000 s
  have store : t.mem = s.mem.writeSize .q (location a.input 312) (sizeWord a.input) := by rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 312) (sizeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.hit) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.hit (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.rip = (buffers a).entry + BitVec.ofNat 64 119 := by
    change s.rip + 7 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have run := r30
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,mem⟩
  change Runs a ([observe s _]) s t at run
  simp only [observe,List.cons_append,List.nil_append,p30.pc,
      Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false,dest] at run
  exact run

def signalLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 119, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 123, 6, []⟩,
   ⟨p.entry + 129, 4, []⟩,
   ⟨p.entry + 133, 4, [(.write,loc,8)]⟩]

theorem signal (e : Loaded load a) (k : Active a s 119)
    (nz : (resolved a.input).offset ≠ 0)
    (read : wordAt (bytes s.mem) (location a.input 48) = flags a.input) :
    ∃ t, Runs a (signalLog a.b (location a.input 48)) s t ∧ Active a t 137 ∧
      bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := field a.input g nz 48 (by decide) (by decide)
  have src : s.regs.rdi + 48 = location a.input 48 := by rw [k.ptr]; rfl
  have p31 := c.atPC (off := 119) pc
  let u32 := op488b4730 s
  have r31 := site31 e p31
  have p32 : At a u32 123 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  let u33 := op480d08010000 u32
  have r32 := site32 e p32
  have p33 : At a u33 129 := by
    refine ⟨?_,c.live,c.frame⟩
    change u32.rip + 6 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  let u34 := op4883e0fb u33
  have r33 := site33 e p33
  have p34 : At a u34 133 := by
    refine ⟨?_,c.live,c.frame⟩
    change u33.rip + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have dest : u34.regs.rdi + 48 = location a.input 48 := src
  have value : u34.regs.rax = notify a.input := by
    change (s.mem.readSize .q (s.regs.rdi+48) ||| 264) &&& (-5#64) = _
    rw [src,read_word _ _ f.fit,read]
    rfl
  have r34 := site34 e p34
  let t := op48894730 u34
  have store : t.mem = s.mem.writeSize .q (location a.input 48) (notify a.input) := by rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.rip = (buffers a).entry + BitVec.ofNat 64 137 := by
    change u34.rip + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  have run := (((r31.append r32).append r33).append r34)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,mem⟩
  change Runs a ([observe s _] ++ [observe u32 _] ++ [observe u33 _] ++ [observe u34 _]) s t at run
  simp only [observe,List.cons_append,List.nil_append,p31.pc,p32.pc,p33.pc,p34.pc,
      Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false,src,dest] at run
  exact run

end Quic.OnResetStream.X86_64
