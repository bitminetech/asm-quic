import Proofs.QuicOnResetStreamARM64Charge


namespace Quic.OnResetStream.ARM64

open Arm64
open Quic.Baseline Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def sizeStoreLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 132, 4, [(.write,loc,8)]⟩]

theorem sizeStore (e : Loaded load a) (k : Active a s 132)
    (nz : (resolved a.input).offset ≠ 0)
    (value : reg s 10 = sizeWord a.input) :
    ∃ t, Runs a (sizeStoreLog a.b (location a.input 312)) s t ∧ Active a t 136 ∧
      bytes t.mem = written (bytes s.mem) (location a.input 312) (sizeWord a.input) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := deliveredCell a.input g nz
  have src : reg s 22 + 312 = location a.input 312 := by rw [k.ptr]; rfl
  have dest := src
  have p33 := c.atPC (off := 132) pc
  have r33 := site33 e p33 (by rw [dest]; exact Framed.write e c.frame _ _ (.inr (.inl f.hit)))
  let t := opf9009eca s
  have store : t.mem = s.mem.write64 (location a.input 312) (sizeWord a.input) := by rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 312) (sizeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.hit) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.hit (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.pc = (buffers a).entry + BitVec.ofNat 64 136 := by
    change s.pc + 4 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have run := r33
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,mem⟩
  simp only [observe,List.cons_append,List.nil_append,dest] at run
  exact run

def signalLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 136, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 152, 4, [(.write,loc,8)]⟩]

theorem signal (e : Loaded load a) (k : Active a s 136)
    (nz : (resolved a.input).offset ≠ 0)
    (read : wordAt (bytes s.mem) (location a.input 48) = flags a.input) :
    ∃ t, Runs a (signalLog a.b (location a.input 48)) s t ∧ Active a t 156 ∧
      bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := field a.input g nz 48 (by decide) (by decide)
  have src : reg s 22 + 48 = location a.input 48 := by rw [k.ptr]; rfl
  have p34 := c.atPC (off := 136) pc
  let u35 := opf9401ac9 s
  have r34 := site34 e p34 (by rw [src]; exact Framed.read e c.frame _ _ (.inr (.inl f.scope)))
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := opd280210a u35
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,c.frame⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  let u37 := opaa0a0129 u36
  have r36 := site36 e p36
  have p37 : At a u37 148 := by
    refine ⟨?_,c.live,c.frame⟩
    change u36.pc + 4 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  let u38 := op927df929 u37
  have r37 := site37 e p37
  have p38 : At a u38 152 := by
    refine ⟨?_,c.live,c.frame⟩
    change u37.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have dest : reg u38 22 + 48 = location a.input 48 := src
  have value : reg u38 9 = notify a.input := by
    change (s.mem.read64 (reg s 22+48) ||| 264) &&& (-5#64) = _
    rw [src,read_word _ _ f.fit,read]
    rfl
  have r38 := site38 e p38 (by rw [dest]; exact Framed.write e c.frame _ _ (.inr (.inl f.scope)))
  let t := opf9001ac9 u38
  have store : t.mem = s.mem.write64 (location a.input 48) (notify a.input) := by rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 48) (notify a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.pc = (buffers a).entry + BitVec.ofNat 64 156 := by
    change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have run := ((((r34.append r35).append r36).append r37).append r38)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,mem⟩
  simp only [observe,List.cons_append,List.nil_append,src,dest] at run
  exact run

end Quic.OnResetStream.ARM64
