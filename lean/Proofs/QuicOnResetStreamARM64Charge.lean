import Proofs.QuicOnResetStreamARM64PeerCode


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

def chargeLog (p : Buffers) (sent counter : Address) : List Event :=
  [⟨p.entry + 112, 4, [(.read,sent,8)]⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, [(.read,counter,8)]⟩,
   ⟨p.entry + 124, 4, []⟩,
   ⟨p.entry + 128, 4, [(.write,counter,8)]⟩]

theorem charge (e : Loaded load a) (k : Active a s 112) (nz : (resolved a.input).offset ≠ 0)
    (finalSize : reg s 10 = sizeWord a.input) {m : Bytes}
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (creditArena a.input))
    (mem : bytes s.mem = withCode a.input m) :
    ∃ t, Runs a (chargeLog a.b (location a.input 312) (totalAddress a.input)) s t ∧
      Active a t 132 ∧ reg t 10 = sizeWord a.input ∧
      bytes t.mem = written (bytes s.mem) (totalAddress a.input) (newTotal a.input) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have d := deliveredCell a.input g nz
  have f := totalCell a.input g nz
  have read : wordAt (bytes s.mem) (location a.input 312) = deliveredWord a.input := by
    rw [mem]; exact deliveryRead a.input g nz same
  have amount : wordAt (bytes s.mem) (totalAddress a.input) = priorTotal a.input := by
    rw [mem]; exact totalRead a.input g nz same
  have p28 := c.atPC (off := 112) pc
  have src : reg s 22 + 312 = location a.input 312 := by
    change reg s 22 + 312 = _
    rw [k.ptr]; rfl
  let u29 := opf9409ec9 s
  have r28 := site28 e p28 (by rw [src]; exact Framed.read e c.frame _ _ (.inr (.inl d.hit)))
  have p29 : At a u29 116 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  let u30 := opcb090149 u29
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,c.live,c.frame⟩
    change u29.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have loadPtr : reg u30 23 + 2144 = totalAddress a.input := by
    change reg s 23 + 2144 = _
    rw [k.owner]; rfl
  let u31 := opf94432eb u30
  have r30 := site30 e p30 (by rw [loadPtr]; exact Framed.read e c.frame _ _ (.inr (.inl f.hit)))
  have p31 : At a u31 124 := by
    refine ⟨?_,c.live,c.frame⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  let u32 := op8b09016b u31
  have r31 := site31 e p31
  have p32 : At a u32 128 := by
    refine ⟨?_,c.live,c.frame⟩
    change u31.pc + 4 = _
    rw [p31.pc,BitVec.add_assoc]
    rfl
  have dest : reg u32 23 + 2144 = totalAddress a.input := by
    change reg s 23 + 2144 = _
    rw [k.owner]; rfl
  have r32 := site32 e p32 (by rw [dest]; exact Framed.write e c.frame _ _ (.inr (.inl f.hit)))
  have value : reg u32 11 = newTotal a.input := by
    change s.mem.read64 (reg u30 23 + 2144) + (reg s 10 - s.mem.read64 (reg s 22 + 312)) = _
    rw [loadPtr,src,read_word _ _ f.fit,read_word _ _ d.fit,amount,read,finalSize]
    rfl
  let t := opf90432eb u32
  have store : t.mem = s.mem.write64 (totalAddress a.input) (newTotal a.input) := by rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (totalAddress a.input) (newTotal a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.hit) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.hit (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.pc = (buffers a).entry + BitVec.ofNat 64 132 := by
    change u32.pc + 4 = _
    rw [p32.pc,BitVec.add_assoc]
    rfl
  have run := ((((r28.append r29).append r30).append r31).append r32)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,finalSize,mem⟩
  simp only [observe,List.cons_append,List.nil_append,src,loadPtr,dest] at run
  exact run

end Quic.OnResetStream.ARM64
