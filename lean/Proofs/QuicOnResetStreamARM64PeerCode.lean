import Proofs.QuicOnResetStreamARM64Active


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

def peerCodeLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 104, 4, [(.read,p.request+16,16)]⟩,
   ⟨p.entry + 108, 4, [(.write,loc,8)]⟩]

theorem peerCode (e : Loaded load a) (k : Active a s 104) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (peerCodeLog a.b (location a.input 56)) s t ∧
      Active a t 112 ∧ reg t 10 = sizeWord a.input ∧ bytes t.mem = withCode a.input (bytes s.mem) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := field a.input g nz 56 (by decide) (by decide)
  have inReq := Framed.requestSame e c.frame
  have read := codeRead a.input g inReq
  have fit := subvalid g.event g.maximum.1
  have p26 := c.atPC (off := 104) pc
  let u27 := opa9412aa9 s
  have r26 := site26 e p26 (by rw [k.inputAddr]; exact Framed.read e c.frame _ _ (.inl g.maximum.1))
    (by rw [k.inputAddr,BitVec.add_assoc]; exact Framed.read e c.frame _ _ (.inl g.sizeCell.hit))
  have p27 : At a u27 108 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u27 22 = pointer a.input := k.ptr
  have dest : reg u27 22 + 56 = location a.input 56 := by rw [ptr]; rfl
  have value : reg u27 9 = codeWord a.input := by
    change s.mem.read64 (reg s 21 + 16) = _
    rw [k.inputAddr,read_word _ _ fit,read]
  have r27 := site27 e p27 (by rw [dest]; exact Framed.write e c.frame _ _ (.inr (.inl f.scope)))
  have finalSize : reg u27 10 = sizeWord a.input := by
    change s.mem.read64 (reg s 21+16+8) = _
    rw [k.inputAddr,BitVec.add_assoc]
    change s.mem.read64 (a.b.request+24) = _
    rw [read_word _ _ g.sizeCell.fit,sizeRead a.input g inReq]
  let t := opf9001ec9 u27
  have store : t.mem = s.mem.write64 (location a.input 56) (codeWord a.input) := by rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 56) (codeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.pc = (buffers a).entry + BitVec.ofNat 64 112 := by
    change u27.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have run := (r26.append r27)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,finalSize,mem⟩
  simp only [observe,List.cons_append,List.nil_append,k.inputAddr,dest] at run
  exact run

end Quic.OnResetStream.ARM64
