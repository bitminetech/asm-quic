import Proofs.QuicOnResetStreamX86PeerCode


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

def chargeLog (p : Buffers) (sent counter : Address) : List Event :=
  [⟨p.entry + 90, 5, [(.read,p.request+24,8)]⟩,
   ⟨p.entry + 95, 3, []⟩,
   ⟨p.entry + 98, 7, [(.read,sent,8)]⟩,
   ⟨p.entry + 105, 7, [(.read,counter,8),(.write,counter,8)]⟩]

theorem charge (e : Loaded load a) (k : Active a s 90) (nz : (resolved a.input).offset ≠ 0)
    {m : Bytes}
    (same : PeerStream.Registered.Agree a.b.extent (view m a.b.state) (creditArena a.input))
    (mem : bytes s.mem = withCode a.input m) :
    ∃ t, Runs a (chargeLog a.b (location a.input 312) (totalAddress a.input)) s t ∧
      Active a t 112 ∧ t.regs.rax = sizeWord a.input ∧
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
  have p26 := c.atPC (off := 90) pc
  let u27 := op498b442418 s
  have r26 := site26 e p26
  have p27 : At a u27 95 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p26.pc,BitVec.add_assoc]
    rfl
  let u28 := op4889c1 u27
  have r27 := site27 e p27
  have p28 : At a u28 98 := by
    refine ⟨?_,c.live,c.frame⟩
    change u27.rip + 3 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  have src : u28.regs.rdi + 312 = location a.input 312 := by
    change s.regs.rdi + 312 = _
    rw [k.ptr]; rfl
  let u29 := op482b8f38010000 u28
  have r28 := site28 e p28
  have p29 : At a u29 105 := by
    refine ⟨?_,c.live,c.frame⟩
    change u28.rip + 7 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have dest : u29.regs.rsi + 2144 = totalAddress a.input := by
    change s.regs.rsi + 2144 = _
    rw [k.owner]; rfl
  have r29 := site29 e p29
  have finalSize : u29.regs.rax = sizeWord a.input := by
    change s.mem.readSize .q (s.regs.r12+24) = _
    rw [k.inputAddr,read_word _ _ g.sizeCell.fit,sizeRead a.input g (Framed.requestSame e c.frame)]
  have value : s.mem.readSize .q (u29.regs.rsi+2144) + u29.regs.rcx = newTotal a.input := by
    change s.mem.readSize .q (u29.regs.rsi+2144) +
      (u29.regs.rax - s.mem.readSize .q (u28.regs.rdi+312)) = _
    rw [dest,src,read_word _ _ f.fit,read_word _ _ d.fit,amount,read,finalSize]
    rfl
  let t := op48018e60080000 u29
  have store : t.mem = s.mem.writeSize .q (totalAddress a.input) (newTotal a.input) := by rw [← value,← dest]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (totalAddress a.input) (newTotal a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.hit) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.hit (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.rip = (buffers a).entry + BitVec.ofNat 64 112 := by
    change u29.rip + 7 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  have run := (((r26.append r27).append r28).append r29)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,finalSize,mem⟩
  change Runs a ([observe s _] ++ [observe u27 _] ++ [observe u28 _] ++ [observe u29 _]) s t at run
  simp only [observe,List.cons_append,List.nil_append,p26.pc,p27.pc,p28.pc,p29.pc,
      Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false,k.inputAddr,src,dest] at run
  exact run

end Quic.OnResetStream.X86_64
