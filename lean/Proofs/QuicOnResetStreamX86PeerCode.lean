import Proofs.QuicOnResetStreamX86Active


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

def reloadLog (p : Buffers) : List Event :=
  [⟨p.entry + 67, 4, [(.read,p.output+8,8)]⟩,
   ⟨p.entry + 71, 3, []⟩,
   ⟨p.entry + 74, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 78, 3, []⟩]

theorem reload (e : Loaded load a) (k : Assessed a s 67)
    (h : CheckedLimits a.input (bytes s.mem)) :
    ∃ t, Runs a (reloadLog a.b) s t ∧ Active a t 81 ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have p20 := c.atPC (off := 67) pc
  let u21 := op488b7d08 s
  have r20 := site20 e p20
  have p21 : At a u21 71 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := op4801df u21
  have r21 := site21 e p21
  have p22 : At a u22 74 := by
    refine ⟨?_,c.live,c.frame⟩
    change u21.rip + 3 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  let u23 := op498b3424 u22
  have r22 := site22 e p22
  have p23 : At a u23 78 := by
    refine ⟨?_,c.live,c.frame⟩
    change u22.rip + 4 = _
    rw [p22.pc,BitVec.add_assoc]
    rfl
  have r23 := site23 e p23
  let t := op4801de u23
  have first : t.regs.rdi = pointer a.input := by
    change s.mem.readSize .q (s.regs.rbp+8) + s.regs.rbx = _
    rw [k.output,k.state,read_word _ _ (subvalid g.answer g.answerWords.2.1),h.offset,BitVec.add_comm]
    rfl
  have addr : u22.regs.r12 = a.b.request := k.inputAddr
  have second : t.regs.rsi = connection a.input := by
    change s.mem.readSize .q (s.regs.r12+0) + s.regs.rbx = _
    rw [k.inputAddr,k.state,show a.b.request + 0 = a.b.request by bv_omega,
      read_word _ _ (subvalid g.event g.requestWords.1),(Framed.requestSame e c.frame).connWord a.input g,
      BitVec.add_comm]
    rfl
  have run := ((r20.append r21).append r22).append r23
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    ?_,k.state,k.output,k.inputAddr,first,second⟩,rfl⟩
  · change Runs a ([observe s _] ++ [observe u21 _] ++ [observe u22 _] ++ [observe u23 _]) s t at run
    simp only [observe,List.cons_append,List.nil_append,p20.pc,p21.pc,p22.pc,p23.pc,
      Ea.addr,Ea.offset,Regs.get,Size.bytes,k.output,addr,
      show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
    exact run
  · change u23.rip+3 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl

def peerCodeLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 81, 5, [(.read,p.request+16,8)]⟩,
   ⟨p.entry + 86, 4, [(.write,loc,8)]⟩]

theorem peerCode (e : Loaded load a) (k : Active a s 81) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (peerCodeLog a.b (location a.input 56)) s t ∧
      Active a t 90 ∧ bytes t.mem = withCode a.input (bytes s.mem) := by
  have g := e.geometry
  have c := k.base
  have pc := k.pc
  have f := field a.input g nz 56 (by decide) (by decide)
  have inReq := Framed.requestSame e c.frame
  have read := codeRead a.input g inReq
  have fit := subvalid g.event g.maximum.1
  have p24 := c.atPC (off := 81) pc
  let u25 := op498b4c2410 s
  have r24 := site24 e p24
  have p25 : At a u25 86 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 5 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  have ptr : u25.regs.rdi = pointer a.input := k.ptr
  have dest : u25.regs.rdi + 56 = location a.input 56 := by rw [ptr]; rfl
  have value : u25.regs.rcx = codeWord a.input := by
    change s.mem.readSize .q (s.regs.r12 + 16) = _
    rw [k.inputAddr,read_word _ _ fit,read]
  have r25 := site25 e p25
  let t := op48894f38 u25
  have store : t.mem = s.mem.writeSize .q (location a.input 56) (codeWord a.input) := by rw [← dest,← value]; rfl
  have mem : bytes t.mem = written (bytes s.mem) (location a.input 56) (codeWord a.input) := by
    rw [store,store8_bytes _ _ _ f.fit]
  have frame := Framed.word e c.frame (.inl f.scope) store
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
    rw [mem]
    intro j hj
    exact (arena_preserves f.scope (g.stateApart (by simp)) (save_cell e j hj).read _ _).trans
      (c.spill j hj)
  have atT : t.rip = (buffers a).entry + BitVec.ofNat 64 90 := by
    change u25.rip + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  have run := (r24.append r25)
  refine ⟨t,?_,⟨⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    atT,k.state,k.output,k.inputAddr,k.ptr,k.owner⟩,mem⟩
  change Runs a ([observe s _] ++ [observe u25 _]) s t at run
  simp only [observe,List.cons_append,List.nil_append,p24.pc,p25.pc,
      Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
      Bool.false_eq_true,if_false,k.inputAddr,dest] at run
  exact run

end Quic.OnResetStream.X86_64
