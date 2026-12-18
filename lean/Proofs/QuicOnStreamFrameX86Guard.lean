import Proofs.QuicOnStreamFrameX86Bits


namespace Quic.OnStreamFrame.X86_64

open X86
open Quic.Baseline Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def guardLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 76, 3, []⟩,
   ⟨p.entry + 79, 8, [(.read, loc, 8)]⟩,
   ⟨p.entry + 87, 6, []⟩]

theorem guard (e : Loaded load a) (h : Resolved a s)
    (k : Tested a s 76) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (guardLog a.b (location a.input 48)) s t ∧
      Guarded a t (afterGuard a) ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have pc := k.pc
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have read := readFlags a.input f (mem := bytes s.mem) h.arena
  have p10 := c.atPC (off := 76) pc
  let u11 := op4c01fd s
  have r10 := site22 e p10
  have p11 : At a u11 79 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have ptr : u11.regs.rbp = pointer a.input := by
    change s.regs.rbp + s.regs.r15 = _
    rw [k.slot,k.state,BitVec.add_comm]; rfl
  let u12 := op48f7453000010000 u11
  have r11 := site23 e p11
  have p12 : At a u12 87 := by
    refine ⟨?_,c.live,c.frame⟩
    change u11.rip + 8 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  have r12 := site24 e p12
  have val : (s.mem.readSize .q (u11.regs.rbp + 48)) = flags a.input := by
    change s.mem.readSize .q (u11.regs.rbp + 48) = _
    rw [ptr]; exact (read_word _ _ f.fit).trans read
  have bit : Cc.ne.eval u12.flags = already a.input := by
    change Cc.ne.eval (Flags.logic .q ((s.mem.readSize .q (u11.regs.rbp + 48)) &&& 256) u11.undefBit.1 u11.flags) = _
    simp only [Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    rw [show ∀ a : Address, a &&& 18446744073709551615 = a from fun _ => BitVec.and_allOnes]
    have zero : flags a.input &&& 256#64 = 0#64 ↔ already a.input = false := test_done a.input
    rw [val]
    generalize flags a.input &&& 256#64 = x at zero ⊢
    generalize already a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  have run := ((r10.append r11).append r12)
  let t := {u12 with rip := (buffers a).entry + BitVec.ofNat 64 (afterGuard a)}
  have eq : op0f8580000000 u12 = t := by
    unfold op0f8580000000 t afterGuard
    rw [bit,p12.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 87 + 6 + 128 = a.b.entry+221 := by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,exit_pc e,if_true]
    split <;> first | rfl | rw [BitVec.add_assoc]; rfl
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.sp⟩,
    rfl,k.state,k.output,k.inputAddr,k.payload,k.stop,ptr⟩,rfl⟩
  change Runs a ([observe s _] ++ [observe u11 _] ++ [observe u12 _]) s t at run
  simp only [observe,List.cons_append,List.nil_append,p10.pc,p11.pc,p12.pc ,
    Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,ptr] at run
  exact run

end Quic.OnStreamFrame.X86_64
