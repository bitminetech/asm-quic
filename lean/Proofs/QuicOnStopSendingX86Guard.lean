import Proofs.QuicOnStopSendingX86Bits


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

def guardLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 28, 3, []⟩,
   ⟨p.entry + 31, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 35, 6, []⟩,
   ⟨p.entry + 41, 2, []⟩]

theorem guard (e : Loaded load a) (h : Resolved a s)
    (k : Tested a s 28) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (guardLog a.b (location a.input 48)) s t ∧
      Guarded a t (afterGuard a) ∧ bytes t.mem = bytes s.mem := by
  have c := k.base
  have pc := k.pc
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have read := readFlags a.input f (mem := bytes s.mem) h.arena
  have p10 := c.atPC (off := 28) pc
  let u11 := op4801d9 s
  have r10 := site10 e p10
  have p11 : At a u11 31 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p10.pc,BitVec.add_assoc]
    rfl
  have ptr : u11.regs.rcx = pointer a.input := by
    change s.regs.rcx + s.regs.rbx = _
    rw [k.slot,k.state,BitVec.add_comm]; rfl
  let u12 := op488b5130 u11
  have r11 := site11 e p11
  have p12 : At a u12 35 := by
    refine ⟨?_,c.live,c.frame⟩
    change u11.rip + 4 = _
    rw [p11.pc,BitVec.add_assoc]
    rfl
  let u13 := opf7c200080000 u12
  have r12 := site12 e p12
  have p13 : At a u13 41 := by
    refine ⟨?_,c.live,c.frame⟩
    change u12.rip + 6 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  have r13 := site13 e p13
  have val : u12.regs.rdx = flags a.input := by
    change s.mem.readSize .q (u11.regs.rcx + 48) = _
    rw [ptr]; exact (read_word _ _ f.fit).trans read
  have bit : Cc.ne.eval u13.flags = already a.input := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d u12.regs.rdx &&& 2048)
      u12.undefBit.1 u12.flags) = _
    rw [test_ne _ _ _ _ (by decide)]
    have zero : flags a.input &&& 2048#64 = 0#64 ↔ already a.input = false := test_reset a.input
    rw [val]
    generalize flags a.input &&& 2048#64 = x at zero ⊢
    generalize already a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  have run := (((r10.append r11).append r12).append r13)
  let t := {u13 with rip := (buffers a).entry + BitVec.ofNat 64 (afterGuard a)}
  have eq : op752b u13 = t := by
    unfold op752b t afterGuard
    rw [bit,p13.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 41 + 2 + 43 = a.b.entry+86 := by
      rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,exit_pc e,if_true]
    split <;> first | rfl | rw [BitVec.add_assoc]; rfl
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,fun _ _ => rfl,c.spill,c.live,c.ambient,c.r13,c.r14,c.r15,c.sp⟩,
    rfl,k.status,k.state,k.output,k.errorCode,ptr,val⟩,rfl⟩
  change Runs a ([observe s _] ++ [observe u11 _] ++ [observe u12 _] ++ [observe u13 _]) s t at run
  simp only [observe,List.cons_append,List.nil_append,p10.pc,p11.pc,p12.pc,p13.pc,
    Ea.addr,Ea.offset,Regs.get,Size.bytes,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,ptr] at run
  exact run

end Quic.OnStopSending.X86_64
