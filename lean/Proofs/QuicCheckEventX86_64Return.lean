import Proofs.QuicCheckEventX86_64Enter

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

structure Returning (c : Call os) (v : Address) (s : Cpu) : Prop where
  kept : Kept c s
  running : s.ms = none
  sp : s.regs.rsp = c.d.a.sp-8
  amb : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s
  saved : ∀ r, HeapAlloc.X86_64.preserved r → s.regs.get r = c.s.regs.get r
  direction : s.flags.df = false
  zero : s.regs.rax = 0
  value : s.mem.readSize .q c.d.a.output = v

variable {v : Address}

open Quic.Vget.X86_64 (allOnes)

theorem link (f : Kept c s) : s.mem.readSize .q c.d.a.sp = c.d.a.ret := by
  rw [f.read64,c.link]
  intro i hi
  have z : os.profile.stack = 8 := by cases os <;> rfl
  have low := c.d.stack.1
  have high := c.d.stack.2
  have pos : (atByte c.d.a.sp i).toNat = c.d.a.sp.toNat + i := disp (by omega)
  have inStack : (c.d.a.stack os.profile).Contains (atByte c.d.a.sp i) := by
    change (c.d.a.sp-16).toNat ≤ _ ∧ _ < (c.d.a.sp-16).toNat + (16 + os.profile.stack)
    rw [frameBase c.d,pos];omega
  intro bad
  rcases bad with out|frame
  · exact c.d.disjoint _ (by simp) _ inStack out
  · have top : (atByte c.d.a.sp i).toNat < (c.d.a.sp-16).toNat + 16 := frame.2
    rw [pos,frameBase c.d] at top;omega

theorem exitRun (h : Returning c v s) (pc : s.rip = atByte c.d.a.entry 241) :
    ∃ t, Route c s [ev c.d.a 241,load c.d.a 245 c.d.a.sp 8] t ∧ Finished (model os) c t v := by
  let q : Cpu := {s with
    regs := {s.regs with rsp := c.d.a.sp}
    flags := Flags.add .q (c.d.a.sp-8) 8 s.flags
    rip := atByte c.d.a.entry 245}
  have a : Route c s [ev c.d.a 241] q := by
    refine quiet (i := 71) (op := ⟨.bin .add .q (.reg .rsp) (.imm 8),4⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [q,X86.step,Cpu.stopped,h.running,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.setRip,
      Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask,allOnes,Flags.addResult,h.sp,
      pc,atByte,BitVec.add_assoc];bv_omega
  let t := {q with regs := {q.regs with rsp := q.regs.rsp+8},rip := c.d.a.ret}
  have b : Route c q [load c.d.a 245 c.d.a.sp 8] t := by
    refine tick (s := q) (i := 72) (op := ⟨.ret,1⟩) (by decide) rfl h.running h.kept rfl rfl ?_ ?_
      (fun _ _ bad => by cases bad)
    · have target : q.mem.readSize .q q.regs.rsp = c.d.a.ret := link h.kept
      have ret := Vget.X86_64.ret q h.running (by rw [target];exact c.canonicalReturn)
      rw [target] at ret
      exact ret
    · intro x n eq
      change some (c.d.a.sp,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inr (.inl ⟨by cases os <;> rfl,rfl⟩)⟩
  have f : Frame c t := fun x a b => h.kept _ (fun bad => bad.elim a b)
  have height : t.regs.rsp = c.s.regs.rsp+8 := congrArg (· + 8) c.sp.symm
  refine ⟨_,a.append b,⟨h.running,rfl,height,h.amb,?_⟩,f,rfl,congrArg some h.zero,h.value⟩
  intro r hr
  apply Eq.trans _ (h.saved r hr)
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.CheckEvent.X86_64
