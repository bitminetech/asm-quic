import Proofs.QuicConnDeadlineX86_64Admit
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)


structure Preserved (c : Call os) (s : Cpu) : Prop where
  mem : Kept c s
  live : s.ms = none
  conn : s.regs.rbx = c.d.conn
  node : s.regs.rbp = c.d.node
  wake : s.regs.r12 = c.d.wake
  ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient c.s
  r13 : s.regs.r13 = c.s.regs.r13
  r14 : s.regs.r14 = c.s.regs.r14
  r15 : s.regs.r15 = c.s.regs.r15
  savedr12 : s.mem.readSize .q (c.d.base+24) = c.s.regs.r12
  savedrbp : s.mem.readSize .q (c.d.base+32) = c.s.regs.rbp
  savedrbx : s.mem.readSize .q (c.d.base+40) = c.s.regs.rbx
  savedret : s.mem.readSize .q (c.d.base+48) = c.d.ret

structure Flow (c : Call os) (s : Cpu) (pc value : Address) : Prop extends Preserved c s where
  pc : s.rip = pc
  sp : s.regs.rsp = c.d.base+8
  current : s.mem.readSize .q c.d.wake = value

structure Back (c : Call os) (s : Cpu) (pc value : Address) : Prop extends Flow c s pc value where
  zero : s.regs.rax = 0

variable {j : Fin 8} {time prior : Address}

theorem effect (r : Ready c j time prior s) (inv : Invocation (wake os) c.d j time prior s t) :
    MemoryFrame c.d.output.Contains s.mem t.mem ∧
    t.mem.readSize .q c.d.wake = WakeAt.deadline time prior := by
  have x : WakeAt.X86_64.input s = time := by unfold WakeAt.X86_64.input;rw [r.input,r.read]
  have y : WakeAt.X86_64.current s = prior := by unfold WakeAt.X86_64.current;rw [r.output,r.current]
  have out := inv.out
  change t.mem = (if WakeAt.X86_64.input s < WakeAt.X86_64.current s then
    s.mem.writeSize .q s.regs.rsi _ else s.mem) ∧
    _ ∧ t.mem.readSize .q s.regs.rsi =
    WakeAt.deadline (WakeAt.X86_64.input s) (WakeAt.X86_64.current s) at out
  rw [r.output,x,y] at out
  refine ⟨?_,out.2.2⟩
  rw [out.1]
  split
  · exact MemoryFrame.word _ _ _ (fun i hi => member c.loans.wake hi)
  · exact MemoryFrame.refl _ _

theorem returned (r : Ready c j time prior s) (k : Preserved c s)
    (inv : Invocation (wake os) c.d j time prior s t) :
    Back c t (c.d.resume os.profile j) (WakeAt.deadline time prior) := by
  obtain ⟨changeMem,result⟩ := effect r inv
  have kept : Kept c t := k.mem.trans (changeMem.weaken (fun _ hit => .inr hit))
  have stackSize : c.d.stack.size = 56 := by cases os <;> rfl
  have same (i : Nat) (hi : i+8 ≤ 56) :
      t.mem.readSize .q (atByte c.d.base i) = s.mem.readSize .q (atByte c.d.base i) := by
    apply changeMem.read64
    intro b hb
    unfold atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.loans.outOfStack (by rw [stackSize];omega)
  obtain ⟨pc,sp,live,regs,ambient⟩ := inv.abi
  refine ⟨⟨⟨kept,live,?_,?_,?_,?_,?_,?_,?_,(same 24 (by decide)).trans k.savedr12,
    (same 32 (by decide)).trans k.savedrbp,
    (same 40 (by decide)).trans k.savedrbx,
    (same 48 (by decide)).trans k.savedret⟩,
    pc.trans (resumeEq c.d j),?_,result⟩,Option.some.inj inv.zero⟩
  all_goals
    change WakeAt.X86_64.nonvolatile t = WakeAt.X86_64.nonvolatile s at regs
    change WakeAt.X86_64.ambient t = WakeAt.X86_64.ambient s at ambient
    simp only [WakeAt.X86_64.nonvolatile,WakeAt.X86_64.ambient,Prod.mk.injEq] at regs ambient
  · exact regs.1.trans k.conn
  · exact regs.2.1.trans k.node
  · exact regs.2.2.1.trans k.wake
  · refine Eq.trans ?_ k.ambient
    simp only [HeapFree.X86_64.ambient,ambient.1,ambient.2.1,ambient.2.2.1,ambient.2.2.2.1,
      ambient.2.2.2.2.1,ambient.2.2.2.2.2]
  · exact regs.2.2.2.1.trans k.r13
  · exact regs.2.2.2.2.1.trans k.r14
  · exact regs.2.2.2.2.2.trans k.r15
  · exact sp.trans (congrArg (· + 8) r.sp)

theorem callWake (r : Ready c j time prior s) (k : Preserved c s) :
    ∃ t, Route c s (c.d.events os.profile j time prior) t ∧
      Back c t (c.d.resume os.profile j) (WakeAt.deadline time prior) := by
  obtain ⟨t,inv⟩ := entered r
  exact ⟨t,.child inv,returned r k inv⟩

end Quic.ConnDeadline.X86_64
