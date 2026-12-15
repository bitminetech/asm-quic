import Proofs.QuicConnDeadlineARM64Admit
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)


structure Preserved (c : Call os) (s : State) : Prop where
  mem : Kept c s
  live : s.status = .Running
  conn : reg s 19 = c.d.conn
  node : reg s 20 = c.d.node
  wake : reg s 21 = c.d.wake
  vector : s.vregs = c.s.vregs
  saved18 : s.regs.read 18 = c.s.regs.read 18
  high : ∀ i : BitVec 5, 23 ≤ i.toNat → i ≠ 29 → i ≠ 30 → s.regs.read i = c.s.regs.read i
  saved29 : s.mem.read64 (c.d.base+0) = reg c.s 29
  saved30 : s.mem.read64 (c.d.base+8) = c.d.ret
  saved19 : s.mem.read64 (c.d.base+16) = reg c.s 19
  saved20 : s.mem.read64 (c.d.base+24) = reg c.s 20
  saved21 : s.mem.read64 (c.d.base+32) = reg c.s 21
  saved22 : s.mem.read64 (c.d.base+40) = reg c.s 22

structure Flow (c : Call os) (s : State) (pc value : Address) : Prop extends Preserved c s where
  pc : s.pc = pc
  sp : s.sp = c.d.base
  current : s.mem.read64 c.d.wake = value

structure Back (c : Call os) (s : State) (pc value : Address) : Prop extends Flow c s pc value where
  zero : reg s 0 = 0

variable {j : Fin 8} {time prior : Address}

theorem effect (r : Ready c j time prior s) (inv : Invocation (wake os) c.d j time prior s t) :
    MemoryFrame c.d.output.Contains s.mem t.mem ∧
    t.mem.read64 c.d.wake = WakeAt.deadline time prior := by
  have x : WakeAt.ARM64.input s = time := by unfold WakeAt.ARM64.input;rw [r.input,r.read]
  have y : WakeAt.ARM64.current s = prior := by unfold WakeAt.ARM64.current;rw [r.output,r.current]
  have out := inv.out
  change t.mem = (if WakeAt.ARM64.input s < WakeAt.ARM64.current s then
    s.mem.write64 (WakeAt.ARM64.outputPtr s) _ else s.mem) ∧
    _ ∧ t.mem.read64 (WakeAt.ARM64.outputPtr s) =
    WakeAt.deadline (WakeAt.ARM64.input s) (WakeAt.ARM64.current s) at out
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
  have stackSize : c.d.stack.size = 64 := by cases os <;> rfl
  have same (i : Nat) (hi : i+8 ≤ 64) :
      t.mem.read64 (atByte c.d.base i) = s.mem.read64 (atByte c.d.base i) := by
    apply changeMem.read64
    intro b hb
    unfold atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.loans.outOfStack (by rw [stackSize];omega)
  obtain ⟨pc,sp,live,regs,ambient⟩ := inv.abi
  refine ⟨⟨⟨kept,live,?_,?_,?_,?_,?_,?_,(same 0 (by decide)).trans k.saved29,
    (same 8 (by decide)).trans k.saved30,
    (same 16 (by decide)).trans k.saved19,
    (same 24 (by decide)).trans k.saved20,
    (same 32 (by decide)).trans k.saved21,
    (same 40 (by decide)).trans k.saved22⟩,
    pc.trans (resumeEq c.d j),?_,result⟩,Option.some.inj inv.zero⟩
  · exact (regs 19 (by decide) (by decide) (by decide)).trans k.conn
  · exact (regs 20 (by decide) (by decide) (by decide)).trans k.node
  · exact (regs 21 (by decide) (by decide) (by decide)).trans k.wake
  · exact (congrArg State.vregs ambient).trans k.vector
  · exact (regs 18 (by decide) (by decide) (by decide)).trans k.saved18
  · intro i hi n m
    exact (regs i (by intro eq;subst i;contradiction) (by intro eq;subst i;contradiction)
      (by intro eq;subst i;contradiction)).trans (k.high i hi n m)
  · exact sp.trans r.sp

theorem callWake (r : Ready c j time prior s) (k : Preserved c s) :
    ∃ t, Route c s (c.d.events os.profile j time prior) t ∧
      Back c t (c.d.resume os.profile j) (WakeAt.deadline time prior) := by
  obtain ⟨t,inv⟩ := entered r
  exact ⟨t,.child inv,returned r k inv⟩

end Quic.ConnDeadline.ARM64
