import Proofs.QuicConnDeadlineRISCV64Store
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (viewEq)

structure Preserved (c : Call) (s : RAMMachine) : Prop where
  mem : Kept c s
  init : initialized c s
  conn : s.regs.get? .x9 = some c.g.d.conn
  node : s.regs.get? .x18 = some c.g.d.node
  wake : s.regs.get? .x19 = some c.g.d.wake
  saved1 : mappedBytes (mapping c.g s) c.g.d.base 8 = c.g.d.ret
  saved9 : mappedBytes (mapping c.g s) (c.g.d.base+8) 8 = reg c.g.s .x9
  saved18 : mappedBytes (mapping c.g s) (c.g.d.base+16) 8 = reg c.g.s .x18
  saved19 : mappedBytes (mapping c.g s) (c.g.d.base+24) 8 = reg c.g.s .x19

structure Flow (c : Call) (s : RAMMachine) (pc value : Address) : Prop extends Preserved c s where
  pc : s.regs.get? .PC = some pc
  sp : s.regs.get? .x2 = some c.g.d.base
  current : mappedBytes (mapping c.g s) c.g.d.wake 8 = value

structure Back (c : Call) (s : RAMMachine) (pc value : Address) : Prop extends Flow c s pc value where
  zero : s.regs.get? .x10 = some 0

variable {j : Fin 8} {time prior : Address}

theorem sameView (c : Call) (eq : s.mem = t.mem) (a : Address) :
    mappedBytes (mapping c.g s) a 8 = mappedBytes (mapping c.g t) a 8 := by
  apply viewEq
  intro i hi
  simp only [mapping,mappedRead,eq]

def after (c : Call) (s : RAMMachine) (time prior : Address) :=
  if time < prior then patchWord s (c.g.physical c.g.d.wake) (WakeAt.deadline time prior) else s

theorem savedStack (c : Call) (s : RAMMachine) (time prior : Address) {i : Nat} (hi : i+8 ≤ 48) :
    mappedBytes (mapping c.g (after c s time prior)) (atByte c.g.d.base i) 8 =
    mappedBytes (mapping c.g s) (atByte c.g.d.base i) 8 := by
  unfold after
  split
  · apply mappedOther c s _ _ _ (wakeWritable c)
    intro x hx y hy eq
    have w : c.g.d.output.Contains (atByte c.g.d.wake x) := member c.grants.loans.wake hx
    rw [eq] at w
    exact c.grants.loans.output c.g.d.stack (by simp [Data.inputs]) _ w
      ((portion c.grants.loans.stackOk (i := i) (n := 8) hi).sub
        (member (portion c.grants.loans.stackOk (i := i) (n := 8) hi).1 hy))
  · rfl

theorem updated (r : Ready c j time prior s) :
    mappedBytes (mapping c.g (after c s time prior)) c.g.d.wake 8 = WakeAt.deadline time prior := by
  unfold after
  split
  · exact mappedWrite c _ _ _ (wakeWritable c)
  · next h => rw [r.current,WakeAt.Registered.deadline_cases,if_neg h]

theorem returned {b : WakeAt.RISCV64.State} (r : Ready c j time prior s) (k : Preserved c s)
    (inv : Invocation wake c.g.d j time prior ⟨context r,s⟩ b) :
    Back c b.machine (c.g.d.resume .linuxRV j) (WakeAt.deadline time prior) := by
  have eq : b.machine.mem = (after c s time prior).mem := by
    have e : b.machine.mem = (if time < prior then
        (patchWord s (c.g.physical c.g.d.wake) (WakeAt.deadline time prior)).mem else s.mem) :=
      inv.out.1
    unfold after
    split <;> rename_i h <;> simpa only [h,if_true,if_false] using e
  have a : Kept c (after c s time prior) := by
    unfold after
    split
    · exact k.mem.patch _ _ (wakeWritable c) (fun _ hi => .inr (member c.grants.loans.wake hi))
    · exact k.mem
  obtain ⟨pc,regs⟩ := inv.abi
  have kept : Kept c b.machine := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x no h1 h2 h9 h18 h19
      have h : x ≠ .PC ∧ x ≠ .nextPC ∧ x ≠ .x10 ∧ x ≠ .x12 ∧ x ≠ .x13 := by
        simp [scratch,ScratchRegister] at no
        grind
      exact (regs x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).trans
        (k.mem.regs x no h1 h2 h9 h18 h19)
    · intro i hi;rw [eq];exact a.footprint i hi
    · intro i hi;rw [eq];exact a.outside i hi
    · intro i hi;rw [eq];exact a.retains i hi
  have full : initialized c b.machine := by
    intro i hi
    rw [eq]
    unfold after
    split
    · exact ⟨_,patchWord_byte _ _ _ i hi⟩
    · exact k.init i hi
  have same (i : Nat) (hi : i+8 ≤ 48) := (sameView c eq (atByte c.g.d.base i)).trans
    (savedStack c s time prior hi)
  have zero : b.machine.regs.get? .x10 = some 0 := inv.zero
  refine ⟨⟨⟨kept,full,?_,?_,?_,?_,(same 8 (by decide)).trans k.saved9,
    (same 16 (by decide)).trans k.saved18,(same 24 (by decide)).trans k.saved19⟩,
    ?_,?_,(sameView c eq _).trans (updated r)⟩,zero⟩
  · exact (regs .x9 (by simp) (by simp) (by simp) (by simp) (by simp)).trans k.conn
  · exact (regs .x18 (by simp) (by simp) (by simp) (by simp) (by simp)).trans k.node
  · exact (regs .x19 (by simp) (by simp) (by simp) (by simp) (by simp)).trans k.wake
  · simpa [atByte] using (same 0 (by decide)).trans (by simpa [atByte] using k.saved1 :
        mappedBytes (mapping c.g s) (atByte c.g.d.base 0) 8 = c.g.d.ret)
  · rw [nestedCall] at pc;exact pc
  · exact (regs .x2 (by simp) (by simp) (by simp) (by simp) (by simp)).trans r.sp

theorem callWake (r : Ready c j time prior s) (k : Preserved c s) :
    ∃ t, Route c s (c.g.d.events .linuxRV j time prior) t ∧
      Back c t (c.g.d.resume .linuxRV j) (WakeAt.deadline time prior) := by
  obtain ⟨b,inv⟩ := entered r
  exact ⟨b.machine,.child inv,returned r k inv⟩

end Quic.ConnDeadline.RVBody
