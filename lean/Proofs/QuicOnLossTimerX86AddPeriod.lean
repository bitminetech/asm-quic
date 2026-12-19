import Proofs.QuicOnLossTimerX86PeriodWalk
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

open Quic.SetLossTimer (deadline latest)
variable {v w : Address}


theorem addCarry (a b : Address) (f : Flags) :
    Cc.b.eval (Flags.add .q a b f) = decide (2^64 ≤ b.toNat + a.toNat) := by
  apply Bool.eq_iff_iff.mpr
  simp [Cc.eval,Flags.add,Flags.addCF,Value.uval,Value.trunc_q,Size.bits]
  omega

theorem slotCell (e : Loaded load a) : Cell os.profile a.b (frameBase a.b) := by
  apply e.geometry.cell (d := 0)
  · rw [frame_eq _ os];exact (BitVec.add_zero _).symm
  · cases os <;> decide
  · decide

def sentAt (a : Invocation os) (q : Space) :=
  ((timers a.b (original a)).recovery.space q).lastSent

structure SumState (a : Invocation os) (pc : Nat) (v : Address) (s t : Cpu) : Prop where
  ready : Ready a t pc
  keeps : Across s t
  value : t.regs.rax = v

def addPeriodLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 275, 4, [(.read, frameBase p,8)]⟩,
   ⟨p.entry + 279, 4, [(.read, spaceBase p.connection q + 64,8)]⟩,
   ⟨p.entry + 283, 2, []⟩]

theorem addPeriodScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (addPeriodLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 275) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b,8) from .inr (.inr (slotCell e).read)))) ?_
  refine Scoped.cons (g.observed (d := 279) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection q + 64,8) from (h.field g q (off := 64) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 283) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem addPeriod (e : Loaded load a) (c : Ready a s 275)
    (dur : s.regs.rax = w)
    (src : wordAt (bytes s.mem) (frameBase a.b) = spaceBase a.b.connection q) :
    ∃ z, Runs a (addPeriodLog a.b q) s z ∧
      SumState a (if 2^64 ≤ (sentAt a q).toNat + w.toNat then 291 else 285) (sentAt a q+w) s z := by
  have f := c.view.field e.geometry q (off := 64) (by decide) (by decide)
  have p := c.here

  have slot : s.mem.readSize .q (s.regs.rsp+0) = spaceBase a.b.connection q := by
    rw [show s.regs.rsp+0 = frameBase a.b by rw [c.sp];exact BitVec.add_zero _,read_word _ _ (slotCell e).fit,src]
  have read : s.mem.readSize .q (spaceBase a.b.connection q+64) = sentAt a q := by
    rw [read_word _ (spaceBase a.b.connection q + 64) f.fit];exact f.value
  let u71 := op488b0c24 s
  have r70 := site70 e p
  have p71 : At a u71 279 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u72 := op48034140 u71
  have r71 := site71 e p71
  have p72 : At a u72 283 := by
    refine ⟨?_,p71.live,p71.frame⟩
    change u71.rip + 4 = _
    rw [p71.pc,BitVec.add_assoc]
    rfl
  have run := r70.append (r71)
  simp only [observe,p.pc,p71.pc,List.cons_append,List.nil_append] at run
  have ptr : u71.regs.rcx = spaceBase a.b.connection q := slot
  have value : u72.regs.rax = sentAt a q+w := by
    change s.regs.rax + (s.mem.readSize .q (u71.regs.rcx+64)) = _
    rw [ptr,read,dur,BitVec.add_comm]
  have cond : Cc.b.eval u72.flags = decide (2^64 ≤ (sentAt a q).toNat + w.toNat) := by
    change Cc.b.eval (Flags.add .q s.regs.rax (s.mem.readSize .q (u71.regs.rcx+64)) s.flags) = _
    rw [addCarry,ptr,read,dur]
  have r := site72 e p72
  let dest := a.b.entry + BitVec.ofNat 64 (if 2^64 ≤ (sentAt a q).toNat + w.toNat then 291 else 285)
  let z := {u72 with rip := dest}
  have jump : op7206 u72 = z := by
    unfold op7206 z dest
    rw [cond,p72.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 283#64 + 2 + 6 = a.b.entry + BitVec.ofNat 64 291 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 291 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p72.pc] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,⟨rfl,rfl,rfl,rfl⟩,value⟩
  have path := run.append r
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,c.sp,ptr,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path
  exact path

end Quic.OnLossTimer.X86_64
