import Proofs.QuicOnLossTimerX86PeriodSend
import Proofs.QuicOnLossTimerX86Compare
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

variable {x : Address}

structure ReturnedPeriod (a : Invocation os) (w : Address) (s t : Cpu) : Prop where
  ready : Ready a t 275
  keeps : Across s t
  value : t.regs.rax = w
  slot : wordAt (bytes t.mem) (frameBase a.b) = wordAt (bytes s.mem) (frameBase a.b)

def periodOKLog (p : Buffers) : List Event :=
  [⟨p.entry + 256, 3, []⟩,
   ⟨p.entry + 259, 2, []⟩,
   ⟨p.entry + 261, 5, [(.read, frameBase p + 40,8)]⟩,
   ⟨p.entry + 266, 2, []⟩]

theorem periodOKScope (e : Loaded load a) :
    Scoped os.profile a.b (periodOKLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 256) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 259) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 261) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 40,8) from .inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 266) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodOK {u : Cpu} {w : Address} (e : Loaded load a)
    (h : PeriodBack a x u s) (res : periodResult a x = (0,some w)) :
    ∃ t, Runs a (periodOKLog a.b) s t ∧ ReturnedPeriod a w u t := by
  have c := h.ready
  have p := c.here
  have status := h.status
  rw [res] at status
  have out := e.geometry.workNext
  have data : s.mem.readSize .q (s.regs.rsp+40) = w := by
    rw [c.sp,← nextAddr os,read_word _ _ out.fit,h.result w (by rw [res])]
  change s.regs.rax = 0 at status
  have r00 := site65 e p
  let u0 := op4885c0 s
  have p00 : At a u0 259 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have cond : Cc.ne.eval u0.flags = false := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    rw [status];rfl
  have r0 := site66 e p00
  let b := {u0 with rip := a.b.entry + 261}
  have jump : op7507 u0 = b := by
    unfold op7507
    rw [cond,p00.pc]
    unfold buffers b
    simp only [Bool.false_eq_true,if_false,if_true,BitVec.add_assoc]

    rfl
  rw [jump] at r0
  have p0 : At a b 261 := ⟨rfl,p.live,p.frame⟩
  have r1 := site67 e p0
  let u1 := op488b442428 b
  have p1 : At a u1 266 := by
    refine ⟨?_,p.live,p.frame⟩
    change b.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  have target : u1.rip+2+7 = a.b.entry + BitVec.ofNat 64 275 := by
    rw [p1.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have r2 := site68 e p1 (by rw [target];exact canonicalSite e _ (by decide))
  let t := opeb07 u1
  have run := r00.append (r0.append (r1.append r2))
  have sp : b.regs.rsp = frameBase a.b := c.sp
  simp only [observe,p.pc,p00.pc,p0.pc,p1.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    sp,List.cons_append,List.nil_append,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
  have fin : At a t 275 := ⟨target,p.live,p.frame⟩
  exact ⟨t,run,⟨⟨fin,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.keeps,data,h.slot⟩

def periodOverflowLog (p : Buffers) : List Event :=
  [⟨p.entry + 256, 3, []⟩,
   ⟨p.entry + 259, 2, []⟩,
   ⟨p.entry + 268, 7, []⟩]

theorem periodOverflowScope (e : Loaded load a) :
    Scoped os.profile a.b (periodOverflowLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 256) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 259) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 268) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodOverflow {u : Cpu} (e : Loaded load a)
    (h : PeriodBack a x u s) (res : periodResult a x = (2,none)) :
    ∃ t, Runs a (periodOverflowLog a.b) s t ∧ ReturnedPeriod a unset u t := by
  have c := h.ready
  have p := c.here
  have status := h.status
  rw [res] at status
  change s.regs.rax = 2 at status
  have r00 := site65 e p
  let u0 := op4885c0 s
  have p00 : At a u0 259 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have cond : Cc.ne.eval u0.flags = true := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    rw [status];rfl
  have r0 := site66 e p00
  let b := {u0 with rip := a.b.entry + 268}
  have jump : op7507 u0 = b := by
    unfold op7507
    rw [cond,p00.pc]
    unfold buffers b
    simp only [Bool.false_eq_true,if_false,if_true,BitVec.add_assoc]

    have canon : canonical (a.b.entry + (259#64 + (2+7))) = true :=
      canonicalSite e 268 (by decide)
    rw [Cpu.setRipChecked,canon];rfl
  rw [jump] at r0
  have p0 : At a b 268 := ⟨rfl,p.live,p.frame⟩
  have r1 := site69 e p0
  let t := op48c7c0ffffffff b
  have run := r00.append (r0.append r1)
  simp only [observe,p.pc,p00.pc,p0.pc,List.cons_append,List.nil_append] at run
  have fin : At a t 275 := by
    refine ⟨?_,p.live,p.frame⟩
    change b.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  exact ⟨t,run,⟨⟨fin,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.keeps,rfl,h.slot⟩


end Quic.OnLossTimer.X86_64
