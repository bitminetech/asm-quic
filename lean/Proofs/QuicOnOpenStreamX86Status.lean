import Proofs.QuicOnOpenStreamX86Installed

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes}

def newTest (p : Buffers) : List Event :=
  [⟨p.entry + 89, 2, []⟩,
   ⟨p.entry + 91, 2, []⟩]

theorem newTest_scope (e : Loaded load a) : Scoped os.profile a.b (newTest a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 89) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 91) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem newTest_0 (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 89) (value : s.regs.rax = 0) :
    ∃ t, Runs a (newTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 93 ∧ t.regs.rax = 0 := by
  have p : At a s 89 := c.atPC pc
  let v := op85c0 s
  have q : At a v 91 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have r := (site23 e p).append (site24 e q)
  have test : Cc.ne.eval v.flags = false := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [value]; rfl
  let u := {v with rip := (buffers a).entry + 93}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,rfl,value⟩
  have eq : op750f v = u := by
    unfold op750f u
    rw [test,q.pc]
    simp only [Bool.false_eq_true,if_false,BitVec.add_assoc]
    rfl
  change Runs a ([observe s _] ++ [observe v _]) s (op750f v) at r
  rw [eq] at r
  simp only [observe,List.cons_append,List.nil_append,p.pc,q.pc] at r
  exact r

theorem newTest_1 (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 89) (value : s.regs.rax = 1) :
    ∃ t, Runs a (newTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 108 ∧ t.regs.rax = 1 := by
  have p : At a s 89 := c.atPC pc
  let v := op85c0 s
  have q : At a v 91 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 2 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have r := (site23 e p).append (site24 e q)
  have test : Cc.ne.eval v.flags = true := by
    change Cc.ne.eval (Flags.logic .d (Value.trunc .d s.regs.rax) s.undefBit.1 s.flags) = _
    rw [value]; rfl
  let u := {v with rip := (buffers a).entry + 108}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,rfl,value⟩
  have eq : op750f v = u := by
    unfold op750f u
    rw [test,q.pc]
    have canon : canonical ((buffers a).entry + 108) = true :=
      (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
        e.geometry.site (d := 108) (by rw [size];decide)⟩).2
    simp only [Cpu.setRipChecked,BitVec.add_assoc,if_true]
    change (if canonical ((buffers a).entry + 108) then _ else _) = _
    rw [canon];rfl
  change Runs a ([observe s _] ++ [observe v _]) s (op750f v) at r
  rw [eq] at r
  simp only [observe,List.cons_append,List.nil_append,p.pc,q.pc] at r
  exact r

def appendTest (p : Buffers) : List Event :=
  [⟨p.entry + 146, 3, []⟩,
   ⟨p.entry + 149, 2, []⟩]

theorem appendTest_scope (e : Loaded load a) : Scoped os.profile a.b (appendTest a.b) := by
  have size : (a.b.code os.profile).size = 188 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 146) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 149) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appendTest_0 (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 146) (value : s.regs.rax = 0) :
    ∃ t, Runs a (appendTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 151 ∧ t.regs.rax = 0 := by
  have p : At a s 146 := c.atPC pc
  let v := op4885c0 s
  have q : At a v 149 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have r := (site37 e p).append (site38 e q)
  have test : Cc.ne.eval v.flags = false := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    rw [value]; rfl
  let u := {v with rip := (buffers a).entry + 151}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,rfl,value⟩
  have eq : op751e v = u := by
    unfold op751e u
    rw [test,q.pc]
    simp only [Bool.false_eq_true,if_false,BitVec.add_assoc]
    rfl
  change Runs a ([observe s _] ++ [observe v _]) s (op751e v) at r
  rw [eq] at r
  simp only [observe,List.cons_append,List.nil_append,p.pc,q.pc] at r
  exact r

theorem appendTest_1 (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 146) (value : s.regs.rax = 1) :
    ∃ t, Runs a (appendTest a.b) s t ∧ Control a m t ∧ t.mem = s.mem ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 181 ∧ t.regs.rax = 1 := by
  have p : At a s 146 := c.atPC pc
  let v := op4885c0 s
  have q : At a v 149 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have r := (site37 e p).append (site38 e q)
  have test : Cc.ne.eval v.flags = true := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = _
    rw [value]; rfl
  let u := {v with rip := (buffers a).entry + 181}
  refine ⟨u,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.actions,c.event⟩,rfl,rfl,value⟩
  have eq : op751e v = u := by
    unfold op751e u
    rw [test,q.pc]
    have canon : canonical ((buffers a).entry + 181) = true :=
      (e.executable _ ⟨a.b.code os.profile,by simp [Buffers.images],
        e.geometry.site (d := 181) (by rw [size];decide)⟩).2
    simp only [Cpu.setRipChecked,BitVec.add_assoc,if_true]
    change (if canonical ((buffers a).entry + 181) then _ else _) = _
    rw [canon];rfl
  change Runs a ([observe s _] ++ [observe v _]) s (op751e v) at r
  rw [eq] at r
  simp only [observe,List.cons_append,List.nil_append,p.pc,q.pc] at r
  exact r

end Quic.OnOpenStream.X86_64
