import Proofs.QuicOnLossTimerX86ProbeStore
import Proofs.QuicOnLossTimerProbeRules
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

variable {f : Space → Address}

def flight (a : Invocation os) (q : Space) :=
  ((timers a.b (original a)).recovery.space q).inFlight

def flags (a : Invocation os) :=
  (timers a.b (original a)).recovery.flags


theorem eqWord (x y : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have h := different x y f
  change (!((Flags.sub .q x y f).zf)) = _ at h
  change (Flags.sub .q x y f).zf = _
  simp at h
  exact h

def flightTestLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 204, 8, [(.read, spaceBase p.connection q + 488,8)]⟩,
   ⟨p.entry + 212, 2, []⟩]

theorem flightTestScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (flightTestLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 204) (w := 8) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection q + 488,8) from (h.field g q (off := 488) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

set_option maxHeartbeats 500000 in
theorem flightCond (s : Cpu) (v : Address)
    (value : s.mem.readSize .q (s.regs.rax+488) = v) :
    Cc.e.eval (op4883b8e801000000 s).flags = decide (v = 0) := by
  change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rax+488)) (Value.trunc .q 0) s.flags) = _
  rw [eqWord,value,Value.trunc_q]

set_option maxHeartbeats 400000 in
theorem flightCore {v : Address} (e : Loaded load a) (h : Gate a f q best 204 s)
    (value : s.mem.readSize .q (s.regs.rax+488) = v) :
    ∃ z, Runs a (flightTestLog a.b q) s z ∧
      Gate a f q best (if v = 0 then 309 else 214) z := by
  have c := h.ready
  have p := c.here
  let u54 := op4883b8e801000000 s
  have r53 := site53 e p
  have p54 : At a u54 212 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 8 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r53
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.e.eval u54.flags = decide (v = 0) := flightCond s v value
  have r := site54 e p54
  let dest := a.b.entry + BitVec.ofNat 64 (if v = 0 then 309 else 214)
  let z := {u54 with rip := dest}
  have jump : op745f u54 = z := by
    unfold op745f z dest
    rw [cond,p54.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 212#64 + 2 + 95 = a.b.entry + BitVec.ofNat 64 309 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 309 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p54.pc] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,⟨h.lead.index,h.lead.minimum,h.lead.chosen⟩,
    h.saved,h.pointer⟩
  have path := run.append r
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,h.pointer,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path
  exact path

set_option maxHeartbeats 400000 in
theorem flightTest (e : Loaded load a) (h : Gate a f q best 204 s) :
    ∃ z, Runs a (flightTestLog a.b q) s z ∧
      Gate a f q best (if flight a q = 0 then 309 else 214) z := by
  have c := h.ready
  have w := c.view.field e.geometry q (off := 488) (by decide) (by decide)
  have value : s.mem.readSize .q (s.regs.rax+488) = flight a q := by
    rw [h.pointer,read_word _ (spaceBase a.b.connection q + 488) w.fit]
    exact w.value
  exact flightCore e h value

def spaceTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 214, 4, []⟩,
   ⟨p.entry + 218, 2, []⟩]

theorem spaceTestScope (e : Loaded load a) :
    Scoped os.profile a.b (spaceTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 214) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 218) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spaceTest (e : Loaded load a) (h : Gate a f q best 214 s) :
    ∃ z, Runs a (spaceTestLog a.b) s z ∧
      Gate a f q best (if q.id ≠ 2 then 230 else 220) z := by
  have c := h.ready
  have p := c.here
  let u56 := op4883fd02 s
  have r55 := site55 e p
  have p56 : At a u56 218 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r55
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.ne.eval u56.flags = decide (q.id ≠ 2) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rbp 2 s.flags) = _
    rw [different,h.lead.index]
  have r := site56 e p56
  let dest := a.b.entry + BitVec.ofNat 64 (if q.id ≠ 2 then 230 else 220)
  let z := {u56 with rip := dest}
  have jump : op750a u56 = z := by
    unfold op750a z dest
    rw [cond,p56.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 218#64 + 2 + 10 = a.b.entry + BitVec.ofNat 64 230 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 230 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p56.pc] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,⟨h.lead.index,h.lead.minimum,h.lead.chosen⟩,
    h.saved,h.pointer⟩
  have path := run.append r
  exact path

def confirmedTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 220, 8, [(.read, p.connection + 72,8)]⟩,
   ⟨p.entry + 228, 2, []⟩]

theorem confirmedTestScope (e : Loaded load a) :
    Scoped os.profile a.b (confirmedTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 220) (w := 8) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.connection + 72,8) from (h.conn g (off := 72) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 228) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem confirmedTest (e : Loaded load a) (h : Gate a f q best 220 s) :
    ∃ z, Runs a (confirmedTestLog a.b) s z ∧
      Gate a f q best (if flags a &&& 8 = 0 then 309 else 230) z := by
  have c := h.ready
  have w := c.view.conn e.geometry (off := 72) (by decide) (by decide)
  have p := c.here
  have value : s.mem.readSize .q (s.regs.rbx+72) = flags a := by
    rw [c.conn,read_word _ (a.b.connection + 72) w.fit]
    exact w.value
  let u58 := op48f7434808000000 s
  have r57 := site57 e p
  have p58 : At a u58 228 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 8 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r57
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.e.eval u58.flags = decide (flags a &&& 8 = 0) := by
    change Cc.e.eval (Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 8) s.undefBit.1 s.flags) = _
    rw [testZero,value]
  have r := site58 e p58
  let dest := a.b.entry + BitVec.ofNat 64 (if flags a &&& 8 = 0 then 309 else 230)
  let z := {u58 with rip := dest}
  have jump : op744f u58 = z := by
    unfold op744f z dest
    rw [cond,p58.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 228#64 + 2 + 79 = a.b.entry + BitVec.ofNat 64 309 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 309 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p58.pc] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,⟨h.lead.index,h.lead.minimum,h.lead.chosen⟩,
    h.saved,h.pointer⟩
  have path := run.append r
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,c.conn,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at path
  exact path


end Quic.OnLossTimer.X86_64
