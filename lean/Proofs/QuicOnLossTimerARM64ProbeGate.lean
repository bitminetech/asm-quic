import Proofs.QuicOnLossTimerARM64ProbeStore
import Proofs.QuicOnLossTimerProbeRules
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {f : Space → Address}

def flight (a : Invocation os) (q : Space) :=
  ((timers a.b (original a)).recovery.space q).inFlight

def flags (a : Invocation os) :=
  (timers a.b (original a)).recovery.flags


theorem neqWord (x y : Address) : ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 =
    decide (x ≠ y) := by
  have z := equalWords x y
  change (!(ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2)) = _
  rw [z]
  simp

def flightTestLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 200, 4, [(.read, spaceBase p.connection q + 488,8)]⟩,
   ⟨p.entry + 204, 4, []⟩]

theorem flightTestScope (e : Loaded load a) (q : Space) :
    Scoped os.profile a.b (flightTestLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, spaceBase a.b.connection q + 488,8) from (h.field g q (off := 488) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

set_option maxHeartbeats 400000 in
theorem flightTest (e : Loaded load a) (h : Gate a f q best 200 s) :
    ∃ z, Runs a (flightTestLog a.b q) s z ∧
      Gate a f q best (if flight a q = 0 then 308 else 208) z := by
  have c := h.ready
  have w := c.view.field e.geometry q (off := 488) (by decide) (by decide)
  have p := c.here
  have value : s.mem.read64 (reg s 23+488) = flight a q := by
    rw [h.saved,read_word _ (spaceBase a.b.connection q + 488) w.fit]
    exact w.value
  let u51 := opf940f6e9 s
  have r50 := site50 e p (by rw [h.saved];exact p.frame.read e _ _ w.scope)
  have p51 : At a u51 204 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r50
  have cond : (reg u51 9 == 0#64) = decide (flight a q = 0) := by
    change ((s.mem.read64 (reg s 23+488)) == 0#64) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  have r := site51 e p51
  let dest := a.b.entry + BitVec.ofNat 64 (if flight a q = 0 then 308 else 208)
  let z := {u51 with pc := dest}
  have jump : opb4000349 u51 = z := by
    unfold opb4000349 z dest
    rw [cond,p51.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,⟨h.lead.index,h.lead.minimum,h.lead.chosen⟩,
    h.saved⟩
  have path := run.append r
  simp only [observe,h.saved,List.cons_append,List.nil_append] at path
  exact path

def spaceTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 212, 4, []⟩]

theorem spaceTestScope (e : Loaded load a) :
    Scoped os.profile a.b (spaceTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spaceTest (e : Loaded load a) (h : Gate a f q best 208 s) :
    ∃ z, Runs a (spaceTestLog a.b) s z ∧
      Gate a f q best (if q.id ≠ 2 then 228 else 216) z := by
  have c := h.ready
  have p := c.here
  let u53 := opf1000a9f s
  have r52 := site52 e p
  have p53 : At a u53 212 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r52
  have cond : ConditionHolds .NE u53.pstate = decide (q.id ≠ 2) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 20) (~~~2) true).2 = _
    rw [neqWord,h.lead.index]
  have r := site53 e p53
  let dest := a.b.entry + BitVec.ofNat 64 (if q.id ≠ 2 then 228 else 216)
  let z := {u53 with pc := dest}
  have jump : op54000081 u53 = z := by
    unfold op54000081 z dest
    rw [cond,p53.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,⟨h.lead.index,h.lead.minimum,h.lead.chosen⟩,
    h.saved⟩
  have path := run.append r
  exact path

def confirmedTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 216, 4, [(.read, p.connection + 72,8)]⟩,
   ⟨p.entry + 220, 4, []⟩,
   ⟨p.entry + 224, 4, []⟩]

theorem confirmedTestScope (e : Loaded load a) :
    Scoped os.profile a.b (confirmedTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 216) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.connection + 72,8) from (h.conn g (off := 72) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem confirmedTest (e : Loaded load a) (h : Gate a f q best 216 s) :
    ∃ z, Runs a (confirmedTestLog a.b) s z ∧
      Gate a f q best (if flags a &&& 8 = 0 then 308 else 228) z := by
  have c := h.ready
  have w := c.view.conn e.geometry (off := 72) (by decide) (by decide)
  have p := c.here
  have value : s.mem.read64 (reg s 19+72) = flags a := by
    rw [c.conn,read_word _ (a.b.connection + 72) w.fit]
    exact w.value
  let u55 := opf9402669 s
  have r54 := site54 e p (by rw [c.conn];exact p.frame.read e _ _ w.scope)
  have p55 : At a u55 220 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u56 := opf27d013f u55
  have r55 := site55 e p55
  have p56 : At a u56 224 := by
    refine ⟨?_,p55.live,p55.frame⟩
    change u55.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have run := r54.append (r55)
  have cond : ConditionHolds .EQ u56.pstate = decide (flags a &&& 8 = 0) := by
    change (((s.mem.read64 (reg s 19+72)) &&& 8#64) == 0) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  have r := site56 e p56
  let dest := a.b.entry + BitVec.ofNat 64 (if flags a &&& 8 = 0 then 308 else 228)
  let z := {u56 with pc := dest}
  have jump : op540002a0 u56 = z := by
    unfold op540002a0 z dest
    rw [cond,p56.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,?_,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,⟨h.lead.index,h.lead.minimum,h.lead.chosen⟩,
    h.saved⟩
  have path := run.append r
  simp only [observe,c.conn,List.cons_append,List.nil_append] at path
  exact path


end Quic.OnLossTimer.ARM64
