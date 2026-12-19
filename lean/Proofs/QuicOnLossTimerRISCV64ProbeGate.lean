import Proofs.QuicOnLossTimerRISCV64ProbeStore
import Proofs.QuicOnLossTimerProbeRules
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {f : Space → Address}

def flight (a : Invocation) (q : Space) :=
  ((timers a.b (original a)).recovery.space q).inFlight

def flags (a : Invocation) :=
  (timers a.b (original a)).recovery.flags

def flightTestLog (p : Buffers) (q : Space) : List Event :=
  [⟨p.entry + 144, 4, [(.read, spaceBase p.connection q + 488,8)]⟩,
   ⟨p.entry + 148, 4, []⟩]

theorem flightTestScope (e : Loaded load a) (q : Space) :
    Scoped .linuxRV a.b (flightTestLog a.b q) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, spaceBase a.b.connection q + 488,8) from (h.field g q (off := 488) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

set_option maxHeartbeats 400000 in
theorem flightTest (e : Loaded load a) (h : Gate a f q best 144 s) :
    ∃ z, Runs a (flightTestLog a.b q) s z ∧
      Gate a f q best (if flight a q = 0 then 218 else 152) z := by
  have c := h.ready
  have w := c.view.field e.geometry q (off := 488) (by decide) (by decide)
  have p58 := c.here
  rw [e.caller] at p58
  have x58 : HasWord s 21 (spaceBase a.b.connection q) := h.saved
  have val58 : mappedBytes (mapping a s) (spaceBase a.b.connection q + 488) 8 = (flight a q) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r58,p59⟩ := one_load8 e p58 (by decide) (src := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x58 488 rfl
    (spaceBase a.b.connection q + 488) rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val58] at r58 p59
  have see58 : reg s .x21 = spaceBase a.b.connection q := by
    have val : s.regs.get? .x21 = some (spaceBase a.b.connection q) := x58
    simp [reg,val]
  let u59 := regStep load.actualEntry 144 s 5 (flight a q)
  change At (a := a) load u59 148 at p59
  have lhs : HasWord u59 5 (flight a q) := word_set (n := 5) (validReg _ (by decide)) _
  have br := one_branch e p59 (by decide) (target := 218) (lhs := 5) (rhs := 0)
    .eq (70) _ 0 (.inr (validReg _ (by decide))) (.inl rfl) (lhs) (rfl) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r58.append (br.1)
  simp only [observe,e.width,see58,List.cons_append,List.nil_append] at path
  refine ⟨if flight a q = 0 then jumpStep load.actualEntry 148 u59 (address load.actualEntry 218)
    else skipStep load.actualEntry 148 u59,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,
    ⟨(by split;exact ((h.lead.index).regKeep (by decide)).jump;exact ((h.lead.index).regKeep (by decide)).skip),(by split;exact ((h.lead.minimum).regKeep (by decide)).jump;exact ((h.lead.minimum).regKeep (by decide)).skip),
      (by split;exact ((h.lead.chosen).regKeep (by decide)).jump;exact ((h.lead.chosen).regKeep (by decide)).skip)⟩,(by split;exact ((h.saved).regKeep (by decide)).jump;exact ((h.saved).regKeep (by decide)).skip)⟩
  unfold flightTestLog
  rw [e.entry];exact path

def spaceTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 152, 4, []⟩,
   ⟨p.entry + 154, 4, []⟩]

theorem spaceTestScope (e : Loaded load a) :
    Scoped .linuxRV a.b (spaceTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 154) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem spaceTest (e : Loaded load a) (h : Gate a f q best 152 s) :
    ∃ z, Runs a (spaceTestLog a.b) s z ∧
      Gate a f q best (if q.id ≠ 2 then 170 else 158) z := by
  have c := h.ready
  have p60 := c.here
  rw [e.caller] at p60
  obtain ⟨r60,p61⟩ := one_addi e p60 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (2) rfl
  let u61 := regStep load.actualEntry 152 s 6 (2)
  change At (a := a) load u61 154 at p61
  have lhs : HasWord u61 18 (q.id) := (h.lead.index).regKeep (by decide)
  have rhs : HasWord u61 6 2 := word_set (n := 6) (validReg _ (by decide)) _
  have br := one_branch e p61 (by decide) (target := 170) (lhs := 18) (rhs := 6)
    .ne (16) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (lhs) (rhs) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r60.append (br.1)
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if q.id ≠ 2 then jumpStep load.actualEntry 154 u61 (address load.actualEntry 170)
    else skipStep load.actualEntry 154 u61,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact ((c.sp).regKeep (by decide)).jump;exact ((c.sp).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact ((c.state).regKeep (by decide)).jump;exact ((c.state).regKeep (by decide)).skip),(by split;exact ((c.conn).regKeep (by decide)).jump;exact ((c.conn).regKeep (by decide)).skip)⟩,
    ⟨(by split;exact ((h.lead.index).regKeep (by decide)).jump;exact ((h.lead.index).regKeep (by decide)).skip),(by split;exact ((h.lead.minimum).regKeep (by decide)).jump;exact ((h.lead.minimum).regKeep (by decide)).skip),
      (by split;exact ((h.lead.chosen).regKeep (by decide)).jump;exact ((h.lead.chosen).regKeep (by decide)).skip)⟩,(by split;exact ((h.saved).regKeep (by decide)).jump;exact ((h.saved).regKeep (by decide)).skip)⟩
  unfold spaceTestLog
  rw [e.entry];exact path

def confirmedTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 158, 4, [(.read, p.connection + 72,8)]⟩,
   ⟨p.entry + 162, 4, []⟩,
   ⟨p.entry + 166, 4, []⟩]

theorem confirmedTestScope (e : Loaded load a) :
    Scoped .linuxRV a.b (confirmedTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  have h : View a.b (original a) (original a) := fun _ _ => rfl
  refine Scoped.cons (g.observed (d := 158) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, a.b.connection + 72,8) from (h.conn g (off := 72) (by decide) (by decide)).scope))) ?_
  refine Scoped.cons (g.observed (d := 162) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 166) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem confirmedTest (e : Loaded load a) (h : Gate a f q best 158 s) :
    ∃ z, Runs a (confirmedTestLog a.b) s z ∧
      Gate a f q best (if flags a &&& 8 = 0 then 218 else 170) z := by
  have c := h.ready
  have w := c.view.conn e.geometry (off := 72) (by decide) (by decide)
  have p62 := c.here
  rw [e.caller] at p62
  have x62 : HasWord s 9 (a.b.connection) := c.conn
  have val62 : mappedBytes (mapping a s) (a.b.connection + 72) 8 = (flags a) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r62,p63⟩ := one_load8 e p62 (by decide) (src := 9) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x62 72 rfl
    (a.b.connection + 72) rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val62] at r62 p63
  have see62 : reg s .x9 = a.b.connection := by
    have val : s.regs.get? .x9 = some (a.b.connection) := x62
    simp [reg,val]
  let u63 := regStep load.actualEntry 158 s 5 (flags a)
  change At (a := a) load u63 162 at p63
  have masked : HasWord u63 5 (flags a) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r63,p64⟩ := one_andi e p63 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ masked 8 rfl
  let u64 := regStep load.actualEntry 162 u63 5 (flags a &&& 8)
  change At (a := a) load u64 166 at p64
  have lhs : HasWord u64 5 (flags a &&& 8) := word_set (n := 5) (validReg _ (by decide)) _
  have br := one_branch e p64 (by decide) (target := 218) (lhs := 5) (rhs := 0)
    .eq (52) _ 0 (.inr (validReg _ (by decide))) (.inl rfl) (lhs) (rfl) rfl (pc_relative _ _ rfl) rfl
  dsimp only at br
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at br
  have path := r62.append (r63.append (br.1))
  simp only [observe,e.width,see62,List.cons_append,List.nil_append] at path
  refine ⟨if flags a &&& 8 = 0 then jumpStep load.actualEntry 166 u64 (address load.actualEntry 218)
    else skipStep load.actualEntry 166 u64,?_,⟨⟨(by rw [e.caller];exact br.2),(by split;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.sp).regKeep (by decide)).regKeep (by decide)).skip),
      (by split <;> exact c.bank),c.framed.mem br.2.frame (by split <;> rfl)⟩,
    (by split <;> exact c.view),(by split;exact (((c.state).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.state).regKeep (by decide)).regKeep (by decide)).skip),(by split;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).jump;exact (((c.conn).regKeep (by decide)).regKeep (by decide)).skip)⟩,
    ⟨(by split;exact (((h.lead.index).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.lead.index).regKeep (by decide)).regKeep (by decide)).skip),(by split;exact (((h.lead.minimum).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.lead.minimum).regKeep (by decide)).regKeep (by decide)).skip),
      (by split;exact (((h.lead.chosen).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.lead.chosen).regKeep (by decide)).regKeep (by decide)).skip)⟩,(by split;exact (((h.saved).regKeep (by decide)).regKeep (by decide)).jump;exact (((h.saved).regKeep (by decide)).regKeep (by decide)).skip)⟩
  unfold confirmedTestLog
  rw [e.entry];exact path


end Quic.OnLossTimer.RISCV64
