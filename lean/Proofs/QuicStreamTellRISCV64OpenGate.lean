import Proofs.QuicStreamTellOpenMode
import Proofs.QuicStreamTellRISCV64QueryRoom
import Proofs.QuicStreamTellRISCV64Deferred

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def ordinaryLog (b : Buffers) : List Event :=
  [⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩]

theorem ordinaryScope (e : Loaded l a) : Scoped .linuxRV a.b (ordinaryLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 900;have := (fw 50).2;omega) (fw 50).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 54)
    (by change 54 + _ ≤ 900;have := (fw 54).2;omega) (fw 54).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 900;have := (fw 58).2;omega) (fw 58).1 noAccess) ?_
  exact .empty

theorem ordinaryGate (e : Loaded l a) (c : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) .ordinary) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (prepareLog a.b ++ ordinaryLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) ∧
      Active l a t 178 := by
  obtain ⟨s,u0,beg,prep,bank,p0,sp,arena,actions,freed,conn,stream⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a a.initial) a.queue)
  have pending : fl &&& 2 = 0 := h
  have ptr0 : HasWord u0 18 a.b.stream := stream
  have place0 : reg u0 .x18 = a.b.stream := by
    change u0.regs.get? .x18 = some a.b.stream at ptr0
    simp [reg,ptr0]
  have hit0 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have rd0 : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.streamAligned (d := 48) (by decide) (by decide),.inl hit0⟩
  have val0 : mappedBytes (mapping a u0) (a.b.stream+48) 8 = fl :=
    (mappedWord (subvalid g.state hit0) rfl).trans (bank.flagsWord g a.queue)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst50 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr0 48 rfl (a.b.stream+48) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 50 u0 5 fl
  change At (a := a) l u1 54 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
    fetchWidth (address l.actualEntry 50) 50,[(.read,reg u0 .x18+48,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 fl := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst54 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 2 rfl
  let u2 := regStep l.actualEntry 54 u1 5 (fl &&& 2)
  change At (a := a) l u2 58 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 54,
    fetchWidth (address l.actualEntry 54) 54,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (fl &&& 2) := word_set (validReg _ (by decide)) _
  have branch2 := one_branch e p2 (lhs := 5) (rhs := 0) (target := 178) (by decide +kernel)
    (inst58 u2 (e.controls _ p2.frame).2.2)
    .eq 120 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos pending] at branch2
  obtain ⟨mv2,p3⟩ := branch2
  let u3 := jumpStep l.actualEntry 58 u2 (address l.actualEntry 178)
  change At (a := a) l u3 178 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have gate : Path engine .linuxRV a.b (ordinaryLog a.b) u0 u3 :=
    r0.append (r1.append r2)
  refine ⟨s,u3,beg,prep.append gate,bank,p3,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    assumption

def assignedLog (b : Buffers) : List Event :=
  [⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[(.read,b.stream+32,8)]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[]⟩]

theorem assignedScope (e : Loaded l a) : Scoped .linuxRV a.b (assignedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 900;have := (fw 50).2;omega) (fw 50).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 54)
    (by change 54 + _ ≤ 900;have := (fw 54).2;omega) (fw 54).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 900;have := (fw 58).2;omega) (fw 58).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 900;have := (fw 62).2;omega) (fw 62).1 (singleAccess
      (x := (.read,a.b.stream+32,8)) (show reads .linuxRV a.b (a.b.stream+32) 8 from .inl (g.streamRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by change 66 + _ ≤ 900;have := (fw 66).2;omega) (fw 66).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by change 68 + _ ≤ 900;have := (fw 68).2;omega) (fw 68).1 noAccess) ?_
  exact .empty

theorem assignedGate (e : Loaded l a) (c : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) .assigned) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (prepareLog a.b ++ assignedLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) ∧
      Active l a t 84 := by
  obtain ⟨s,u0,beg,prep,bank,p0,sp,arena,actions,freed,conn,stream⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a a.initial) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.1
  let sid := (readRequest a.b (bytes a a.initial)).id
  have known : sid ≠ -1 := h.2
  have ptr0 : HasWord u0 18 a.b.stream := stream
  have place0 : reg u0 .x18 = a.b.stream := by
    change u0.regs.get? .x18 = some a.b.stream at ptr0
    simp [reg,ptr0]
  have hit0 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have rd0 : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.streamAligned (d := 48) (by decide) (by decide),.inl hit0⟩
  have val0 : mappedBytes (mapping a u0) (a.b.stream+48) 8 = fl :=
    (mappedWord (subvalid g.state hit0) rfl).trans (bank.flagsWord g a.queue)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst50 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr0 48 rfl (a.b.stream+48) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 50 u0 5 fl
  change At (a := a) l u1 54 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
    fetchWidth (address l.actualEntry 50) 50,[(.read,reg u0 .x18+48,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 fl := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst54 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 2 rfl
  let u2 := regStep l.actualEntry 54 u1 5 (fl &&& 2)
  change At (a := a) l u2 58 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 54,
    fetchWidth (address l.actualEntry 54) 54,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (fl &&& 2) := word_set (validReg _ (by decide)) _
  have branch2 := one_branch e p2 (lhs := 5) (rhs := 0) (target := 178) (by decide +kernel)
    (inst58 u2 (e.controls _ p2.frame).2.2)
    .eq 120 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg pending] at branch2
  obtain ⟨mv2,p3⟩ := branch2
  let u3 := skipStep l.actualEntry 58 u2
  change At (a := a) l u3 62 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have ptr3 : HasWord u3 18 a.b.stream := by
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact stream
  have place3 : reg u3 .x18 = a.b.stream := by
    change u3.regs.get? .x18 = some a.b.stream at ptr3
    simp [reg,ptr3]
  have hit3 := g.streamRead (d := 32) (n := 8) (by decide) (by decide)
  have rd3 : canRead a.b (a.b.stream+32) 8 :=
    ⟨by decide,g.streamAligned (d := 32) (by decide) (by decide),.inl hit3⟩
  have val3 : mappedBytes (mapping a u3) (a.b.stream+32) 8 = sid :=
    (mappedWord (subvalid g.state hit3) rfl).trans (bank.idWord g)
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 18) (dst := 5) (by decide +kernel)
    (inst62 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr3 32 rfl (a.b.stream+32) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 62 u3 5 sid
  change At (a := a) l u4 66 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,
    fetchWidth (address l.actualEntry 62) 62,[(.read,reg u3 .x18+32,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,place3] at r3
  have h4 : HasWord u4 5 sid := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 0) (dst := 6) (by decide +kernel)
    (inst66 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u5 := regStep l.actualEntry 66 u4 6 (-1)
  change At (a := a) l u5 68 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 66,
    fetchWidth (address l.actualEntry 66) 66,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 6 (-1) := word_set (validReg _ (by decide)) _
  have branch5 := one_branch e p5 (lhs := 5) (rhs := 6) (target := 84) (by decide +kernel)
    (inst68 u5 (e.controls _ p5.frame).2.2)
    .ne 16 _ (-1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h4.regKeep (by decide)) h5 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos known] at branch5
  obtain ⟨mv5,p6⟩ := branch5
  let u6 := jumpStep l.actualEntry 68 u5 (address l.actualEntry 84)
  change At (a := a) l u6 84 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 68,
    fetchWidth (address l.actualEntry 68) 68,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have gate : Path engine .linuxRV a.b (assignedLog a.b) u0 u6 :=
    r0.append (r1.append (r2.append (r3.append (r4.append r5))))
  refine ⟨s,u6,beg,prep.append gate,bank,p6,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    assumption

def peerLog (b : Buffers) : List Event :=
  [⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[(.read,b.stream+32,8)]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[]⟩,
   ⟨address b.entry 72,fetchWidth (address b.entry 72) 72,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 76,fetchWidth (address b.entry 76) 76,[]⟩,
   ⟨address b.entry 80,fetchWidth (address b.entry 80) 80,[]⟩]

theorem peerScope (e : Loaded l a) : Scoped .linuxRV a.b (peerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 50)
    (by change 50 + _ ≤ 900;have := (fw 50).2;omega) (fw 50).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 54)
    (by change 54 + _ ≤ 900;have := (fw 54).2;omega) (fw 54).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 900;have := (fw 58).2;omega) (fw 58).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 900;have := (fw 62).2;omega) (fw 62).1 (singleAccess
      (x := (.read,a.b.stream+32,8)) (show reads .linuxRV a.b (a.b.stream+32) 8 from .inl (g.streamRead (d := 32) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by change 66 + _ ≤ 900;have := (fw 66).2;omega) (fw 66).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by change 68 + _ ≤ 900;have := (fw 68).2;omega) (fw 68).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by change 72 + _ ≤ 900;have := (fw 72).2;omega) (fw 72).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by change 76 + _ ≤ 900;have := (fw 76).2;omega) (fw 76).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 80)
    (by change 80 + _ ≤ 900;have := (fw 80).2;omega) (fw 80).1 noAccess) ?_
  exact .empty

theorem peerGate (e : Loaded l a) (c : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) .peer) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (prepareLog a.b ++ peerLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) ∧
      Active l a t 84 := by
  obtain ⟨s,u0,beg,prep,bank,p0,sp,arena,actions,freed,conn,stream⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a a.initial) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.1
  have localBit : fl &&& 1 ≠ 0 := h.2.2
  have ptr0 : HasWord u0 18 a.b.stream := stream
  have place0 : reg u0 .x18 = a.b.stream := by
    change u0.regs.get? .x18 = some a.b.stream at ptr0
    simp [reg,ptr0]
  have hit0 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have rd0 : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.streamAligned (d := 48) (by decide) (by decide),.inl hit0⟩
  have val0 : mappedBytes (mapping a u0) (a.b.stream+48) 8 = fl :=
    (mappedWord (subvalid g.state hit0) rfl).trans (bank.flagsWord g a.queue)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst50 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr0 48 rfl (a.b.stream+48) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 50 u0 5 fl
  change At (a := a) l u1 54 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 50,
    fetchWidth (address l.actualEntry 50) 50,[(.read,reg u0 .x18+48,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,place0] at r0
  have h1 : HasWord u1 5 fl := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst54 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h1 2 rfl
  let u2 := regStep l.actualEntry 54 u1 5 (fl &&& 2)
  change At (a := a) l u2 58 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 54,
    fetchWidth (address l.actualEntry 54) 54,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (fl &&& 2) := word_set (validReg _ (by decide)) _
  have branch2 := one_branch e p2 (lhs := 5) (rhs := 0) (target := 178) (by decide +kernel)
    (inst58 u2 (e.controls _ p2.frame).2.2)
    .eq 120 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h2 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg pending] at branch2
  obtain ⟨mv2,p3⟩ := branch2
  let u3 := skipStep l.actualEntry 58 u2
  change At (a := a) l u3 62 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have ptr3 : HasWord u3 18 a.b.stream := by
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact stream
  have place3 : reg u3 .x18 = a.b.stream := by
    change u3.regs.get? .x18 = some a.b.stream at ptr3
    simp [reg,ptr3]
  have hit3 := g.streamRead (d := 32) (n := 8) (by decide) (by decide)
  have rd3 : canRead a.b (a.b.stream+32) 8 :=
    ⟨by decide,g.streamAligned (d := 32) (by decide) (by decide),.inl hit3⟩
  have val3 : mappedBytes (mapping a u3) (a.b.stream+32) 8 = (-1) :=
    (mappedWord (subvalid g.state hit3) rfl).trans ((bank.idWord g).trans h.2.1)
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 18) (dst := 5) (by decide +kernel)
    (inst62 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr3 32 rfl (a.b.stream+32) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 62 u3 5 (-1)
  change At (a := a) l u4 66 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,
    fetchWidth (address l.actualEntry 62) 62,[(.read,reg u3 .x18+32,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,place3] at r3
  have h4 : HasWord u4 5 (-1) := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 0) (dst := 6) (by decide +kernel)
    (inst66 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u5 := regStep l.actualEntry 66 u4 6 (-1)
  change At (a := a) l u5 68 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 66,
    fetchWidth (address l.actualEntry 66) 66,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 6 (-1) := word_set (validReg _ (by decide)) _
  have branch5 := one_branch e p5 (lhs := 5) (rhs := 6) (target := 84) (by decide +kernel)
    (inst68 u5 (e.controls _ p5.frame).2.2)
    .ne 16 _ (-1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (h4.regKeep (by decide)) h5 rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg (show ¬((-1 : Address) ≠ -1) from fun h => h rfl)] at branch5
  obtain ⟨mv5,p6⟩ := branch5
  let u6 := skipStep l.actualEntry 68 u5
  change At (a := a) l u6 72 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 68,
    fetchWidth (address l.actualEntry 68) 68,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have ptr6 : HasWord u6 18 a.b.stream := by
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact stream
  have place6 : reg u6 .x18 = a.b.stream := by
    change u6.regs.get? .x18 = some a.b.stream at ptr6
    simp [reg,ptr6]
  have hit6 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have rd6 : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.streamAligned (d := 48) (by decide) (by decide),.inl hit6⟩
  have val6 : mappedBytes (mapping a u6) (a.b.stream+48) 8 = fl :=
    (mappedWord (subvalid g.state hit6) rfl).trans (bank.flagsWord g a.queue)
  obtain ⟨mv6,p7⟩ := one_load8 e p6 (src := 18) (dst := 5) (by decide +kernel)
    (inst72 u6 (e.controls _ p6.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr6 48 rfl (a.b.stream+48) rfl rd6 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val6] at mv6 p7
  let u7 := regStep l.actualEntry 72 u6 5 fl
  change At (a := a) l u7 76 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 72,
    fetchWidth (address l.actualEntry 72) 72,[(.read,reg u6 .x18+48,8)]⟩] u6 u7 at r6
  rw [← e.located.entry,place6] at r6
  have h7 : HasWord u7 5 fl := word_set (validReg _ (by decide)) _
  obtain ⟨mv7,p8⟩ := one_andi e p7 (src := 5) (dst := 5) (by decide +kernel)
    (inst76 u7 (e.controls _ p7.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h7 1 rfl
  let u8 := regStep l.actualEntry 76 u7 5 (fl &&& 1)
  change At (a := a) l u8 80 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 76,
    fetchWidth (address l.actualEntry 76) 76,[]⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  have h8 : HasWord u8 5 (fl &&& 1) := word_set (validReg _ (by decide)) _
  have branch8 := one_branch e p8 (lhs := 5) (rhs := 0) (target := 178) (by decide +kernel)
    (inst80 u8 (e.controls _ p8.frame).2.2)
    .eq 98 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h8 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg localBit] at branch8
  obtain ⟨mv8,p9⟩ := branch8
  let u9 := skipStep l.actualEntry 80 u8
  change At (a := a) l u9 84 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 80,
    fetchWidth (address l.actualEntry 80) 80,[]⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  have gate : Path engine .linuxRV a.b (peerLog a.b) u0 u9 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append r8)))))))
  refine ⟨s,u9,beg,prep.append gate,bank,p9,?_,?_,?_,?_,?_,?_⟩
  all_goals
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    assumption

end Quic.StreamTell.RISCV64
