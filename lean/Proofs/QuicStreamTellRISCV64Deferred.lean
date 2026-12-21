import Proofs.QuicStreamTellGate
import Proofs.QuicStreamTellRISCV64GateSites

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

def deferredLog (b : Buffers) : List Event :=
  [⟨address b.entry 50,fetchWidth (address b.entry 50) 50,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[(.read,b.stream+32,8)]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[]⟩,
   ⟨address b.entry 72,fetchWidth (address b.entry 72) 72,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 76,fetchWidth (address b.entry 76) 76,[]⟩,
   ⟨address b.entry 80,fetchWidth (address b.entry 80) 80,[]⟩,
   ⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 182,fetchWidth (address b.entry 182) 182,[]⟩,
   ⟨address b.entry 186,fetchWidth (address b.entry 186) 186,[]⟩,
   ⟨address b.entry 862,fetchWidth (address b.entry 862) 862,[]⟩]

theorem deferredScope (e : Loaded l a) : Scoped .linuxRV a.b (deferredLog a.b) := by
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
  refine Scoped.cons (g.observed (d := 178)
    (by change 178 + _ ≤ 900;have := (fw 178).2;omega) (fw 178).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl (g.streamRead (d := 48) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 182)
    (by change 182 + _ ≤ 900;have := (fw 182).2;omega) (fw 182).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 186)
    (by change 186 + _ ≤ 900;have := (fw 186).2;omega) (fw 186).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 862)
    (by change 862 + _ ≤ 900;have := (fw 862).2;omega) (fw 862).1 noAccess) ?_
  exact .empty

theorem deferGate (e : Loaded l a) (c : Children RAMMachine)
    (h : Deferred a.b (bytes a a.initial) a.queue) :
    ∃ s t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) :: (initLog a.b).map Observation.step) a.initial s ∧
      Path engine .linuxRV a.b (prepareLog a.b ++ deferredLog a.b) s t ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t) (staged a) ∧
      AtReturn l a t 0 := by
  obtain ⟨s,u0,beg,prep,bank,p0,sp,arena,actions,freed,conn,stream⟩ := prepare e c
  have g := e.geometry
  let fl := flags (readState a.b (bytes a a.initial) a.queue)
  have pending : fl &&& 2 ≠ 0 := h.pending
  have localBit : fl &&& 1 = 0 := h.localStream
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
    (mappedWord (subvalid g.state hit3) rfl).trans ((bank.idWord g).trans h.unassigned)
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
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos localBit] at branch8
  obtain ⟨mv8,p9⟩ := branch8
  let u9 := jumpStep l.actualEntry 80 u8 (address l.actualEntry 178)
  change At (a := a) l u9 178 at p9
  have r8 := mv8.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 80,
    fetchWidth (address l.actualEntry 80) 80,[]⟩] u8 u9 at r8
  rw [← e.located.entry] at r8
  have ptr9 : HasWord u9 18 a.b.stream := by
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact stream
  have place9 : reg u9 .x18 = a.b.stream := by
    change u9.regs.get? .x18 = some a.b.stream at ptr9
    simp [reg,ptr9]
  have hit9 := g.streamRead (d := 48) (n := 8) (by decide) (by decide)
  have rd9 : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,g.streamAligned (d := 48) (by decide) (by decide),.inl hit9⟩
  have val9 : mappedBytes (mapping a u9) (a.b.stream+48) 8 = fl :=
    (mappedWord (subvalid g.state hit9) rfl).trans (bank.flagsWord g a.queue)
  obtain ⟨mv9,p10⟩ := one_load8 e p9 (src := 18) (dst := 5) (by decide +kernel)
    (inst178 u9 (e.controls _ p9.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr9 48 rfl (a.b.stream+48) rfl rd9 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val9] at mv9 p10
  let u10 := regStep l.actualEntry 178 u9 5 fl
  change At (a := a) l u10 182 at p10
  have r9 := mv9.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 178,
    fetchWidth (address l.actualEntry 178) 178,[(.read,reg u9 .x18+48,8)]⟩] u9 u10 at r9
  rw [← e.located.entry,place9] at r9
  have h10 : HasWord u10 5 fl := word_set (validReg _ (by decide)) _
  obtain ⟨mv10,p11⟩ := one_andi e p10 (src := 5) (dst := 5) (by decide +kernel)
    (inst182 u10 (e.controls _ p10.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h10 2 rfl
  let u11 := regStep l.actualEntry 182 u10 5 (fl &&& 2)
  change At (a := a) l u11 186 at p11
  have r10 := mv10.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 182,
    fetchWidth (address l.actualEntry 182) 182,[]⟩] u10 u11 at r10
  rw [← e.located.entry] at r10
  have h11 : HasWord u11 5 (fl &&& 2) := word_set (validReg _ (by decide)) _
  have branch11 := one_branch e p11 (lhs := 5) (rhs := 0) (target := 862) (by decide +kernel)
    (inst186 u11 (e.controls _ p11.frame).2.2)
    .ne 676 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    h11 rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos pending] at branch11
  obtain ⟨mv11,p12⟩ := branch11
  let u12 := jumpStep l.actualEntry 186 u11 (address l.actualEntry 862)
  change At (a := a) l u12 862 at p12
  have r11 := mv11.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 186,
    fetchWidth (address l.actualEntry 186) 186,[]⟩] u11 u12 at r11
  rw [← e.located.entry] at r11
  obtain ⟨mv12,p13⟩ := one_addi e p12 (src := 0) (dst := 10) (by decide +kernel)
    (inst862 u12 (e.controls _ p12.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u13 := regStep l.actualEntry 862 u12 10 0
  change At (a := a) l u13 864 at p13
  have r12 := mv12.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 862,
    fetchWidth (address l.actualEntry 862) 862,[]⟩] u12 u13 at r12
  rw [← e.located.entry] at r12
  have h13 : HasWord u13 10 0 := word_set (validReg _ (by decide)) _
  have gate : Path engine .linuxRV a.b (deferredLog a.b) u0 u13 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7.append (r8.append (r9.append (r10.append (r11.append r12)))))))))))
  have top : HasWord u13 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact sp
  have dest : HasWord u13 24 a.b.freed := by
    apply HasWord.regKeep _ (by decide)
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply jump_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply skip_keeps _ (by decide) (by decide)
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact freed
  refine ⟨s,u13,beg,prep.append gate,bank,p13,top,dest,h13,?_⟩
  exact ⟨fun i v mem => bank.value i v (List.mem_cons_of_mem _ mem)⟩

end Quic.StreamTell.RISCV64
