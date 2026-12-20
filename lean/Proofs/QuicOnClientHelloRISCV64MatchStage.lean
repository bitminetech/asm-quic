import Proofs.QuicOnClientHelloRISCV64MatchStageSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

namespace Sig

def prepareCopyLog (b : Buffers) : List Event :=
  [⟨address b.entry 1172,fetchWidth (address b.entry 1172) 1172,[(.write,slot .linuxRV b 0,8)]⟩,
   ⟨address b.entry 1174,fetchWidth (address b.entry 1174) 1174,[]⟩,
   ⟨address b.entry 1176,fetchWidth (address b.entry 1176) 1176,[]⟩,
   ⟨address b.entry 1180,fetchWidth (address b.entry 1180) 1180,[]⟩,
   ⟨address b.entry 1182,fetchWidth (address b.entry 1182) 1182,[]⟩]

theorem prepareCopyScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareCopyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1172)
    (by change 1172 + _ ≤ 1482;have := (fw 1172).2;omega) (fw 1172).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 1174)
    (by change 1174 + _ ≤ 1482;have := (fw 1174).2;omega) (fw 1174).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1176)
    (by change 1176 + _ ≤ 1482;have := (fw 1176).2;omega) (fw 1176).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1180)
    (by change 1180 + _ ≤ 1482;have := (fw 1180).2;omega) (fw 1180).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1182)
    (by change 1182 + _ ≤ 1482;have := (fw 1182).2;omega) (fw 1182).1 noAccess) ?_
  exact .empty

theorem prepareCopy (e : Loaded l a) (c : Children RAMMachine)
    (h : SizedAt l a s 1172 cur payload xs q mark) (len : payload.length ≤ 4080) :
    ∃ t, Route engine .linuxRV a.b c ((prepareCopyLog a.b).map Observation.step) s t ∧
      CopyAt .signature l a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have length := h.count
  have dst := wordSlot e.geometry (d := 112) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e f.pc (base := 2) (src := 5)
    (by decide +kernel) (inst1172 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 payload.length)
    (slot .linuxRV a.b 0) f.sp length 112 rfl rfl dst.1 dst.1.2.1
  let u1 := storeStep l.actualEntry 1172 s
    (a.physical (slot .linuxRV a.b 0)) 8 ((BitVec.ofNat 64 payload.length).setWidth (8*8))
  change At (a := a) l u1 1174 at p1
  have store : bytes a u1 = written (bytes a s) (slot .linuxRV a.b 0) (BitVec.ofNat 64 payload.length) :=
    slot_store (s := s) (off := 1172) (w := BitVec.ofNat 64 payload.length) e dst
  obtain ⟨change,count⟩ := stageLength e.geometry store
  obtain ⟨r2,p3⟩ := one_reg e p1 (n := 6) (by decide +kernel)
    (inst1174 u1 (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 8192
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u3 := regStep l.actualEntry 1174 u1 6 8192
  change At (a := a) l u3 1176 at p3
  have upper : HasWord u3 6 8192 := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 6) (dst := 6) (by decide +kernel)
    (inst1176 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 8192 upper (-168) rfl
  let u4 := regStep l.actualEntry 1176 u3 6 8024
  change At (a := a) l u4 1180 at p4
  have offset : HasWord u4 6 8024 := word_set (validReg _ (by decide)) _
  have work : HasWord u4 26 a.b.work := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact g.work.storeKeep
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 6) (rhs := 26) (dst := 6) (by decide +kernel)
    (inst1180 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ offset work rfl
  rw [show (8024 : Address) + a.b.work = a.b.stage from BitVec.add_comm _ _] at r4 p5
  let u5 := regStep l.actualEntry 1180 u4 6 a.b.stage
  change At (a := a) l u5 1182 at p5
  have base : HasWord u5 6 a.b.stage := word_set (validReg _ (by decide)) _
  obtain ⟨r5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 6) (dst := 7) (by decide +kernel)
    (inst1182 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl base rfl
  rw [show (0 : Address) + a.b.stage = a.b.stage by simp] at r5 p6
  let u6 := regStep l.actualEntry 1182 u5 7 a.b.stage
  change At (a := a) l u6 1184 at p6
  have keep {j : Nat} {w : Address} (safe : j ∈ [2,9,10,18,19,20,21,22,24,25,26])
      (before : HasWord s j w) : HasWord u6 j w := by
    have diff : ∀ i ∈ [2,9,10,18,19,20,21,22,24,25,26],
        xreg i ≠ xreg 5 ∧ xreg i ≠ xreg 6 ∧ xreg i ≠ xreg 7 := by decide +kernel
    obtain ⟨a5,a6,a7⟩ := diff _ safe
    apply HasWord.regKeep _ a7
    apply HasWord.regKeep _ a6
    apply HasWord.regKeep _ a6
    apply HasWord.regKeep _ a6
    exact before.storeKeep
  have len6 : HasWord u6 5 (BitVec.ofNat 64 payload.length) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact length.storeKeep
  have events :
      [observe (address l.actualEntry 1172) 1172 s,
       observe (address l.actualEntry 1174) 1174 u1,observe (address l.actualEntry 1176) 1176 u3,
       observe (address l.actualEntry 1180) 1180 u4,observe (address l.actualEntry 1182) 1182 u5] =
      prepareCopyLog a.b := by
    have addr : reg s .x2 + 112 = slot .linuxRV a.b 0 := by rw [reg2 f.sp];rfl
    unfold prepareCopyLog
    rw [e.located.entry,← addr];rfl
  have path := r0.path.append (r2.path.append (r3.path.append (r4.path.append r5.path)))
  change Path engine .linuxRV a.b [_,_,_,_,_] s u6 at path
  rw [events] at path
  have memory : bytes a u6 = bytes a u1 := bytes_mem_congr rfl
  have finalChange : LocalChange .linuxRV a.b (bytes a s) (bytes a u6) := by
    rw [memory]; exact change
  have done := loopChange (t := u6) e h.loop finalChange p6 (by
    intro j w hj val
    apply keep _ val
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨u6,.block path (prepareCopyScope e),⟨done,h.input.preserved e.geometry finalChange.kept,
    len,by rw [memory];exact count,?_⟩,?_,?_,len6,base.regKeep (by decide)⟩
  · intro i hi;omega
  · rw [plus_zero];exact keep (by decide) h.start
  · rw [plus_zero];exact word_set (validReg _ (by decide)) _

end Sig

namespace Alpn

def prepareCopyLog (b : Buffers) : List Event :=
  [⟨address b.entry 1238,fetchWidth (address b.entry 1238) 1238,[(.write,slot .linuxRV b 0,8)]⟩,
   ⟨address b.entry 1240,fetchWidth (address b.entry 1240) 1240,[]⟩,
   ⟨address b.entry 1242,fetchWidth (address b.entry 1242) 1242,[]⟩,
   ⟨address b.entry 1246,fetchWidth (address b.entry 1246) 1246,[]⟩,
   ⟨address b.entry 1248,fetchWidth (address b.entry 1248) 1248,[]⟩]

theorem prepareCopyScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareCopyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1238)
    (by change 1238 + _ ≤ 1482;have := (fw 1238).2;omega) (fw 1238).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 1240)
    (by change 1240 + _ ≤ 1482;have := (fw 1240).2;omega) (fw 1240).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1242)
    (by change 1242 + _ ≤ 1482;have := (fw 1242).2;omega) (fw 1242).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1246)
    (by change 1246 + _ ≤ 1482;have := (fw 1246).2;omega) (fw 1246).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1248)
    (by change 1248 + _ ≤ 1482;have := (fw 1248).2;omega) (fw 1248).1 noAccess) ?_
  exact .empty

theorem prepareCopy (e : Loaded l a) (c : Children RAMMachine)
    (h : SizedAt l a s 1238 cur payload xs q mark) (len : payload.length ≤ 4080) :
    ∃ t, Route engine .linuxRV a.b c ((prepareCopyLog a.b).map Observation.step) s t ∧
      CopyAt .alpn l a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have length := h.count
  have dst := wordSlot e.geometry (d := 112) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e f.pc (base := 2) (src := 5)
    (by decide +kernel) (inst1238 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ (BitVec.ofNat 64 payload.length)
    (slot .linuxRV a.b 0) f.sp length 112 rfl rfl dst.1 dst.1.2.1
  let u1 := storeStep l.actualEntry 1238 s
    (a.physical (slot .linuxRV a.b 0)) 8 ((BitVec.ofNat 64 payload.length).setWidth (8*8))
  change At (a := a) l u1 1240 at p1
  have store : bytes a u1 = written (bytes a s) (slot .linuxRV a.b 0) (BitVec.ofNat 64 payload.length) :=
    slot_store (s := s) (off := 1238) (w := BitVec.ofNat 64 payload.length) e dst
  obtain ⟨change,count⟩ := stageLength e.geometry store
  obtain ⟨r2,p3⟩ := one_reg e p1 (n := 6) (by decide +kernel)
    (inst1240 u1 (e.controls _ p1.frame).2.1) (validReg _ (by decide)) 8192
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u3 := regStep l.actualEntry 1240 u1 6 8192
  change At (a := a) l u3 1242 at p3
  have upper : HasWord u3 6 8192 := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 6) (dst := 6) (by decide +kernel)
    (inst1242 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 8192 upper (-168) rfl
  let u4 := regStep l.actualEntry 1242 u3 6 8024
  change At (a := a) l u4 1246 at p4
  have offset : HasWord u4 6 8024 := word_set (validReg _ (by decide)) _
  have work : HasWord u4 26 a.b.work := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact g.work.storeKeep
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 6) (rhs := 26) (dst := 6) (by decide +kernel)
    (inst1246 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ offset work rfl
  rw [show (8024 : Address) + a.b.work = a.b.stage from BitVec.add_comm _ _] at r4 p5
  let u5 := regStep l.actualEntry 1246 u4 6 a.b.stage
  change At (a := a) l u5 1248 at p5
  have base : HasWord u5 6 a.b.stage := word_set (validReg _ (by decide)) _
  obtain ⟨r5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 6) (dst := 7) (by decide +kernel)
    (inst1248 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl base rfl
  rw [show (0 : Address) + a.b.stage = a.b.stage by simp] at r5 p6
  let u6 := regStep l.actualEntry 1248 u5 7 a.b.stage
  change At (a := a) l u6 1250 at p6
  have keep {j : Nat} {w : Address} (safe : j ∈ [2,9,10,18,19,20,21,22,24,25,26])
      (before : HasWord s j w) : HasWord u6 j w := by
    have diff : ∀ i ∈ [2,9,10,18,19,20,21,22,24,25,26],
        xreg i ≠ xreg 5 ∧ xreg i ≠ xreg 6 ∧ xreg i ≠ xreg 7 := by decide +kernel
    obtain ⟨a5,a6,a7⟩ := diff _ safe
    apply HasWord.regKeep _ a7
    apply HasWord.regKeep _ a6
    apply HasWord.regKeep _ a6
    apply HasWord.regKeep _ a6
    exact before.storeKeep
  have len6 : HasWord u6 5 (BitVec.ofNat 64 payload.length) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact length.storeKeep
  have events :
      [observe (address l.actualEntry 1238) 1238 s,
       observe (address l.actualEntry 1240) 1240 u1,observe (address l.actualEntry 1242) 1242 u3,
       observe (address l.actualEntry 1246) 1246 u4,observe (address l.actualEntry 1248) 1248 u5] =
      prepareCopyLog a.b := by
    have addr : reg s .x2 + 112 = slot .linuxRV a.b 0 := by rw [reg2 f.sp];rfl
    unfold prepareCopyLog
    rw [e.located.entry,← addr];rfl
  have path := r0.path.append (r2.path.append (r3.path.append (r4.path.append r5.path)))
  change Path engine .linuxRV a.b [_,_,_,_,_] s u6 at path
  rw [events] at path
  have memory : bytes a u6 = bytes a u1 := bytes_mem_congr rfl
  have finalChange : LocalChange .linuxRV a.b (bytes a s) (bytes a u6) := by
    rw [memory]; exact change
  have done := loopChange (t := u6) e h.loop finalChange p6 (by
    intro j w hj val
    apply keep _ val
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨u6,.block path (prepareCopyScope e),⟨done,h.input.preserved e.geometry finalChange.kept,
    len,by rw [memory];exact count,?_⟩,?_,?_,len6,base.regKeep (by decide)⟩
  · intro i hi;omega
  · rw [plus_zero];exact keep (by decide) h.start
  · rw [plus_zero];exact word_set (validReg _ (by decide)) _

end Alpn

end Quic.OnClientHello.RISCV64
