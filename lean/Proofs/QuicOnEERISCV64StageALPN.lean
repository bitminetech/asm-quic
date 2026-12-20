import Proofs.QuicOnEERISCV64CopyAt

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire}

def stageALPNLog (b : Buffers) : List Event :=
  [⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[(.write,slot .linuxRV b 0,8)]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[]⟩,
   ⟨address b.entry 242,fetchWidth (address b.entry 242) 242,[]⟩,
   ⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩,
   ⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩,
   ⟨address b.entry 250,fetchWidth (address b.entry 250) 250,[]⟩]

theorem stageALPNScope (e : Loaded l a) : Scoped .linuxRV a.b (stageALPNLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 238)
    (by change 238 + _ ≤ 388;have := (fw 238).2;omega) (fw 238).1 (singleAccess
      (x := (.write,slot .linuxRV a.b 0,8)) (g.slotWord (i := 0) (by omega)))) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 388;have := (fw 240).2;omega) (fw 240).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 242)
    (by change 242 + _ ≤ 388;have := (fw 242).2;omega) (fw 242).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by change 244 + _ ≤ 388;have := (fw 244).2;omega) (fw 244).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 388;have := (fw 248).2;omega) (fw 248).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 250)
    (by change 250 + _ ≤ 388;have := (fw 250).2;omega) (fw 250).1 noAccess) ?_
  exact .empty

theorem stageALPN (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 238 cur payload xs q mark 16) (len : payload.length = 9) :
    ∃ t, Route engine .linuxRV a.b c ((stageALPNLog a.b).map Observation.step) s t ∧
      CopyAt l a t cur payload xs q mark 0 := by
  have g := h.loop.scan
  have f := g.exit
  have nine := h.size
  rw [len] at nine
  have dst := wordSlot e.geometry (d := 112) (by decide) (by decide)
  obtain ⟨r0,p1⟩ := one_store8 e f.pc (base := 2) (src := 11)
    (by decide +kernel) (inst238 s (e.controls _ f.pc.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ 9
    (slot .linuxRV a.b 0) f.sp nine 112 rfl rfl dst.1 dst.1.2.1
  let u1 := storeStep l.actualEntry 238 s
    (a.physical (slot .linuxRV a.b 0)) 8 ((9 : Address).setWidth (8*8))
  change At (a := a) l u1 240 at p1
  have store : bytes a u1 = written (bytes a s) (slot .linuxRV a.b 0) 9 :=
    slot_store (s := s) (off := 238) (w := 9) e dst
  obtain ⟨change,count⟩ := stageLength e.geometry store
  have nine1 : HasWord u1 11 9 := HasWord.storeKeep nine
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 11) (dst := 5) (by decide +kernel)
    (inst240 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 9 rfl nine1 rfl
  let u2 := regStep l.actualEntry 240 u1 5 9
  change At (a := a) l u2 242 at p2
  obtain ⟨r2,p3⟩ := one_reg e p2 (n := 6) (by decide +kernel)
    (inst242 u2 (e.controls _ p2.frame).2.1) (validReg _ (by decide)) 8192
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u3 := regStep l.actualEntry 242 u2 6 8192
  change At (a := a) l u3 244 at p3
  have upper : HasWord u3 6 8192 := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 6) (dst := 6) (by decide +kernel)
    (inst244 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 8192 upper (-168) rfl
  let u4 := regStep l.actualEntry 244 u3 6 8024
  change At (a := a) l u4 248 at p4
  have offset : HasWord u4 6 8024 := word_set (validReg _ (by decide)) _
  have work : HasWord u4 26 a.b.work := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact g.work.storeKeep
  obtain ⟨r4,p5⟩ := one_add e p4 (lhs := 6) (rhs := 26) (dst := 6) (by decide +kernel)
    (inst248 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ offset work rfl
  rw [show (8024 : Address) + a.b.work = a.b.tls from BitVec.add_comm _ _] at r4 p5
  let u5 := regStep l.actualEntry 248 u4 6 a.b.tls
  change At (a := a) l u5 250 at p5
  have base : HasWord u5 6 a.b.tls := word_set (validReg _ (by decide)) _
  obtain ⟨r5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 6) (dst := 7) (by decide +kernel)
    (inst250 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl base rfl
  rw [show (0 : Address) + a.b.tls = a.b.tls by simp] at r5 p6
  let u6 := regStep l.actualEntry 250 u5 7 a.b.tls
  change At (a := a) l u6 252 at p6
  have keep {j : Nat} {w : Address} (safe : j ∈ [2,9,10,18,19,20,21,24,26])
      (before : HasWord s j w) : HasWord u6 j w := by
    have diff : ∀ i ∈ [2,9,10,18,19,20,21,24,26],
        xreg i ≠ xreg 5 ∧ xreg i ≠ xreg 6 ∧ xreg i ≠ xreg 7 := by decide +kernel
    obtain ⟨a5,a6,a7⟩ := diff _ safe
    apply HasWord.regKeep _ a7
    apply HasWord.regKeep _ a6
    apply HasWord.regKeep _ a6
    apply HasWord.regKeep _ a6
    apply HasWord.regKeep _ a5
    exact before.storeKeep
  have len6 : HasWord u6 5 9 := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact word_set (validReg _ (by decide)) _
  have events :
      [observe (address l.actualEntry 238) 238 s,observe (address l.actualEntry 240) 240 u1,
       observe (address l.actualEntry 242) 242 u2,observe (address l.actualEntry 244) 244 u3,
       observe (address l.actualEntry 248) 248 u4,observe (address l.actualEntry 250) 250 u5] =
      stageALPNLog a.b := by
    have addr : reg s .x2 + 112 = slot .linuxRV a.b 0 := by rw [reg2 f.sp];rfl
    unfold stageALPNLog
    rw [e.located.entry,← addr];rfl
  have path := r0.path.append (r1.path.append (r2.path.append (r3.path.append (r4.path.append r5.path))))
  change Path engine .linuxRV a.b [_,_,_,_,_,_] s u6 at path
  rw [events] at path
  have done := loopChange (t := u6) e h.loop change p6 (by
    intro j w hj val
    apply keep _ val
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  refine ⟨u6,.block path (stageALPNScope e),⟨done,h.input.preserved e.geometry change.kept,
    len,count,?_⟩,?_,?_,len6,base.regKeep (by decide)⟩
  · intro i hi;omega
  · rw [plus_zero];exact keep (by decide) h.start
  · rw [plus_zero];exact word_set (validReg _ (by decide)) _

end Quic.OnEE.RISCV64
