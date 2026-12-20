import Proofs.QuicStreamFrameRISCV64MoveSites


noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def moveLog (b : Buffers) : List Event :=
  [⟨address b.entry 28,fetchWidth (address b.entry 28) 28,[]⟩,
   ⟨address b.entry 30,fetchWidth (address b.entry 30) 30,[]⟩,
   ⟨address b.entry 32,fetchWidth (address b.entry 32) 32,[]⟩,
   ⟨address b.entry 34,fetchWidth (address b.entry 34) 34,[]⟩,
   ⟨address b.entry 36,fetchWidth (address b.entry 36) 36,[]⟩,
   ⟨address b.entry 38,fetchWidth (address b.entry 38) 38,[]⟩]

theorem moveScope (e : Loaded l a) : Scoped .linuxRV a.b (moveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 28)
    (by change 28 + _ ≤ 424;have := (fw 28).2;omega) (fw 28).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 30)
    (by change 30 + _ ≤ 424;have := (fw 30).2;omega) (fw 30).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 32)
    (by change 32 + _ ≤ 424;have := (fw 32).2;omega) (fw 32).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 34)
    (by change 34 + _ ≤ 424;have := (fw 34).2;omega) (fw 34).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 36)
    (by change 36 + _ ≤ 424;have := (fw 36).2;omega) (fw 36).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 38)
    (by change 38 + _ ≤ 424;have := (fw 38).2;omega) (fw 38).1 noAccess) ?_
  exact .empty

theorem moveArguments (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      (.step (observe a.b.entry 0 a.initial) ::
        ((initLog a.b).map Observation.step ++ (moveLog a.b).map Observation.step)) a.initial t ∧
    At (a := a) l t 40 ∧ Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
      (saved a.initial) ∧
    HasWord t 2 (a.b.fp .linuxRV) ∧
    HasWord t 25 a.b.arena ∧ HasWord t 18 a.b.stream ∧ HasWord t 20 a.b.request ∧
    HasWord t 21 a.b.packet ∧ HasWord t 19 a.b.output ∧ HasWord t 23 a.b.report := by
  obtain ⟨u0,beg,p0,bank,sp,arg0,arg1,arg2,arg3,arg4,arg5⟩ := prologue e c
  have src0 : HasWord u0 10 a.b.arena := by
    exact arg0
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 10) (dst := 25) (by decide +kernel)
    (inst28 u0 (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src0 rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv0 p1
  let u1 := regStep l.actualEntry 28 u0 25 a.b.arena
  change At (a := a) l u1 30 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 28,fetchWidth (address l.actualEntry 28) 28,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have src1 : HasWord u1 11 a.b.stream := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact arg1
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 11) (dst := 18) (by decide +kernel)
    (inst30 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src1 rfl
  rw [show (0 : Address) + a.b.stream = a.b.stream by simp] at mv1 p2
  let u2 := regStep l.actualEntry 30 u1 18 a.b.stream
  change At (a := a) l u2 32 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 30,fetchWidth (address l.actualEntry 30) 30,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have src2 : HasWord u2 12 a.b.request := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact arg2
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 12) (dst := 20) (by decide +kernel)
    (inst32 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src2 rfl
  rw [show (0 : Address) + a.b.request = a.b.request by simp] at mv2 p3
  let u3 := regStep l.actualEntry 32 u2 20 a.b.request
  change At (a := a) l u3 34 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 32,fetchWidth (address l.actualEntry 32) 32,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have src3 : HasWord u3 13 a.b.packet := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact arg3
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 13) (dst := 21) (by decide +kernel)
    (inst34 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src3 rfl
  rw [show (0 : Address) + a.b.packet = a.b.packet by simp] at mv3 p4
  let u4 := regStep l.actualEntry 34 u3 21 a.b.packet
  change At (a := a) l u4 36 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 34,fetchWidth (address l.actualEntry 34) 34,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have src4 : HasWord u4 14 a.b.output := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact arg4
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 14) (dst := 19) (by decide +kernel)
    (inst36 u4 (e.controls _ p4.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src4 rfl
  rw [show (0 : Address) + a.b.output = a.b.output by simp] at mv4 p5
  let u5 := regStep l.actualEntry 36 u4 19 a.b.output
  change At (a := a) l u5 38 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 36,fetchWidth (address l.actualEntry 36) 36,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have src5 : HasWord u5 15 a.b.report := by
    iterate 5 (apply HasWord.regKeep _ (by decide))
    exact arg5
  obtain ⟨mv5,p6⟩ := one_add e p5 (lhs := 0) (rhs := 15) (dst := 23) (by decide +kernel)
    (inst38 u5 (e.controls _ p5.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl src5 rfl
  rw [show (0 : Address) + a.b.report = a.b.report by simp] at mv5 p6
  let u6 := regStep l.actualEntry 38 u5 23 a.b.report
  change At (a := a) l u6 40 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 38,fetchWidth (address l.actualEntry 38) 38,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have tail : Path engine .linuxRV a.b (moveLog a.b) u0 u6 :=
    r0.append (r1.append (r2.append (r3.append (r4.append (r5)))))
  refine ⟨u6,.append beg (.block tail (moveScope e)),p6,bank,?_,?_,?_,?_,?_,?_,?_⟩
  · iterate 6 (apply HasWord.regKeep _ (by decide))
    exact sp
  · iterate 5 (apply HasWord.regKeep _ (by decide))
    exact word_set (validReg _ (by decide)) _
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact word_set (validReg _ (by decide)) _
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact word_set (validReg _ (by decide)) _
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact word_set (validReg _ (by decide)) _
  · iterate 1 (apply HasWord.regKeep _ (by decide))
    exact word_set (validReg _ (by decide)) _
  · exact word_set (validReg _ (by decide)) _

end Quic.StreamFrame.RISCV64
