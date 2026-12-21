import Proofs.QuicOnAckRISCV64ChooseDelay
import Proofs.QuicOnAckSampleArgs

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}


structure SampleRegs (a : Invocation) (s : RAMMachine) : Prop where
  conn : HasWord s 10 a.b.connection
  latest : HasWord s 11 (latestPtr .linuxRV a.b)
  delay : HasWord s 12 (delayPtr .linuxRV a.b)
  now : HasWord s 13 a.b.clock

def prepareSampleLog (b : Buffers) : List Event :=
  [⟨address b.entry 502,fetchWidth (address b.entry 502) 502,[(.write,cell .linuxRV b 136,8)]⟩,
   ⟨address b.entry 504,fetchWidth (address b.entry 504) 504,[]⟩,
   ⟨address b.entry 506,fetchWidth (address b.entry 506) 506,[]⟩,
   ⟨address b.entry 508,fetchWidth (address b.entry 508) 508,[]⟩,
   ⟨address b.entry 510,fetchWidth (address b.entry 510) 510,[]⟩]

theorem prepareSampleScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareSampleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 502)
    (by change 502 + _ ≤ 752;have := (fw 502).2;omega) (fw 502).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 136,8)) (.inr (g.frameWord (off := 136) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 504)
    (by change 504 + _ ≤ 752;have := (fw 504).2;omega) (fw 504).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 506)
    (by change 506 + _ ≤ 752;have := (fw 506).2;omega) (fw 506).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 508)
    (by change 508 + _ ≤ 752;have := (fw 508).2;omega) (fw 508).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 510)
    (by change 510 + _ ≤ 752;have := (fw 510).2;omega) (fw 510).1 noAccess) ?_
  exact .empty


theorem prepareSample (e : Loaded l a) (h : Sampled l a q k m u z v s 502)
    (due : HasWord s 5 (ackDelay q)) :
    ∃ t, Path engine .linuxRV a.b (prepareSampleLog a.b) s t ∧
      Active l a q t 514 ∧
      Installed .linuxRV a.b u (bytes a t)
        (sampleSlots .linuxRV v (ackDelay q) (localSlots a q k m z)) ∧
      SampleRegs a t ∧ HasWord t 23 z.flags ∧ HasWord t 24 (k.ptr a.b) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 502 := act.atSite
  have sp0 := act.sp
  have h0 := due
  have ok0 := wordSlot (a := a) g (d := 136) (by decide) (by decide)
  let u1 := storeStep l.actualEntry 502 u0 (a.physical (cell .linuxRV a.b 136)) 8
    ((ackDelay q).setWidth (8*8))
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 5) (by decide +kernel)
    (inst502 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (ackDelay q) (cell .linuxRV a.b 136) sp0 h0 136 rfl rfl ok0.1 ok0.1.2.1
  change At (a := a) l u1 504 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.storeKeep
  have m0 := slot_store (off := 502) (w := ackDelay q) (s := u0) e ok0
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 502,
    fetchWidth (address l.actualEntry 502) 502,[(.write,reg u0 .x2 + 136,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 sp0] at r0
  have bank := h.bank.push g (i := 136) (w := ackDelay q)
    (by decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) m0
  have conn : HasWord u1 9 a.b.connection := act.connection.storeKeep
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst504 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl conn rfl
  rw [show (0 : Address)+a.b.connection = a.b.connection by simp] at mv1 p2
  let u2 := regStep l.actualEntry 504 u1 10 (a.b.connection)
  change At (a := a) l u2 506 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 504,
    fetchWidth (address l.actualEntry 504) 504,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_addi e (off := 506) p2 (src := 2) (dst := 11) (by decide +kernel)
    (inst506 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 128 rfl
  let u3 := regStep l.actualEntry 506 u2 11 (latestPtr .linuxRV a.b)
  change At (a := a) l u3 508 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 506,
    fetchWidth (address l.actualEntry 506) 506,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 11 (latestPtr .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  obtain ⟨mv3,p4⟩ := one_addi e (off := 508) p3 (src := 2) (dst := 12) (by decide +kernel)
    (inst508 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp3 136 rfl
  let u4 := regStep l.actualEntry 508 u3 12 (delayPtr .linuxRV a.b)
  change At (a := a) l u4 510 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 508,
    fetchWidth (address l.actualEntry 508) 508,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 12 (delayPtr .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have ar : HasWord u4 25 a.b.arena := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact act.arena.storeKeep
  obtain ⟨mv4,p5⟩ := one_addi e (off := 510) p4 (src := 25) (dst := 13) (by decide +kernel)
    (inst510 u4 (e.controls _ p4.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ar 208 rfl
  let u5 := regStep l.actualEntry 510 u4 13 (a.b.clock)
  change At (a := a) l u5 514 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 510,
    fetchWidth (address l.actualEntry 510) 510,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 13 (a.b.clock) := word_set (validReg _ (by decide)) _
  have args : SampleRegs a u5 := by
    refine ⟨?_,?_,h4.regKeep (by decide),h5⟩
    · iterate 3 (apply HasWord.regKeep _ (by decide))
      exact h2
    · iterate 2 (apply HasWord.regKeep _ (by decide))
      exact h3
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨p5,?_,?_,?_,?_,?_,?_,?_⟩,bank,args,?_,?_⟩
  all_goals iterate 4 (apply HasWord.regKeep _ (by decide))
  all_goals apply HasWord.storeKeep
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

end Quic.OnAck.RISCV64
