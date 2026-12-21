import Proofs.QuicFrameAckRISCV64SpaceBack
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64DelaySites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def beforeSpaceLog (b : Buffers) : List Event :=
  [⟨address b.entry 84,fetchWidth (address b.entry 84) 84,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[(.read,workAt b 88,8)]⟩,
   ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[]⟩,
   ⟨address b.entry 92,fetchWidth (address b.entry 92) 92,[]⟩,
   ⟨address b.entry 94,fetchWidth (address b.entry 94) 94,[(.write,cell .linuxRV b 176,8)]⟩,
   ⟨address b.entry 96,fetchWidth (address b.entry 96) 96,[]⟩,
   ⟨address b.entry 98,fetchWidth (address b.entry 98) 98,[]⟩]

theorem beforeSpaceScope (e : Loaded l a) : Scoped .linuxRV a.b (beforeSpaceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 84)
    (by change 84 + _ ≤ 536;have := (fw 84).2;omega) (fw 84).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 232,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 86)
    (by change 86 + _ ≤ 536;have := (fw 86).2;omega) (fw 86).1 (singleAccess
      (x := (.read,workAt a.b 88,8)) (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 90)
    (by change 90 + _ ≤ 536;have := (fw 90).2;omega) (fw 90).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by change 92 + _ ≤ 536;have := (fw 92).2;omega) (fw 92).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 94)
    (by change 94 + _ ≤ 536;have := (fw 94).2;omega) (fw 94).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 176,8)) (.inr (.inr (.inr (g.frameWord (off := 176) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by change 96 + _ ≤ 536;have := (fw 96).2;omega) (fw 96).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 98)
    (by change 98 + _ ≤ 536;have := (fw 98).2;omega) (fw 98).1 noAccess) ?_
  exact .empty

theorem beforeSpace (e : Loaded l a) {u0 : RAMMachine} {m : Bytes} {q : Input} {k : SpaceID}
    {next : Address} {ys : Slots} (act : Active l a q u0 84) (id : q.space = k.value)
    (bank : Working .linuxRV a.b m (bytes a u0) (held a) ((88,next)::ys)) :
    ∃ t, Path engine .linuxRV a.b (beforeSpaceLog a.b) u0 t ∧
      Active l a q t (callOffset k.call) ∧
      Working .linuxRV a.b m (bytes a t) (spaceSlots (held a) k) ((88,next)::ys) ∧
      HasWord t 10 (spaceIn .linuxRV a.b) ∧ HasWord t 11 (spaceOut .linuxRV a.b) ∧
      HasWord t 18 (a.b.packet + next) ∧ (∀ v, HasWord u0 19 v → HasWord t 19 v) := by
  have g := e.geometry
  have pkt : wordAt (bytes a u0) (cell .linuxRV a.b 232) = a.b.packet :=
    bank.bank.value _ _ (by simp [held])
  have pos : wordAt (bytes a u0) (workAt a.b 88) = next := bank.work.value _ _ List.mem_cons_self
  have key := act.space
  rw [id] at key
  have p0 := act.atSite
  have sp := act.sp
  have work := act.work
  have b0 := bank
  have loc0 : reg u0 .x2 = a.b.fp .linuxRV := by
    change u0.regs.get? .x2 = some (a.b.fp .linuxRV) at sp
    simp [reg,sp]
  have rd0 : canRead a.b (cell .linuxRV a.b 232) 8 :=
    ⟨by decide,g.cellAlign (d := 232) (by decide) (by decide),
      (.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide))))))⟩
  have fit0 : (cell .linuxRV a.b 232).toNat + 8 ≤ 2^64 := g.frameFit (d := 232) (by decide)
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 232) 8 = a.b.packet :=
    (mappedWord fit0 rfl).trans (pkt)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 18) (by decide +kernel)
    (inst84 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ sp 232 rfl (cell .linuxRV a.b 232) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 84 u0 18 (a.b.packet)
  change At (a := a) l u1 86 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 84,
    fetchWidth (address l.actualEntry 84) 84,[(.read,reg u0 .x2+232,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,loc0] at r0
  have h1 : HasWord u1 18 (a.b.packet) := word_set (validReg _ (by decide)) _
  have k1_26 : HasWord u1 26 (a.b.work) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact work
  have loc1 : reg u1 .x26 = a.b.work := by
    change u1.regs.get? .x26 = some (a.b.work) at k1_26
    simp [reg,k1_26]
  have rd1 : canRead a.b (workAt a.b 88) 8 :=
    ⟨by decide,g.workAligned (d := 88) (by decide) (by decide),
      (.inr (.inr (.inr (.inl (g.workHit (d := 88) (by decide) (by decide))))))⟩
  have fit1 : (workAt a.b 88).toNat + 8 ≤ 2^64 := g.workFit (d := 88) (by decide)
  have val1 : mappedBytes (mapping a u1) (workAt a.b 88) 8 = next :=
    (mappedWord fit1 rfl).trans (pos)
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 26) (dst := 5) (by decide +kernel)
    (inst86 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ k1_26 88 rfl (workAt a.b 88) rfl rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 86 u1 5 (next)
  change At (a := a) l u2 90 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 86,
    fetchWidth (address l.actualEntry 86) 86,[(.read,reg u1 .x26+88,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,loc1] at r1
  have h2 : HasWord u2 5 (next) := word_set (validReg _ (by decide)) _
  have k2_18 : HasWord u2 18 (a.b.packet) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h1
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 18) (rhs := 5) (dst := 18) (by decide +kernel)
    (inst90 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.packet) _ k2_18 h2 rfl
  let u3 := regStep l.actualEntry 90 u2 18 (a.b.packet+next)
  change At (a := a) l u3 92 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 90,
    fetchWidth (address l.actualEntry 90) 90,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 18 (a.b.packet+next) := word_set (validReg _ (by decide)) _
  have k3_20 : HasWord u3 20 (k.value) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact key
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst92 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (0) _ rfl k3_20 rfl
  rw [show (0 : Address) + (k.value) = k.value by simp] at mv3 p4
  let u4 := regStep l.actualEntry 92 u3 11 (k.value)
  change At (a := a) l u4 94 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 92,
    fetchWidth (address l.actualEntry 92) 92,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 11 (k.value) := word_set (validReg _ (by decide)) _
  have k4_2 : HasWord u4 2 (a.b.fp .linuxRV) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact sp
  have loc4 : reg u4 .x2 = a.b.fp .linuxRV := by
    change u4.regs.get? .x2 = some (a.b.fp .linuxRV) at k4_2
    simp [reg,k4_2]
  have ok4 := wordSlot (a := a) g (d := 176) (by decide) (by decide)
  let u5 := storeStep l.actualEntry 94 u4 (a.physical (cell .linuxRV a.b 176)) 8
    ((k.value : Address).setWidth (8*8))
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 2) (src := 11) (by decide +kernel)
    (inst94 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (k.value) (cell .linuxRV a.b 176) k4_2 h4 176 rfl rfl ok4.1 ok4.1.2.1
  have m4 := slot_store (off := 94) (w := k.value) (s := u4) e ok4
  have b1 := b0.stackWrite g (i := 176) (by decide) (by simp [held,saved]) m4
  change At (a := a) l u5 96 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 94,
    fetchWidth (address l.actualEntry 94) 94,[(.write,reg u4 .x2+176,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,loc4] at r4
  have k5_2 : HasWord u5 2 (a.b.fp .linuxRV) := by
    apply HasWord.storeKeep
    exact k4_2
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 10) (by decide +kernel)
    (inst96 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) k5_2 176 rfl
  let u6 := regStep l.actualEntry 96 u5 10 (spaceIn .linuxRV a.b)
  change At (a := a) l u6 98 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 96,
    fetchWidth (address l.actualEntry 96) 96,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 10 (spaceIn .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have k6_2 : HasWord u6 2 (a.b.fp .linuxRV) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact k5_2
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 11) (by decide +kernel)
    (inst98 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) (a.b.fp .linuxRV) k6_2 184 rfl
  let u7 := regStep l.actualEntry 98 u6 11 (spaceOut .linuxRV a.b)
  change At (a := a) l u7 100 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 98,
    fetchWidth (address l.actualEntry 98) 98,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 11 (spaceOut .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have k7_2 : HasWord u7 2 (a.b.fp .linuxRV) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact k6_2
  have k7_25 : HasWord u7 25 (a.b.arena) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.arena
  have k7_26 : HasWord u7 26 (a.b.work) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact k1_26
  have k7_20 : HasWord u7 20 (k.value) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact k3_20
  have k7_9 : HasWord u7 9 (a.b.connection) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.connection
  have k7_21 : HasWord u7 21 (a.b.work+128) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.ranges
  have k7_10 : HasWord u7 10 (spaceIn .linuxRV a.b) := by
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h6
  have k7_18 : HasWord u7 18 (a.b.packet+next) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    iterate 1 (apply HasWord.regKeep _ (by decide))
    exact h3
  have space : HasWord u7 20 q.space := by rw [id];exact k7_20
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨p7,k7_2,k7_25,k7_26,space,k7_9,k7_21⟩,b1,k7_10,h7,k7_18,?_⟩
  intro v h
  iterate 2 (apply HasWord.regKeep _ (by decide))
  apply HasWord.storeKeep
  iterate 4 (apply HasWord.regKeep _ (by decide))
  exact h

end Quic.FrameAck.RISCV64
