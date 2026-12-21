import Proofs.QuicFrameAckRISCV64EcnTest
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64EcnSites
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

def ecnPrepLog (b : Buffers) : List Event :=
  [⟨address b.entry 408,fetchWidth (address b.entry 408) 408,[(.read,cell .linuxRV b 232,8)]⟩,
   ⟨address b.entry 410,fetchWidth (address b.entry 410) 410,[]⟩,
   ⟨address b.entry 414,fetchWidth (address b.entry 414) 414,[]⟩,
   ⟨address b.entry 418,fetchWidth (address b.entry 418) 418,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 420,fetchWidth (address b.entry 420) 420,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 422,fetchWidth (address b.entry 422) 422,[]⟩,
   ⟨address b.entry 424,fetchWidth (address b.entry 424) 424,[]⟩]

theorem ecnPrepScope (e : Loaded l a) : Scoped .linuxRV a.b (ecnPrepLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 408)
    (by change 408 + _ ≤ 536;have := (fw 408).2;omega) (fw 408).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 232,8)) (.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 410)
    (by change 410 + _ ≤ 536;have := (fw 410).2;omega) (fw 410).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 414)
    (by change 414 + _ ≤ 536;have := (fw 414).2;omega) (fw 414).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 418)
    (by change 418 + _ ≤ 536;have := (fw 418).2;omega) (fw 418).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (.inr (.inr (.inr (g.frameWord (off := 112) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by change 420 + _ ≤ 536;have := (fw 420).2;omega) (fw 420).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (.inr (.inr (.inr (g.frameWord (off := 120) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 422)
    (by change 422 + _ ≤ 536;have := (fw 422).2;omega) (fw 422).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by change 424 + _ ≤ 536;have := (fw 424).2;omega) (fw 424).1 noAccess) ?_
  exact .empty

theorem ecnPrep (e : Loaded l a) {q : Input} {u0 : RAMMachine} {m : Bytes}
    {ys : Slots} {i prior index : Nat}
    (act : Active l a q u0 408)
    (bank : Working .linuxRV a.b m (bytes a u0) (loopSlots a 0 prior index) ys)
    (cursor : HasWord u0 18 (a.b.packet + BitVec.ofNat 64 i))
    (stop : HasWord u0 19 (packetEnd a.b))
    (count : HasWord u0 24 (BitVec.ofNat 64 index)) :
    ∃ t, Path engine .linuxRV a.b (ecnPrepLog a.b) u0 t ∧
      Active l a q t 426 ∧
      Working .linuxRV a.b m (bytes a t)
        ((120,BitVec.ofNat 64 a.b.stop)::(112,BitVec.ofNat 64 i)::loopSlots a 0 prior index) ys ∧
      HasWord t 10 (a.b.packet) ∧
      HasWord t 11 (cell .linuxRV a.b 112) ∧
      HasWord t 12 (cell .linuxRV a.b 128) ∧
      HasWord t 24 (BitVec.ofNat 64 index) := by
  have g := e.geometry
  have p0 := act.atSite
  have pkt : wordAt (bytes a u0) (cell .linuxRV a.b 232) = a.b.packet :=
    bank.bank.value 232 _ (by simp [loopSlots,held])
  have rd0 : canRead a.b (cell .linuxRV a.b 232) 8 :=
    ⟨by decide,g.cellAlign (d := 232) (by decide) (by decide),(.inr (.inr (.inr (.inr (g.frameRead (d := 232) (by decide) (by decide))))))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 232) 8 = a.b.packet :=
    (mappedWord (g.frameFit (d := 232) (by decide)) rfl).trans pkt
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst408 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ act.sp 232 rfl (cell .linuxRV a.b 232) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 408 u0 10 a.b.packet
  change At (a := a) l u1 410 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 408,
    fetchWidth (address l.actualEntry 408) 408,[(.read,reg u0 .x2+232,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 act.sp] at r0
  have h1 : HasWord u1 10 a.b.packet := word_set (validReg _ (by decide)) _
  have from1 : HasWord u1 18 (a.b.packet + BitVec.ofNat 64 i) := by
    apply HasWord.regKeep _ (by decide)
    exact cursor
  have base1 : HasWord u1 10 a.b.packet := h1
  obtain ⟨mv1,p2⟩ := one_sub e p1 (lhs := 18) (rhs := 10) (dst := 5) (by decide +kernel)
    (inst410 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ from1 base1 rfl
  rw [BitVec.add_comm a.b.packet,BitVec.add_sub_cancel] at mv1 p2
  let u2 := regStep l.actualEntry 410 u1 5 (BitVec.ofNat 64 i)
  change At (a := a) l u2 414 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 410,
    fetchWidth (address l.actualEntry 410) 410,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 5 (BitVec.ofNat 64 i) := word_set (validReg _ (by decide)) _
  have from2 : HasWord u2 19 (a.b.packet + BitVec.ofNat 64 a.b.stop) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact stop
  have base2 : HasWord u2 10 a.b.packet := h1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_sub e p2 (lhs := 19) (rhs := 10) (dst := 6) (by decide +kernel)
    (inst414 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ from2 base2 rfl
  rw [BitVec.add_comm a.b.packet,BitVec.add_sub_cancel] at mv2 p3
  let u3 := regStep l.actualEntry 414 u2 6 (BitVec.ofNat 64 a.b.stop)
  change At (a := a) l u3 418 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 414,
    fetchWidth (address l.actualEntry 414) 414,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 6 (BitVec.ofNat 64 a.b.stop) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.sp
  have data3 : HasWord u3 5 (BitVec.ofNat 64 i) := h2.regKeep (by decide)
  have ok3 := wordSlot (a := a) g (d := 112) (by decide) (by decide)
  let u4 := storeStep l.actualEntry 418 u3 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 i).setWidth (8*8))
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 5) (by decide +kernel)
    (inst418 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 i) (cell .linuxRV a.b 112) sp3 data3 112 rfl rfl ok3.1 ok3.1.2.1
  have mem3 := slot_store (off := 418) (w := BitVec.ofNat 64 i) (s := u3) e ok3
  have b4 := bank.stackWrite g (i := 112) (by decide) (by simp [loopSlots,held,saved]) mem3
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 418,
    fetchWidth (address l.actualEntry 418) 418,[(.write,reg u3 .x2+112,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 sp3] at r3
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.sp
  have data4 : HasWord u4 6 (BitVec.ofNat 64 a.b.stop) := h3.storeKeep
  have ok4 := wordSlot (a := a) g (d := 120) (by decide) (by decide)
  let u5 := storeStep l.actualEntry 420 u4 (a.physical (cell .linuxRV a.b 120)) 8
    ((BitVec.ofNat 64 a.b.stop).setWidth (8*8))
  obtain ⟨mv4,p5⟩ := one_store8 e p4 (base := 2) (src := 6) (by decide +kernel)
    (inst420 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.stop) (cell .linuxRV a.b 120) sp4 data4 120 rfl rfl ok4.1 ok4.1.2.1
  have mem4 := slot_store (off := 420) (w := BitVec.ofNat 64 a.b.stop) (s := u4) e ok4
  have b5 := b4.stackWrite g (i := 120) (by decide) (by simp [loopSlots,held,saved]) mem4
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 420,
    fetchWidth (address l.actualEntry 420) 420,[(.write,reg u4 .x2+120,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,reg2 sp4] at r4
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := by
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.sp
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 11) (by decide +kernel)
    (inst422 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp5 112 rfl
  let u6 := regStep l.actualEntry 422 u5 11 (cell .linuxRV a.b 112)
  change At (a := a) l u6 424 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 422,
    fetchWidth (address l.actualEntry 422) 422,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 11 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact act.sp
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 12) (by decide +kernel)
    (inst424 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp6 128 rfl
  let u7 := regStep l.actualEntry 424 u6 12 (cell .linuxRV a.b 128)
  change At (a := a) l u7 426 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 424,
    fetchWidth (address l.actualEntry 424) 424,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 12 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  have packet : HasWord u7 10 a.b.packet := by
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    exact h1
  refine ⟨_,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),
    ⟨p7,?_,?_,?_,?_,?_,?_⟩,b5,packet,h6.regKeep (by decide),h7,?_⟩
  all_goals
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
    apply HasWord.regKeep _ (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact count

end Quic.FrameAck.RISCV64
