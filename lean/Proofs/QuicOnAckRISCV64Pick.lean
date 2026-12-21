import Proofs.QuicOnAckRISCV64Enter
import Proofs.QuicOnAckRISCV64SpaceBack
import Proofs.QuicOnAckFields
import Proofs.QuicOnAckRISCV64Logic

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
variable {m : Bytes} {q : Request} {k : SpaceID}

def frozen (a : Invocation) (q : Request) (m : Bytes) : List (Nat × Address) :=
  (144,snapshot a.b m)::saved a.initial

def pickLog (b : Buffers) : List Event :=
  [⟨address b.entry 54,fetchWidth (address b.entry 54) 54,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 58,fetchWidth (address b.entry 58) 58,[]⟩,
   ⟨address b.entry 62,fetchWidth (address b.entry 62) 62,[]⟩,
   ⟨address b.entry 66,fetchWidth (address b.entry 66) 66,[(.write,cell .linuxRV b 144,8)]⟩,
   ⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[]⟩,
   ⟨address b.entry 70,fetchWidth (address b.entry 70) 70,[(.write,cell .linuxRV b 176,8)]⟩,
   ⟨address b.entry 72,fetchWidth (address b.entry 72) 72,[]⟩,
   ⟨address b.entry 74,fetchWidth (address b.entry 74) 74,[]⟩]

theorem pickScope (e : Loaded l a) : Scoped .linuxRV a.b (pickLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 54)
    (by change 54 + _ ≤ 752;have := (fw 54).2;omega) (fw 54).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 58)
    (by change 58 + _ ≤ 752;have := (fw 58).2;omega) (fw 58).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 62)
    (by change 62 + _ ≤ 752;have := (fw 62).2;omega) (fw 62).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 66)
    (by change 66 + _ ≤ 752;have := (fw 66).2;omega) (fw 66).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 144,8)) (.inr (g.frameWord (off := 144) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 68)
    (by change 68 + _ ≤ 752;have := (fw 68).2;omega) (fw 68).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 70)
    (by change 70 + _ ≤ 752;have := (fw 70).2;omega) (fw 70).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 176,8)) (.inr (g.frameWord (off := 176) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by change 72 + _ ≤ 752;have := (fw 72).2;omega) (fw 72).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 74)
    (by change 74 + _ ≤ 752;have := (fw 74).2;omega) (fw 74).1 noAccess) ?_
  exact .empty


theorem pick (e : Loaded l a) (act : Active l a q s 54)
    (bank : Installed .linuxRV a.b m (bytes a s) (saved a.initial))
    (batch : HasWord s 23 0) (key : q.space = k.value) :
    ∃ t, Path engine .linuxRV a.b (pickLog a.b) s t ∧
      Active l a q t 76 ∧ Installed .linuxRV a.b m (bytes a t)
        ((176,k.value)::frozen a q m) ∧
      HasWord t 23 0 ∧ HasWord t 10 (spaceIn .linuxRV a.b) ∧
      HasWord t 11 (spaceOut .linuxRV a.b) := by
  have g := e.geometry
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : At (a := a) l u0 54 := act.atSite
  have rd0 : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,g.connAligned (d := 72) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (a.b.connection+72) 8 = wordAt m (a.b.connection+72) :=
    (mappedWord fit rfl).trans (bank.field g (d := 72) (by decide))
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst54 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ act.connection 72 rfl (a.b.connection+72) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 54 u0 5 (wordAt m (a.b.connection+72))
  change At (a := a) l u1 58 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 54,
    fetchWidth (address l.actualEntry 54) 54,[(.read,reg u0 .x9+72,8)]⟩] u0 u1 at r0
  have conn : reg u0 .x9 = a.b.connection := by
    have src := act.connection
    change u0.regs.get? .x9 = some a.b.connection at src
    simp [reg,src]
  rw [← e.located.entry,conn] at r0
  have h1 : HasWord u1 5 (wordAt m (a.b.connection+72)) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_lui e p1
  let u2 := regStep l.actualEntry 58 u1 6 262144
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 58,
    fetchWidth (address l.actualEntry 58) 58,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 6 262144 := word_set (validReg _ (by decide)) _
  have left : HasWord u2 5 (wordAt m (a.b.connection+72)) := h1.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_and e p2 (lhs := 5) (rhs := 6) (dst := 5) (by decide +kernel)
    (inst62 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ left h2 rfl
  let u3 := regStep l.actualEntry 62 u2 5 (snapshot a.b m)
  change At (a := a) l u3 66 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 62,
    fetchWidth (address l.actualEntry 62) 62,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 5 (snapshot a.b m) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact act.sp
  have ok3 := wordSlot (a := a) g (d := 144) (by decide) (by decide)
  let u4 := storeStep l.actualEntry 66 u3 (a.physical (cell .linuxRV a.b 144)) 8
    ((snapshot a.b m).setWidth (8*8))
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 5) (by decide +kernel)
    (inst66 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (snapshot a.b m) (cell .linuxRV a.b 144) sp3 h3 144 rfl rfl ok3.1 ok3.1.2.1
  change At (a := a) l u4 68 at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.storeKeep
  have m3 := slot_store (off := 66) (w := snapshot a.b m) (s := u3) e ok3
  have b3 := bank.push g (i := 144) (by decide) (by decide) (by simp [saved]) m3
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 66,
    fetchWidth (address l.actualEntry 66) 66,[(.write,reg u3 .x2 + 144,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 sp3] at r3
  have index : HasWord u4 18 k.value := by
    apply HasWord.storeKeep
    iterate 3 (apply HasWord.regKeep _ (by decide))
    rw [← key]
    exact act.space
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 18) (dst := 11) (by decide +kernel)
    (inst68 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl index rfl
  rw [show (0 : Address)+k.value = k.value by simp] at mv4 p5
  let u5 := regStep l.actualEntry 68 u4 11 (k.value)
  change At (a := a) l u5 70 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 68,
    fetchWidth (address l.actualEntry 68) 68,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 11 (k.value) := word_set (validReg _ (by decide)) _
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.regKeep (by decide)
  have ok5 := wordSlot (a := a) g (d := 176) (by decide) (by decide)
  let u6 := storeStep l.actualEntry 70 u5 (a.physical (cell .linuxRV a.b 176)) 8
    ((k.value).setWidth (8*8))
  obtain ⟨mv5,p6⟩ := one_store8 e p5 (base := 2) (src := 11) (by decide +kernel)
    (inst70 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (k.value) (cell .linuxRV a.b 176) sp5 h5 176 rfl rfl ok5.1 ok5.1.2.1
  change At (a := a) l u6 72 at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.storeKeep
  have m5 := slot_store (off := 70) (w := k.value) (s := u5) e ok5
  have b5 := b3.push g (i := 176) (by decide) (by decide) (by simp [saved]) m5
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 70,
    fetchWidth (address l.actualEntry 70) 70,[(.write,reg u5 .x2 + 176,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,reg2 sp5] at r5
  obtain ⟨mv6,p7⟩ := one_addi e (off := 72) p6 (src := 2) (dst := 10) (by decide +kernel)
    (inst72 u6 (e.controls _ p6.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp6 176 rfl
  let u7 := regStep l.actualEntry 72 u6 10 (spaceIn .linuxRV a.b)
  change At (a := a) l u7 74 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 72,
    fetchWidth (address l.actualEntry 72) 72,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 10 (spaceIn .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.regKeep (by decide)
  obtain ⟨mv7,p8⟩ := one_addi e (off := 74) p7 (src := 2) (dst := 11) (by decide +kernel)
    (inst74 u7 (e.controls _ p7.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp7 184 rfl
  let u8 := regStep l.actualEntry 74 u7 11 (spaceOut .linuxRV a.b)
  change At (a := a) l u8 76 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 74,
    fetchWidth (address l.actualEntry 74) 74,[]⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  have h8 : HasWord u8 11 (spaceOut .linuxRV a.b) := word_set (validReg _ (by decide)) _
  refine ⟨u8,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6.append (r7))))))),⟨p8,sp7.regKeep (by decide),?_,?_,?_,?_,?_,?_⟩,b5,?_,h7.regKeep (by decide),h8⟩
  all_goals
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    apply HasWord.storeKeep
    iterate 3 (apply HasWord.regKeep _ (by decide))
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact batch

end Quic.OnAck.RISCV64
