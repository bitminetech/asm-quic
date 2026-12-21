import Proofs.QuicOnAckRISCV64GrowthValues
import Proofs.QuicOnAckRISCV64PrepareDetect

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

structure GrowthRegs (a : Invocation) (s : RAMMachine) : Prop where
  conn : HasWord s 10 (growthPtr a.b)
  sent : HasWord s 11 (sentPtr .linuxRV a.b)
  size : HasWord s 12 (sizePtr .linuxRV a.b)
  flag : HasWord s 13 (underusedPtr .linuxRV a.b)

def prepareGrowthLog (b : Buffers) : List Event :=
  [⟨address b.entry 614,fetchWidth (address b.entry 614) 614,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 616,fetchWidth (address b.entry 616) 616,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 618,fetchWidth (address b.entry 618) 618,[]⟩,
   ⟨address b.entry 622,fetchWidth (address b.entry 622) 622,[]⟩,
   ⟨address b.entry 626,fetchWidth (address b.entry 626) 626,[]⟩,
   ⟨address b.entry 628,fetchWidth (address b.entry 628) 628,[]⟩,
   ⟨address b.entry 630,fetchWidth (address b.entry 630) 630,[]⟩]

theorem prepareGrowthScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareGrowthLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 614)
    (by change 614 + _ ≤ 752;have := (fw 614).2;omega) (fw 614).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (.inr (g.frameWord (off := 120) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 616)
    (by change 616 + _ ≤ 752;have := (fw 616).2;omega) (fw 616).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (.inr (g.frameWord (off := 128) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 618)
    (by change 618 + _ ≤ 752;have := (fw 618).2;omega) (fw 618).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 622)
    (by change 622 + _ ≤ 752;have := (fw 622).2;omega) (fw 622).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 626)
    (by change 626 + _ ≤ 752;have := (fw 626).2;omega) (fw 626).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 628)
    (by change 628 + _ ≤ 752;have := (fw 628).2;omega) (fw 628).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 630)
    (by change 630 + _ ≤ 752;have := (fw 630).2;omega) (fw 630).1 noAccess) ?_
  exact .empty


theorem prepareGrowth {origin : RAMMachine} (e : Loaded l a)
    (h : Indexed (origin := origin) l a q k m u z n s 614)
    (sent : HasWord s 11 row.time) (size : HasWord s 12 (row.info &&& 65535)) :
    ∃ t, Path engine .linuxRV a.b (prepareGrowthLog a.b) s t ∧
      Active (origin := origin) l a q t 632 ∧
      Installed .linuxRV a.b u (bytes a t) (growthSlots .linuxRV row (scanSlots a q k m z n)) ∧
      GrowthRegs a t ∧ HasWord t 22 n ∧ HasWord t 23 z.flags ∧ HasWord t 24 (k.ptr a.b) := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 := act.atSite
  have sp0 := act.sp
  have h0 := sent
  have ok0 := wordSlot (a := a) g (d := 120) (by decide) (by decide)
  let u1 := storeStep l.actualEntry 614 u0 (a.physical (cell .linuxRV a.b 120)) 8
    ((row.time).setWidth (8*8))
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 11) (by decide +kernel)
    (inst614 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (row.time) (cell .linuxRV a.b 120) sp0 h0 120 rfl rfl ok0.1 ok0.1.2.1
  change At (origin := origin) (a := a) l u1 616 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.storeKeep
  have m0 := slot_store (off := 614) (w := row.time) (s := u0) e ok0
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 614,
    fetchWidth (address l.actualEntry 614) 614,[(.write,reg u0 .x2 + 120,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 sp0] at r0
  have bank1 := (h.bank e).push g (i := 120) (w := row.time)
    (by decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) m0
  have h1 : HasWord u1 12 (row.info &&& 65535) := size.storeKeep
  have ok1 := wordSlot (a := a) g (d := 128) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 616 u1 (a.physical (cell .linuxRV a.b 128)) 8
    ((row.info &&& 65535).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 12) (by decide +kernel)
    (inst616 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (row.info &&& 65535) (cell .linuxRV a.b 128) sp1 h1 128 rfl rfl ok1.1 ok1.1.2.1
  change At (origin := origin) (a := a) l u2 618 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 616) (w := row.info &&& 65535) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 616,
    fetchWidth (address l.actualEntry 616) 616,[(.write,reg u1 .x2 + 128,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank2 := bank1.push g (i := 128) (w := row.info &&& 65535)
    (by decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) m1
  have cc : HasWord u2 9 a.b.connection := act.connection.storeKeep.storeKeep
  obtain ⟨mv2,p3⟩ := one_addi e (off := 618) p2 (src := 9) (dst := 10) (by decide +kernel)
    (inst618 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ cc 2047 rfl
  let u3 := regStep l.actualEntry 618 u2 10 (a.b.connection+2047)
  change At (origin := origin) (a := a) l u3 622 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 618,
    fetchWidth (address l.actualEntry 618) 618,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 10 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_addi e (off := 622) p3 (src := 10) (dst := 10) (by decide +kernel)
    (inst622 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h3 185 rfl
  let u4 := regStep l.actualEntry 622 u3 10 (a.b.connection+2047+185)
  change At (origin := origin) (a := a) l u4 626 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 622,
    fetchWidth (address l.actualEntry 622) 622,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 10 (a.b.connection+2047+185) := word_set (validReg _ (by decide)) _
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact sp2
  obtain ⟨mv4,p5⟩ := one_addi e (off := 626) p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst626 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 120 rfl
  let u5 := regStep l.actualEntry 626 u4 11 (sentPtr .linuxRV a.b)
  change At (origin := origin) (a := a) l u5 628 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 626,
    fetchWidth (address l.actualEntry 626) 626,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 11 (sentPtr .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact sp2
  obtain ⟨mv5,p6⟩ := one_addi e (off := 628) p5 (src := 2) (dst := 12) (by decide +kernel)
    (inst628 u5 (e.controls _ p5.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp5 128 rfl
  let u6 := regStep l.actualEntry 628 u5 12 (sizePtr .linuxRV a.b)
  change At (origin := origin) (a := a) l u6 630 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 628,
    fetchWidth (address l.actualEntry 628) 628,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 12 (sizePtr .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact sp2
  obtain ⟨mv6,p7⟩ := one_addi e (off := 630) p6 (src := 2) (dst := 13) (by decide +kernel)
    (inst630 u6 (e.controls _ p6.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp6 144 rfl
  let u7 := regStep l.actualEntry 630 u6 13 (underusedPtr .linuxRV a.b)
  change At (origin := origin) (a := a) l u7 632 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 630,
    fetchWidth (address l.actualEntry 630) 630,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 13 (underusedPtr .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have cp : HasWord u4 10 (growthPtr a.b) := by
    rw [BitVec.add_assoc] at h4
    exact h4
  have args : GrowthRegs a u7 :=
    ⟨((cp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
      (h5.regKeep (by decide)).regKeep (by decide),h6.regKeep (by decide),h7⟩
  refine ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),⟨p7,?_,?_,?_,?_,?_,?_,?_⟩,bank2,args,?_,?_,?_⟩
  all_goals iterate 5 (apply HasWord.regKeep _ (by decide))
  all_goals iterate 2 (apply HasWord.storeKeep)
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.index
  · exact h.sweep.batch
  · exact h.sweep.selected

end Quic.OnAck.RISCV64
