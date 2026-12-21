import Proofs.QuicOnAckRISCV64ResetTests
import Proofs.QuicOnAckRISCV64ThroughSpace

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
variable {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

variable {q : Request} {k : SpaceID} {u : Bytes} {z : Evidence}

theorem Sweep.savedBank (h : Sweep (origin := origin) l a q k m u z s i) :
    Installed .linuxRV a.b u (bytes a s) (saved a.initial) := by
  apply h.bank.select
  intro pair mem
  unfold localSlots
  split <;> simp [stageSlots,frozen,mem]

def askPeerLog (b : Buffers) : List Event :=
  [⟨address b.entry 676,fetchWidth (address b.entry 676) 676,[]⟩,
   ⟨address b.entry 678,fetchWidth (address b.entry 678) 678,[(.write,cell .linuxRV b 176,8)]⟩,
   ⟨address b.entry 680,fetchWidth (address b.entry 680) 680,[]⟩,
   ⟨address b.entry 682,fetchWidth (address b.entry 682) 682,[]⟩]

theorem askPeerScope (e : Loaded l a) : Scoped .linuxRV a.b (askPeerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 676)
    (by change 676 + _ ≤ 752;have := (fw 676).2;omega) (fw 676).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 678)
    (by change 678 + _ ≤ 752;have := (fw 678).2;omega) (fw 678).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 176,8)) (.inr (g.frameWord (off := 176) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 680)
    (by change 680 + _ ≤ 752;have := (fw 680).2;omega) (fw 680).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 682)
    (by change 682 + _ ≤ 752;have := (fw 682).2;omega) (fw 682).1 noAccess) ?_
  exact .empty


theorem askPeer (e : Loaded l a) (h : Sweep (origin := origin) l a q k m u z s 676) :
    ∃ t, Path engine .linuxRV a.b (askPeerLog a.b) s t ∧
      Active (origin := origin) l a q t 684 ∧
      Installed .linuxRV a.b u (bytes a t) ((176,1)::saved a.initial) ∧
      HasWord t 10 (spaceIn .linuxRV a.b) ∧ HasWord t 11 (spaceOut .linuxRV a.b) := by
  have g := e.geometry
  have act := h.active
  let u4 := s
  have p4 := act.atSite
  have sp4 := act.sp
  obtain ⟨mv4,p5⟩ := one_addi e (off := 676) p4 (src := 0) (dst := 11) (by decide +kernel)
    (inst676 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u5 := regStep l.actualEntry 676 u4 11 (1)
  change At (origin := origin) (a := a) l u5 678 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 676,
    fetchWidth (address l.actualEntry 676) 676,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 11 (1) := word_set (validReg _ (by decide)) _
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.regKeep (by decide)
  have ok5 := wordSlot (a := a) g (d := 176) (by decide) (by decide)
  let u6 := storeStep l.actualEntry 678 u5 (a.physical (cell .linuxRV a.b 176)) 8
    ((1 : Address).setWidth (8*8))
  obtain ⟨mv5,p6⟩ := one_store8 e p5 (base := 2) (src := 11) (by decide +kernel)
    (inst678 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (1) (cell .linuxRV a.b 176) sp5 h5 176 rfl rfl ok5.1 ok5.1.2.1
  change At (origin := origin) (a := a) l u6 680 at p6
  have sp6 : HasWord u6 2 (a.b.fp .linuxRV) := sp5.storeKeep
  have m5 := slot_store (off := 678) (w := 1) (s := u5) e ok5
  have b5 := h.savedBank.push g (i := 176) (by decide) (by decide) (by simp [saved]) m5
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 678,
    fetchWidth (address l.actualEntry 678) 678,[(.write,reg u5 .x2 + 176,8)]⟩] u5 u6 at r5
  rw [← e.located.entry,reg2 sp5] at r5
  obtain ⟨mv6,p7⟩ := one_addi e (off := 680) p6 (src := 2) (dst := 10) (by decide +kernel)
    (inst680 u6 (e.controls _ p6.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp6 176 rfl
  let u7 := regStep l.actualEntry 680 u6 10 (spaceIn .linuxRV a.b)
  change At (origin := origin) (a := a) l u7 682 at p7
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 680,
    fetchWidth (address l.actualEntry 680) 680,[]⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have h7 : HasWord u7 10 (spaceIn .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have sp7 : HasWord u7 2 (a.b.fp .linuxRV) := sp6.regKeep (by decide)
  obtain ⟨mv7,p8⟩ := one_addi e (off := 682) p7 (src := 2) (dst := 11) (by decide +kernel)
    (inst682 u7 (e.controls _ p7.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp7 184 rfl
  let u8 := regStep l.actualEntry 682 u7 11 (spaceOut .linuxRV a.b)
  change At (origin := origin) (a := a) l u8 684 at p8
  have r7 := mv7.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 682,
    fetchWidth (address l.actualEntry 682) 682,[]⟩] u7 u8 at r7
  rw [← e.located.entry] at r7
  have h8 : HasWord u8 11 (spaceOut .linuxRV a.b) := word_set (validReg _ (by decide)) _
  refine ⟨u8,r4.append (r5.append (r6.append r7)),⟨p8,sp7.regKeep (by decide),?_,?_,?_,?_,?_,?_⟩,b5,h7.regKeep (by decide),h8⟩
  all_goals
    iterate 2 (apply HasWord.regKeep _ (by decide))
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection

end Quic.OnAck.RISCV64
