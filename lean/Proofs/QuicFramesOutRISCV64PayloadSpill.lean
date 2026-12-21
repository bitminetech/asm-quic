import Proofs.QuicFramesOutPayloadMask
import Proofs.QuicFramesOutRISCV64PayloadArgs
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


structure Pointers (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat) (q : Quic.FramesOut.State) : Prop where
  active : Active l a s i (sizeCursor a.b q)
  dst : HasWord s 10 (a.b.atByte (payloadStart a.b q))
  src : HasWord s 11 (sourceAt a.b q)
  state : ∃ m, Installed .linuxRV a.b m (bytes a s) (copySlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (headerState a.b q)

theorem sumPointer (b : Buffers) (q : Quic.FramesOut.State) :
    b.atByte (payloadStart b q) + sendWord b q = b.atByte (payloadEnd b q) :=
  atByte_add b (payloadStart b q) (sendCount b q)

def spillLog (b : Buffers) : List Event :=
  [⟨address b.entry 680,fetchWidth (address b.entry 680) 680,[(.write,cell .linuxRV b 224,8)]⟩,
   ⟨address b.entry 682,fetchWidth (address b.entry 682) 682,[]⟩,
   ⟨address b.entry 684,fetchWidth (address b.entry 684) 684,[(.write,cell .linuxRV b 232,8)]⟩]

theorem spillScope (e : Loaded l a) : Scoped .linuxRV a.b (spillLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 680)
    (by change 680 + _ ≤ 1012;have := (fw 680).2;omega) (fw 680).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 224,8)) (g.cellWrite (i := 224) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 682)
    (by change 682 + _ ≤ 1012;have := (fw 682).2;omega) (fw 682).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 684)
    (by change 684 + _ ≤ 1012;have := (fw 684).2;omega) (fw 684).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 232,8)) (g.cellWrite (i := 232) (by decide)))) ?_
  exact .empty

theorem spill (e : Loaded l a) (before : PayloadArgs l a s q) :
    ∃ t, Path engine .linuxRV a.b (spillLog a.b) s t ∧ Pointers l a t 686 q := by
  have h := before.active
  have g := e.geometry
  obtain ⟨m,bank,view⟩ := before.state
  have h0 := h
  have p0 := h.atSite
  have slot0 := wordSlot g (d := 224) (by decide) (by decide)
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 12) (by decide +kernel)
    (inst680 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 224) h0.sp before.count 224 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry 680 s (a.physical (cell .linuxRV a.b 224)) 8 ((sendWord a.b q : Address).setWidth (8*8))
  have mem0 := slot_store (off := 680) (w := sendWord a.b q) (s := s) e slot0
  change At (a := a) l u1 682 at p1
  have h1 : Active l a u1 682 (sizeCursor a.b q) := h0.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 680,fetchWidth (address l.actualEntry 680) 680,[(.write,reg s .x2+224,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h0.sp] at r0
  have bank0 := bank.push (i := 224) (w := sendWord a.b q) g (by decide) (by decide)
    (by simp [cryptoSlots,dataSlots,saved]) mem0
  have dst : HasWord u1 10 (a.b.atByte (payloadStart a.b q)) := before.dst.storeKeep
  have src : HasWord u1 11 (sourceAt a.b q) := before.src.storeKeep
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 12) (rhs := 10) (dst := 12) (by decide +kernel)
    (inst682 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ before.count.storeKeep dst rfl
  rw [BitVec.add_comm (sendWord a.b q),sumPointer] at mv1 p2
  let u2 := regStep l.actualEntry 682 u1 12 (a.b.atByte (payloadEnd a.b q))
  change At (a := a) l u2 684 at p2
  have h2 : Active l a u2 684 (sizeCursor a.b q) := h1.regNext p2 (by decide)
  have last : HasWord u2 12 (a.b.atByte (payloadEnd a.b q)) := word_set (validReg _ (by decide)) _
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 682,fetchWidth (address l.actualEntry 682) 682,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have slot1 := wordSlot g (d := 232) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 12) (by decide +kernel)
    (inst684 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 232) h2.sp last 232 rfl rfl slot1.1 slot1.1.2.1
  let u3 := storeStep l.actualEntry 684 u2 (a.physical (cell .linuxRV a.b 232)) 8 ((a.b.atByte (payloadEnd a.b q) : Address).setWidth (8*8))
  have mem1 := slot_store (off := 684) (w := a.b.atByte (payloadEnd a.b q)) (s := u2) e slot1
  change At (a := a) l u3 686 at p3
  have h3 : Active l a u3 686 (sizeCursor a.b q) := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 684,fetchWidth (address l.actualEntry 684) 684,[(.write,reg u2 .x2+232,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 h2.sp] at r2
  have bank1 := bank0.push (i := 232) (w := a.b.atByte (payloadEnd a.b q)) g (by decide) (by decide)
    (by simp [cryptoSlots,dataSlots,saved]) mem1
  exact ⟨u3,r0.append (r1.append r2),h3,(dst.regKeep (by decide)).storeKeep,
    (src.regKeep (by decide)).storeKeep,m,bank1,view⟩

end Quic.FramesOut.RISCV64
