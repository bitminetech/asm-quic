import Proofs.QuicFramesOutRISCV64CommitCursor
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


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}

def storeRefLog (b : Buffers) : List Event :=
  [⟨address b.entry 774,fetchWidth (address b.entry 774) 774,[(.write,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 776,fetchWidth (address b.entry 776) 776,[(.write,cell .linuxRV b 200,8)]⟩]

theorem storeRefScope (e : Loaded l a) : Scoped .linuxRV a.b (storeRefLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 774)
    (by change 774 + _ ≤ 1012;have := (fw 774).2;omega) (fw 774).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 192,8)) (g.cellWrite (i := 192) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 776)
    (by change 776 + _ ≤ 1012;have := (fw 776).2;omega) (fw 776).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 200,8)) (g.cellWrite (i := 200) (by decide)))) ?_
  exact .empty

theorem storeRef (e : Loaded l a) (h : Active l a s 774 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    {c : Address} (one : HasWord s 6 1) (value : HasWord s 14 c) :
    ∃ t, Path engine .linuxRV a.b (storeRefLog a.b) s t ∧
      Active l a t 778 n ∧ Installed .linuxRV a.b m (bytes a t) (refSlots a c) := by
  have g := e.geometry
  have h0 := h
  have p0 := h.atSite
  have slot0 := wordSlot g (d := 192) (by decide) (by decide)
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 6) (by decide +kernel)
    (inst774 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 192) h0.sp one 192 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry 774 s (a.physical (cell .linuxRV a.b 192)) 8 ((1 : Address).setWidth (8*8))
  have mem0 := slot_store (off := 774) (w := 1) (s := s) e slot0
  change At (a := a) l u1 776 at p1
  have h1 : Active l a u1 776 n := h0.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 774,fetchWidth (address l.actualEntry 774) 774,[(.write,reg s .x2+192,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h0.sp] at r0
  have bank0 := bank.push (i := 192) (w := 1) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem0
  have slot1 := wordSlot g (d := 200) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 14) (by decide +kernel)
    (inst776 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 200) h1.sp value.storeKeep 200 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 776 u1 (a.physical (cell .linuxRV a.b 200)) 8 ((c : Address).setWidth (8*8))
  have mem1 := slot_store (off := 776) (w := c) (s := u1) e slot1
  change At (a := a) l u2 778 at p2
  have h2 : Active l a u2 778 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 776,fetchWidth (address l.actualEntry 776) 776,[(.write,reg u1 .x2+200,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 h1.sp] at r1
  have bank1 := bank0.push (i := 200) (w := c) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem1
  exact ⟨u2,r0.append r1,h2,bank1⟩

end Quic.FramesOut.RISCV64
