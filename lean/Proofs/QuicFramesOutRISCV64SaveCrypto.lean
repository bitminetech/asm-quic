import Proofs.QuicFramesOutRISCV64Staging
import Proofs.QuicFramesOutRISCV64Transfer
import Proofs.QuicFramesOutRISCV64CryptoTag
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


def cryptoSlots (a : Invocation) (q : Quic.FramesOut.State) :=
  (200,sendWord a.b q)::(192,q.sent.toBitVec)::dataSlots a

theorem cryptoPutRoom (a : Invocation) (q : Quic.FramesOut.State) : putRoom .linuxRV (cryptoSlots a q) := by
  simp [putRoom,cryptoSlots,dataSlots,saved,bodyStart]

def saveCryptoLog (b : Buffers) : List Event :=
  [⟨address b.entry 552,fetchWidth (address b.entry 552) 552,[(.write,cell .linuxRV b 192,8)]⟩,
   ⟨address b.entry 554,fetchWidth (address b.entry 554) 554,[(.write,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 556,fetchWidth (address b.entry 556) 556,[]⟩,
   ⟨address b.entry 558,fetchWidth (address b.entry 558) 558,[]⟩]

theorem saveCryptoScope (e : Loaded l a) : Scoped .linuxRV a.b (saveCryptoLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 552)
    (by change 552 + _ ≤ 1012;have := (fw 552).2;omega) (fw 552).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 192,8)) (g.cellWrite (i := 192) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 554)
    (by change 554 + _ ≤ 1012;have := (fw 554).2;omega) (fw 554).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 200,8)) (g.cellWrite (i := 200) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 556)
    (by change 556 + _ ≤ 1012;have := (fw 556).2;omega) (fw 556).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 558)
    (by change 558 + _ ≤ 1012;have := (fw 558).2;omega) (fw 558).1 noAccess) ?_
  exact .empty

theorem saveCrypto (e : Loaded l a) (h : Active l a s 552 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) (picked : Chosen a.b s q) :
    ∃ t, Path engine .linuxRV a.b (saveCryptoLog a.b) s t ∧
      Active l a t 560 n ∧ Installed .linuxRV a.b m (bytes a t) (cryptoSlots a q) ∧
      HasWord t 10 (a.b.atByte n) ∧ HasWord t 11 q.sent.toBitVec := by
  have g := e.geometry
  have h0 := h
  have p0 := h.atSite
  have slot0 := wordSlot g (d := 192) (by decide) (by decide)
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 5) (by decide +kernel)
    (inst552 s (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 192) h0.sp picked.1 192 rfl rfl slot0.1 slot0.1.2.1
  let u1 := storeStep l.actualEntry 552 s (a.physical (cell .linuxRV a.b 192)) 8 ((q.sent.toBitVec : Address).setWidth (8*8))
  have mem0 := slot_store (off := 552) (w := q.sent.toBitVec) (s := s) e slot0
  change At (a := a) l u1 554 at p1
  have h1 : Active l a u1 554 n := h0.storeNext p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 552,fetchWidth (address l.actualEntry 552) 552,[(.write,reg s .x2+192,8)]⟩] s u1 at r0
  rw [← e.located.entry,reg2 h0.sp] at r0
  have bank0 := bank.push (i := 192) (w := q.sent.toBitVec) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem0
  have slot1 := wordSlot g (d := 200) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 28) (by decide +kernel)
    (inst554 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 200) h1.sp picked.2.storeKeep 200 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 554 u1 (a.physical (cell .linuxRV a.b 200)) 8 ((sendWord a.b q : Address).setWidth (8*8))
  have mem1 := slot_store (off := 554) (w := sendWord a.b q) (s := u1) e slot1
  change At (a := a) l u2 556 at p2
  have h2 : Active l a u2 556 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 554,fetchWidth (address l.actualEntry 554) 554,[(.write,reg u1 .x2+200,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 h1.sp] at r1
  have bank1 := bank0.push (i := 200) (w := sendWord a.b q) g (by decide) (by decide)
    (by simp [dataSlots,saved]) mem1
  have sent : HasWord u2 5 q.sent.toBitVec := picked.1.storeKeep.storeKeep
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 19) (dst := 10) (by decide +kernel)
    (inst556 u2 (e.controls _ p2.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2.cursor rfl
  rw [show (0 : Address) + a.b.atByte n = a.b.atByte n by simp] at mv2 p3
  let u3 := regStep l.actualEntry 556 u2 10 (a.b.atByte n)
  change At (a := a) l u3 558 at p3
  have h3 : Active l a u3 558 n := h2.regNext p3 (by decide)
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 556,fetchWidth (address l.actualEntry 556) 556,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have arg2 : HasWord u3 10 (a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 5) (dst := 11) (by decide +kernel)
    (inst558 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl (sent.regKeep (by decide)) rfl
  rw [show (0 : Address) + q.sent.toBitVec = q.sent.toBitVec by simp] at mv3 p4
  let u4 := regStep l.actualEntry 558 u3 11 (q.sent.toBitVec)
  change At (a := a) l u4 560 at p4
  have h4 : Active l a u4 560 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 558,fetchWidth (address l.actualEntry 558) 558,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg3 : HasWord u4 11 (q.sent.toBitVec) := word_set (validReg _ (by decide)) _
  exact ⟨u4,r0.append (r1.append (r2.append r3)),h4,bank1,arg2.regKeep (by decide),arg3⟩

end Quic.FramesOut.RISCV64
