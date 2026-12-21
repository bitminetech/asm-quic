import Proofs.QuicFramesOutRISCV64PendingSites
import Proofs.QuicFramesOutRISCV64CloseEnd
import Proofs.QuicFramesOutRISCV64Invoke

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

variable {n : Nat}

def pendingSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 116,fetchWidth (address b.entry 116) 116,[]⟩,
   ⟨address b.entry 120,fetchWidth (address b.entry 120) 120,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 122,fetchWidth (address b.entry 122) 122,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 124,fetchWidth (address b.entry 124) 124,[]⟩,
   ⟨address b.entry 126,fetchWidth (address b.entry 126) 126,[]⟩,
   ⟨address b.entry 128,fetchWidth (address b.entry 128) 128,[]⟩,
   ⟨address b.entry 130,fetchWidth (address b.entry 130) 130,[]⟩]

theorem pendingSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (pendingSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 116)
    (by change 116 + _ ≤ 1012;have := (fw 116).2;omega) (fw 116).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 120)
    (by change 120 + _ ≤ 1012;have := (fw 120).2;omega) (fw 120).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 122)
    (by change 122 + _ ≤ 1012;have := (fw 122).2;omega) (fw 122).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (g.cellWrite (i := 120) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by change 124 + _ ≤ 1012;have := (fw 124).2;omega) (fw 124).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 126)
    (by change 126 + _ ≤ 1012;have := (fw 126).2;omega) (fw 126).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 128)
    (by change 128 + _ ≤ 1012;have := (fw 128).2;omega) (fw 128).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 130)
    (by change 130 + _ ≤ 1012;have := (fw 130).2;omega) (fw 130).1 noAccess) ?_
  exact .empty

theorem pendingSetup (e : Loaded l a) (h : Active l a s 116 n)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a)) :
    ∃ t, Path engine .linuxRV a.b (pendingSetupLog a.b) s t ∧
      Active l a t 132 n ∧
      Installed .linuxRV a.b m (bytes a t) (pendingSlots .linuxRV a.b (dataSlots a)) ∧
      HasWord t 10 a.b.arena ∧
      HasWord t 11 (scratchAt .linuxRV a.b 0) ∧
      HasWord t 12 (scratchAt .linuxRV a.b 8) ∧
      HasWord t 13 (scratchAt .linuxRV a.b 16) := by
  have g := e.geometry
  have delta : a.b.connection - a.b.arena = BitVec.ofNat 64 a.b.connOffset := by
    rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]
  have p0 := h.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst116 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.connection h.arena rfl
  rw [delta] at mv0 p1
  let u1 := regStep l.actualEntry 116 s 5 (BitVec.ofNat 64 a.b.connOffset)
  change At (a := a) l u1 120 at p1
  have h1 : Active l a u1 120 n := h.regNext p1 (by decide)
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 116,fetchWidth (address l.actualEntry 116) 116,
    []⟩] s u1 at r0
  rw [← e.located.entry] at r0
  have value : HasWord u1 5 (BitVec.ofNat 64 a.b.connOffset) := word_set (validReg _ (by decide)) _
  have slot1 := wordSlot g (d := 112) (by decide) (by decide)
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst120 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.connOffset) (cell .linuxRV a.b 112) h1.sp value 112 rfl rfl slot1.1 slot1.1.2.1
  let u2 := storeStep l.actualEntry 120 u1 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 a.b.connOffset : Address).setWidth (8*8))
  have mem1 := slot_store (off := 120) (w := BitVec.ofNat 64 a.b.connOffset) (s := u1) e slot1
  have bank1 := bank.push (i := 112) (w := BitVec.ofNat 64 a.b.connOffset) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem1
  change At (a := a) l u2 122 at p2
  have h2 : Active l a u2 122 n := h1.storeNext p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 120,fetchWidth (address l.actualEntry 120) 120,
    [(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 h1.sp] at r1
  have slot2 := wordSlot g (d := 120) (by decide) (by decide)
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 0) (by decide +kernel)
    (inst122 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inl rfl)
    _ (0) (cell .linuxRV a.b 120) h2.sp rfl 120 rfl rfl slot2.1 slot2.1.2.1
  let u3 := storeStep l.actualEntry 122 u2 (a.physical (cell .linuxRV a.b 120)) 8
    ((0 : Address).setWidth (8*8))
  have mem2 := slot_store (off := 122) (w := 0) (s := u2) e slot2
  have bank2 := bank1.push (i := 120) (w := 0) g
    (by decide) (by decide) (by simp [dataSlots,saved]) mem2
  change At (a := a) l u3 124 at p3
  have h3 : Active l a u3 124 n := h2.storeNext p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 122,fetchWidth (address l.actualEntry 122) 122,
    [(.write,reg u2 .x2+120,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 h2.sp] at r2
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst124 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h3.arena rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv3 p4
  let u4 := regStep l.actualEntry 124 u3 10 a.b.arena
  change At (a := a) l u4 126 at p4
  have h4 : Active l a u4 126 n := h3.regNext p4 (by decide)
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 124,fetchWidth (address l.actualEntry 124) 124,
    []⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have arg10 : HasWord u4 10 a.b.arena := word_set (validReg _ (by decide)) _
  obtain ⟨mv4,p5⟩ := one_addi e p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst126 u4 (e.controls _ p4.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h4.sp 112 rfl
  let u5 := regStep l.actualEntry 126 u4 11 (cell .linuxRV a.b 112)
  change At (a := a) l u5 128 at p5
  have h5 : Active l a u5 128 n := h4.regNext p5 (by decide)
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 126,fetchWidth (address l.actualEntry 126) 126,
    []⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have arg11 : HasWord u5 11 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  obtain ⟨mv5,p6⟩ := one_addi e p5 (src := 2) (dst := 12) (by decide +kernel)
    (inst128 u5 (e.controls _ p5.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h5.sp 120 rfl
  let u6 := regStep l.actualEntry 128 u5 12 (cell .linuxRV a.b 120)
  change At (a := a) l u6 130 at p6
  have h6 : Active l a u6 130 n := h5.regNext p6 (by decide)
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 128,fetchWidth (address l.actualEntry 128) 128,
    []⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have arg12 : HasWord u6 12 (cell .linuxRV a.b 120) := word_set (validReg _ (by decide)) _
  obtain ⟨mv6,p7⟩ := one_addi e p6 (src := 2) (dst := 13) (by decide +kernel)
    (inst130 u6 (e.controls _ p6.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h6.sp 128 rfl
  let u7 := regStep l.actualEntry 130 u6 13 (cell .linuxRV a.b 128)
  change At (a := a) l u7 132 at p7
  have h7 : Active l a u7 132 n := h6.regNext p7 (by decide)
  have r6 := mv6.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 130,fetchWidth (address l.actualEntry 130) 130,
    []⟩] u6 u7 at r6
  rw [← e.located.entry] at r6
  have arg13 : HasWord u7 13 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  exact ⟨u7,r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),h7,bank2,
    ((arg10.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (arg11.regKeep (by decide)).regKeep (by decide),
    arg12.regKeep (by decide),
    arg13⟩

end Quic.FramesOut.RISCV64
