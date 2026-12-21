import Proofs.QuicStreamTellRISCV64CopySites
import Proofs.QuicStreamTellMoved

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
def copySetupLog (b : Buffers) (record : Address) : List Event :=
  [⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[(.write,record+24,8)]⟩,
   ⟨address b.entry 298,fetchWidth (address b.entry 298) 298,[]⟩,
   ⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[]⟩,
   ⟨address b.entry 306,fetchWidth (address b.entry 306) 306,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 308,fetchWidth (address b.entry 308) 308,[]⟩]

theorem copySetupScope (e : Loaded l a) {record : Address}
    (field : inside a.b.list (record+24) 8) : Scoped .linuxRV a.b (copySetupLog a.b record) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 900;have := (fw 294).2;omega) (fw 294).1 (singleAccess
      (x := (.write,record+24,8)) (show writes .linuxRV a.b (record+24) 8 from .inr (.inl field)))) ?_
  refine Scoped.cons (g.observed (d := 298)
    (by change 298 + _ ≤ 900;have := (fw 298).2;omega) (fw 298).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 900;have := (fw 302).2;omega) (fw 302).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 306)
    (by change 306 + _ ≤ 900;have := (fw 306).2;omega) (fw 306).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 308)
    (by change 308 + _ ≤ 900;have := (fw 308).2;omega) (fw 308).1 noAccess) ?_
  exact .empty

variable {m : Bytes} {n count : Nat} {x : Segment} {record ptr off : Address}

structure CopyArgs (l : Load .linuxRV) (a : Invocation) (q : Move) (n : Nat) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset .moveData)
  destination : HasWord s 10 q.dst
  source : HasWord s 11 q.src
  size : HasWord s 12 (cell .linuxRV a.b (countSlot .linuxRV))
  selected : Selected s n

def copySlots (a : Invocation) (n : Nat) :=
  (countSlot .linuxRV,BitVec.ofNat 64 n)::staged a

theorem setupCopy (e : Loaded l a)
    (act : Active l a s (callOffset NoticeSite.data.handleCall + 4))
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots record n (staged a)))
    (head : HeadReg s off) (base : BlockReg s ptr) (amount : Selected s n)
    (dest : DataRecord s record) (field : inside a.b.list (record+24) 8)
    (align : (record+24).toNat % 8 = 0) :
    ∃ t, Path engine .linuxRV a.b (copySetupLog a.b record) s t ∧
      CopyArgs l a ⟨record+32,ptr+24⟩ n t ∧
      Installed .linuxRV a.b (Quic.StreamFree.Registered.written m (record+24) (BitVec.ofNat 64 n))
        (bytes a t) (copySlots a n) ∧ HeadReg t off ∧ BlockReg t ptr := by
  have g := e.geometry
  have p0 : At (a := a) l s 294 := act.atSite
  have n0 : HasWord s 22 (BitVec.ofNat 64 n) := amount
  have d0 : HasWord s 23 record := dest
  have ptr0 : HasWord s 20 ptr := base
  have place : reg s .x23 = record := by
    have eq : s.regs.get? .x23 = some record := d0
    simp [reg,eq]
  have can : canWrite a.b (record+24) 8 := ⟨by decide,align,.inr (.inl field)⟩
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 23) (src := 22) (by decide +kernel)
    (inst294 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (record+24) d0 n0 24 rfl rfl can align
  let u1 := storeStep l.actualEntry 294 s (a.physical (record+24)) 8 ((BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l u1 298 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 294,
    fetchWidth (address l.actualEntry 294) 294,[(.write,reg s .x23+24,8)]⟩] s u1 at r0
  rw [← e.located.entry,place] at r0
  have store := slot_store (off := 294) (s := s) (w := BitVec.ofNat 64 n) e ⟨can,subvalid g.list field⟩
  have after : Installed .linuxRV a.b (written m (record+24) (BitVec.ofNat 64 n))
      (bytes a u1) (staged a) := bank.writeList g field store
  have d1 : HasWord u1 23 record := d0.storeKeep
  obtain ⟨mv1,p2⟩ := one_addi e (off := 298) p1 (src := 23) (dst := 10) (by decide +kernel)
    (inst298 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ d1 32 rfl
  let u2 := regStep l.actualEntry 298 u1 10 (record+32)
  change At (a := a) l u2 302 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 298,
    fetchWidth (address l.actualEntry 298) 298,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (record+32) := word_set (validReg _ (by decide)) _
  have ptr2 : HasWord u2 20 ptr := ptr0.storeKeep.regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_addi e (off := 302) p2 (src := 20) (dst := 11) (by decide +kernel)
    (inst302 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ptr2 24 rfl
  let u3 := regStep l.actualEntry 302 u2 11 (ptr+24)
  change At (a := a) l u3 306 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 302,
    fetchWidth (address l.actualEntry 302) 302,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 11 (ptr+24) := word_set (validReg _ (by decide)) _
  have keep (i : Nat) (v : Address) (h : HasWord s i v)
      (ok : xreg i ≠ .x10 ∧ xreg i ≠ .x11) : HasWord u3 i v :=
    (h.storeKeep.regKeep (dst := 10) ok.1).regKeep ok.2
  have sp3 := keep _ _ act.sp (by decide)
  have n3 := keep _ _ n0 (by decide)
  have d3 : HasWord u3 10 (record+32) := h2.regKeep (by decide)
  have saved : Installed .linuxRV a.b (written m (record+24) (BitVec.ofNat 64 n))
      (bytes a u3) (staged a) := after
  clear_value u3
  have slot : canWrite a.b (cell .linuxRV a.b 112) 8 :=
    ⟨by decide,g.cellAligned (d := 112) (by decide) (by decide),g.cellWrite (by decide)⟩
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 22) (by decide +kernel)
    (inst306 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp3 n3 112 rfl rfl slot slot.2.1
  let u4 := storeStep l.actualEntry 306 u3 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 n).setWidth (8*8))
  change At (a := a) l u4 308 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 306,
    fetchWidth (address l.actualEntry 306) 306,[(.write,reg u3 .x2+112,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 sp3] at r3
  have push := slot_store (off := 306) (s := u3) (w := BitVec.ofNat 64 n) e
    ⟨slot,g.frameFit (by decide)⟩
  have ready := saved.push g (i := 112) (by decide) (by decide)
    (by simp [staged,Quic.StreamTell.RISCV64.saved] <;> decide) push
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.storeKeep
  obtain ⟨mv4,p5⟩ := one_addi e (off := 308) p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst308 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 112 rfl
  let u5 := regStep l.actualEntry 308 u4 12 (cell .linuxRV a.b 112)
  change At (a := a) l u5 310 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 308,
    fetchWidth (address l.actualEntry 308) 308,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 12 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  have kept (i : Nat) (v : Address) (h : HasWord s i v)
      (ok : xreg i ≠ .x10 ∧ xreg i ≠ .x11 ∧ xreg i ≠ .x12) : HasWord u5 i v :=
    (keep _ _ h ⟨ok.1,ok.2.1⟩).storeKeep.regKeep ok.2.2
  exact ⟨u5,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨⟨p5,kept _ _ act.sp (by decide),kept _ _ act.arena (by decide),kept _ _ act.actions (by decide),
      kept _ _ act.stream (by decide),kept _ _ act.connection (by decide),kept _ _ act.freed (by decide)⟩,
      d3.storeKeep.regKeep (by decide),h3.storeKeep.regKeep (by decide),h5,kept _ _ n0 (by decide)⟩,
    ready,kept 19 off head (by decide),kept 20 ptr base (by decide)⟩

end Quic.StreamTell.RISCV64
