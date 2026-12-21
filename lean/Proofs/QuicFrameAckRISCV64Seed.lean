import Proofs.QuicFrameAckRISCV64ThroughLimit
import Proofs.QuicFrameAckRows
import Proofs.QuicFrameAckRISCV64PairSites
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

def seedLog (b : Buffers) : List Event :=
  [⟨address b.entry 248,fetchWidth (address b.entry 248) 248,[]⟩,
   ⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[(.write,workAt b 128,8)]⟩,
   ⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[(.write,workAt b 136,8)]⟩,
   ⟨address b.entry 260,fetchWidth (address b.entry 260) 260,[]⟩]

theorem seedScope (e : Loaded l a) : Scoped .linuxRV a.b (seedLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 248)
    (by change 248 + _ ≤ 536;have := (fw 248).2;omega) (fw 248).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by change 252 + _ ≤ 536;have := (fw 252).2;omega) (fw 252).1 (singleAccess
      (x := (.write,workAt a.b 128,8)) (.inr (.inl (g.workHit (d := 128) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 256)
    (by change 256 + _ ≤ 536;have := (fw 256).2;omega) (fw 256).1 (singleAccess
      (x := (.write,workAt a.b 136,8)) (.inr (.inl (g.workHit (d := 136) (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 260)
    (by change 260 + _ ≤ 536;have := (fw 260).2;omega) (fw 260).1 noAccess) ?_
  exact .empty

theorem seed (e : Loaded l a) {q : Input} {u0 : RAMMachine} {m : Bytes} {ys : Slots}
    {cur last largest first count : Address}
    (act : Active l a q u0 248)
    (bank : Working .linuxRV a.b m (bytes a u0) (held a) ys)
    (away : ∀ j ∈ ys.map Prod.fst, j+8 ≤ 128)
    (cursor : HasWord u0 18 (cur)) (stop : HasWord u0 19 (last))
    (num : HasWord u0 22 (count))
    (top : HasWord u0 5 (largest)) (val : HasWord u0 11 (first)) :
    ∃ t, Path engine .linuxRV a.b (seedLog a.b) u0 t ∧
      Active l a q t 262 ∧
      Working .linuxRV a.b m (bytes a t) (held a)
        ((136,largest)::(128,largest-first)::ys) ∧
      HasWord t 18 (cur) ∧ HasWord t 19 (last) ∧
      HasWord t 22 (count) ∧ HasWord t 23 (largest-first) ∧ HasWord t 24 (1) := by
  have g := e.geometry
  have p0 := act.atSite
  have fresh : ∀ j ∈ ys.map Prod.fst, 128+8 ≤ j ∨ j+8 ≤ 128 := fun j hj => .inr (away j hj)
  have fresh' : ∀ j ∈ ((128,largest-first)::ys).map Prod.fst, 136+8 ≤ j ∨ j+8 ≤ 136 := by
    intro j hj
    simp only [List.map_cons,List.mem_cons] at hj
    rcases hj with rfl|hj
    · decide
    · have := away j hj;omega
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 5) (rhs := 11) (dst := 23) (by decide +kernel)
    (inst248 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ top val rfl
  let u1 := regStep l.actualEntry 248 u0 23 (largest-first)
  change At (a := a) l u1 252 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 248,
    fetchWidth (address l.actualEntry 248) 248,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 (largest-first) := word_set (validReg _ (by decide)) _
  have hi : HasWord u1 5 largest := top.regKeep (by decide)
  have pair1 : HasWord u1 21 (a.b.work+128) := act.ranges.regKeep (by decide)
  have loc1 : reg u1 .x21 = a.b.work+128 := by
    have eq : u1.regs.get? .x21 = some (a.b.work+128) := pair1
    simp [reg,eq]
  have ok1 : canWrite a.b (workAt a.b 128) 8 ∧ (workAt a.b 128).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.workAligned (d := 128) (by decide) (by decide),(.inr (.inl (g.workHit (d := 128) (by decide) (by decide))))⟩,g.workFit (d := 128) (by decide)⟩
  let u2 := storeStep l.actualEntry 252 u1 (a.physical (workAt a.b 128)) 8
    ((largest-first).setWidth (8*8))
  have addr1 : a.b.work+128+0 = workAt a.b 128 := by
    rw [BitVec.add_assoc];rfl
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 21) (src := 23) (by decide +kernel)
    (inst252 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (largest-first) (workAt a.b 128) pair1 h1 0 rfl addr1 ok1.1 ok1.1.2.1
  have mem1 := slot_store (off := 252) (w := largest-first) (s := u1) e ok1
  have b2 := bank.workWrite g (i := 128) (by decide) fresh mem1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 252,
    fetchWidth (address l.actualEntry 252) 252,[(.write,reg u1 .x21,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,loc1] at r1
  change At (a := a) l u2 256 at p2
  have pair2 : HasWord u2 21 (a.b.work+128) := pair1.storeKeep
  have loc2 : reg u2 .x21 = a.b.work+128 := by
    have eq : u2.regs.get? .x21 = some (a.b.work+128) := pair2
    simp [reg,eq]
  have ok2 : canWrite a.b (workAt a.b 136) 8 ∧ (workAt a.b 136).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.workAligned (d := 136) (by decide) (by decide),(.inr (.inl (g.workHit (d := 136) (by decide) (by decide))))⟩,g.workFit (d := 136) (by decide)⟩
  let u3 := storeStep l.actualEntry 256 u2 (a.physical (workAt a.b 136)) 8
    ((largest).setWidth (8*8))
  have addr2 : a.b.work+128+8 = workAt a.b 136 := by
    rw [BitVec.add_assoc];rfl
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 21) (src := 5) (by decide +kernel)
    (inst256 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (largest) (workAt a.b 136) pair2 hi.storeKeep 8 rfl addr2 ok2.1 ok2.1.2.1
  have mem2 := slot_store (off := 256) (w := largest) (s := u2) e ok2
  have b3 := b2.workWrite g (i := 136) (by decide) fresh' mem2
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 256,
    fetchWidth (address l.actualEntry 256) 256,[(.write,reg u2 .x21+8,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,loc2,addr2] at r2
  change At (a := a) l u3 260 at p3
  obtain ⟨mv3,p4⟩ := one_addi e p3 (src := 0) (dst := 24) (by decide +kernel)
    (inst260 u3 (e.controls _ p3.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u4 := regStep l.actualEntry 260 u3 24 (1)
  change At (a := a) l u4 262 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 260,
    fetchWidth (address l.actualEntry 260) 260,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 24 (1) := word_set (validReg _ (by decide)) _
  have lo : HasWord u3 23 (largest-first) := h1.storeKeep.storeKeep
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨p4,?_,?_,?_,?_,?_,?_⟩,b3,?_,?_,?_,lo.regKeep (by decide),h4⟩
  all_goals
    apply HasWord.regKeep _ (by decide)
    iterate 2 (apply HasWord.storeKeep)
    apply HasWord.regKeep _ (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  · exact cursor
  · exact stop
  · exact num

end Quic.FrameAck.RISCV64
