import Proofs.QuicStreamTellRISCV64Unlink
import Proofs.QuicStreamTellRetained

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
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

def freeSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 358,fetchWidth (address b.entry 358) 358,[]⟩,
   ⟨address b.entry 360,fetchWidth (address b.entry 360) 360,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 362,fetchWidth (address b.entry 362) 362,[]⟩,
   ⟨address b.entry 364,fetchWidth (address b.entry 364) 364,[]⟩]

theorem freeSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (freeSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 358)
    (by change 358 + _ ≤ 900;have := (fw 358).2;omega) (fw 358).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 360)
    (by change 360 + _ ≤ 900;have := (fw 360).2;omega) (fw 360).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (g.cellWrite (i := 128) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 362)
    (by change 362 + _ ≤ 900;have := (fw 362).2;omega) (fw 362).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 364)
    (by change 364 + _ ≤ 900;have := (fw 364).2;omega) (fw 364).1 noAccess) ?_
  exact .empty

theorem setupFree (e : Loaded l a) (act : Active l a s 358)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (head : HeadReg s (BitVec.ofNat 64 x.block)) :
    ∃ t, Path engine .linuxRV a.b (freeSetupLog a.b) s t ∧
      Active l a t (callOffset .releaseBlock) ∧
      Installed .linuxRV a.b m (bytes a t) (freeSlots a x.block) ∧
      HasWord t 10 a.b.arena ∧
      HasWord t 11 (cell .linuxRV a.b (releaseSlot .linuxRV)) := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l u0 358 := act.atSite
  have off : HasWord u0 19 (BitVec.ofNat 64 x.block) := head
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 19) (dst := 10) (by decide +kernel)
    (inst358 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl off rfl
  rw [show (0 : Address) + BitVec.ofNat 64 x.block = BitVec.ofNat 64 x.block by simp] at mv0 p1
  let u1 := regStep l.actualEntry 358 u0 10 (BitVec.ofNat 64 x.block)
  change At (a := a) l u1 360 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 358,
    fetchWidth (address l.actualEntry 358) 358,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (BitVec.ofNat 64 x.block) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have slot : canWrite a.b (cell .linuxRV a.b 128) 8 :=
    ⟨by decide,g.cellAligned (d := 128) (by decide) (by decide),g.cellWrite (by decide)⟩
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 10) (by decide +kernel)
    (inst360 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 128) sp1 h1 128 rfl rfl slot slot.2.1
  let u2 := storeStep l.actualEntry 360 u1 (a.physical (cell .linuxRV a.b 128)) 8
    ((BitVec.ofNat 64 x.block).setWidth (8*8))
  change At (a := a) l u2 362 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 360,
    fetchWidth (address l.actualEntry 360) 360,[(.write,reg u1 .x2+128,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have push := slot_store (off := 360) (s := u1) (w := BitVec.ofNat 64 x.block) e
    ⟨slot,g.frameFit (by decide)⟩
  have ready := bank.push g (i := 128) (by decide) (by decide)
    (by simp [staged,saved] <;> decide) push
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  obtain ⟨mv2,p3⟩ := one_addi e (off := 362) p2 (src := 2) (dst := 11) (by decide +kernel)
    (inst362 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 128 rfl
  let u3 := regStep l.actualEntry 362 u2 11 (cell .linuxRV a.b 128)
  change At (a := a) l u3 364 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 362,
    fetchWidth (address l.actualEntry 362) 362,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 11 (cell .linuxRV a.b 128) := word_set (validReg _ (by decide)) _
  have arena : HasWord u3 25 a.b.arena :=
    (act.arena.regKeep (dst := 10) (by decide)).storeKeep.regKeep (by decide)
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst364 u3 (e.controls _ p3.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arena rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv3 p4
  let u4 := regStep l.actualEntry 364 u3 10 (a.b.arena)
  change At (a := a) l u4 366 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 364,
    fetchWidth (address l.actualEntry 364) 364,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  have kept (i : Nat) (v : Address) (h : HasWord s i v)
      (ok : xreg i ≠ xreg 10 ∧ xreg i ≠ xreg 11) : HasWord u4 i v :=
    ((h.regKeep ok.1).storeKeep.regKeep ok.2).regKeep ok.1
  exact ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨p4,kept _ _ act.sp (by decide),
      kept _ _ act.arena (by decide),
      kept _ _ act.actions (by decide),
      kept _ _ act.stream (by decide),
      kept _ _ act.connection (by decide),
      kept _ _ act.freed (by decide)⟩,
    ready,h4,h3.regKeep (by decide)⟩

end Quic.StreamTell.RISCV64
