import Expected.QuicStreamTellRISCV64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellRISCV64ReleaseSites
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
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

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)

variable {deps : Dependencies .linuxRV}

def destructSetupLog (b : Buffers) : List Event :=
  [⟨address b.entry 844,fetchWidth (address b.entry 844) 844,[]⟩,
   ⟨address b.entry 848,fetchWidth (address b.entry 848) 848,[(.write,cell .linuxRV b 112,8)]⟩,
   ⟨address b.entry 850,fetchWidth (address b.entry 850) 850,[]⟩,
   ⟨address b.entry 852,fetchWidth (address b.entry 852) 852,[]⟩]

theorem destructSetupScope (e : Loaded l a) : Scoped .linuxRV a.b (destructSetupLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 844)
    (by change 844 + _ ≤ 900;have := (fw 844).2;omega) (fw 844).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 848)
    (by change 848 + _ ≤ 900;have := (fw 848).2;omega) (fw 848).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 112,8)) (g.cellWrite (i := 112) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 850)
    (by change 850 + _ ≤ 900;have := (fw 850).2;omega) (fw 850).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 852)
    (by change 852 + _ ≤ 900;have := (fw 852).2;omega) (fw 852).1 noAccess) ?_
  exact .empty

theorem setupDestructor (e : Loaded l a) (act : Active l a s 844)
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a)) :
    ∃ t, Path engine .linuxRV a.b (destructSetupLog a.b) s t ∧
      Active l a t (callOffset .release) ∧
      Installed .linuxRV a.b m (bytes a t) (releaseSlots .linuxRV a.b (staged a)) ∧
      HasWord t 10 a.b.arena ∧
      HasWord t 11 (cell .linuxRV a.b (sharedOffset .linuxRV)) := by
  have g := e.geometry
  let u0 := s
  have p0 : At (a := a) l u0 844 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 18) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst844 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ act.stream act.arena rfl
  rw [show a.b.stream - a.b.arena = BitVec.ofNat 64 a.b.layout.stream by unfold Buffers.stream;bv_omega] at mv0 p1
  let u1 := regStep l.actualEntry 844 u0 5 (BitVec.ofNat 64 a.b.layout.stream)
  change At (a := a) l u1 848 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 844,
    fetchWidth (address l.actualEntry 844) 844,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (BitVec.ofNat 64 a.b.layout.stream) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have slot : canWrite a.b (cell .linuxRV a.b 112) 8 :=
    ⟨by decide,g.cellAligned (d := 112) (by decide) (by decide),g.cellWrite (by decide)⟩
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst848 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (cell .linuxRV a.b 112) sp1 h1 112 rfl rfl slot slot.2.1
  let u2 := storeStep l.actualEntry 848 u1 (a.physical (cell .linuxRV a.b 112)) 8
    ((BitVec.ofNat 64 a.b.layout.stream).setWidth (8*8))
  change At (a := a) l u2 850 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 848,
    fetchWidth (address l.actualEntry 848) 848,[(.write,reg u1 .x2+112,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have push := slot_store (off := 848) (s := u1) (w := BitVec.ofNat 64 a.b.layout.stream) e
    ⟨slot,g.frameFit (by decide)⟩
  have ready := bank.push g (i := 112) (by decide) (by decide)
    (by simp [staged,saved] <;> decide) push
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  obtain ⟨mv2,p3⟩ := one_addi e (off := 850) p2 (src := 2) (dst := 11) (by decide +kernel)
    (inst850 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 112 rfl
  let u3 := regStep l.actualEntry 850 u2 11 (cell .linuxRV a.b 112)
  change At (a := a) l u3 852 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 850,
    fetchWidth (address l.actualEntry 850) 850,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 11 (cell .linuxRV a.b 112) := word_set (validReg _ (by decide)) _
  have arena : HasWord u3 25 a.b.arena :=
    (act.arena.regKeep (dst := 5) (by decide)).storeKeep.regKeep (by decide)
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst852 u3 (e.controls _ p3.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl arena rfl
  rw [show (0 : Address) + a.b.arena = a.b.arena by simp] at mv3 p4
  let u4 := regStep l.actualEntry 852 u3 10 (a.b.arena)
  change At (a := a) l u4 854 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 852,
    fetchWidth (address l.actualEntry 852) 852,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  have kept (i : Nat) (v : Address) (h : HasWord s i v)
      (ok : xreg i ≠ xreg 10 ∧ xreg i ≠ xreg 11 ∧ xreg i ≠ xreg 5) : HasWord u4 i v :=
    ((h.regKeep ok.2.2).storeKeep.regKeep ok.2.1).regKeep ok.1
  exact ⟨u4,r0.append (r1.append (r2.append r3)),
    ⟨p4,kept _ _ act.sp (by decide),
      kept _ _ act.arena (by decide),
      kept _ _ act.actions (by decide),
      kept _ _ act.stream (by decide),
      kept _ _ act.connection (by decide),
      kept _ _ act.freed (by decide)⟩,
    ready,h4,h3.regKeep (by decide)⟩

end Quic.StreamTell.RISCV64
