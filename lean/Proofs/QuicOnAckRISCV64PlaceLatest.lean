import Proofs.QuicOnAckRISCV64Elapsed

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


def ackDelay (q : Request) := if q.space ≠ 2 then 0 else q.delay

structure Sampled (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (v : Address) (s : RAMMachine) (i : Nat) : Prop where
  active : Active l a q s i
  bank : Installed .linuxRV a.b u (bytes a s) ((128,v)::localSlots a q k m z)
  batch : HasWord s 23 z.flags
  selected : HasWord s 24 (k.ptr a.b)

def placeLatestLog (b : Buffers) : List Event :=
  [⟨address b.entry 486,fetchWidth (address b.entry 486) 486,[]⟩,
   ⟨address b.entry 490,fetchWidth (address b.entry 490) 490,[(.write,cell .linuxRV b 128,8)]⟩]

theorem placeLatestScope (e : Loaded l a) : Scoped .linuxRV a.b (placeLatestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 486)
    (by change 486 + _ ≤ 752;have := (fw 486).2;omega) (fw 486).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 490)
    (by change 490 + _ ≤ 752;have := (fw 490).2;omega) (fw 490).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (.inr (g.frameWord (off := 128) (by decide) (by decide))))) ?_
  exact .empty


theorem placeLatest (e : Loaded l a) (h : Sweep l a q k m u z s 486)
    (now : HasWord s 5 (receivedAt a.b u)) (stamp : HasWord s 6 v) :
    ∃ t, Path engine .linuxRV a.b (placeLatestLog a.b) s t ∧
      Sampled l a q k m u z (receivedAt a.b u - v) t 492 := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 486 := act.atSite
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 5) (rhs := 6) (dst := 5) (by decide +kernel)
    (inst486 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ now stamp rfl
  let u1 := regStep l.actualEntry 486 u0 5 (receivedAt a.b u - v)
  change At (a := a) l u1 490 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 486,
    fetchWidth (address l.actualEntry 486) 486,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (receivedAt a.b u - v) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have ok1 := wordSlot (a := a) g (d := 128) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 490 u1 (a.physical (cell .linuxRV a.b 128)) 8
    ((receivedAt a.b u - v).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst490 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (receivedAt a.b u - v) (cell .linuxRV a.b 128) sp1 h1 128 rfl rfl ok1.1 ok1.1.2.1
  change At (a := a) l u2 492 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 490) (w := receivedAt a.b u - v) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 490,
    fetchWidth (address l.actualEntry 490) 490,[(.write,reg u1 .x2 + 128,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank := h.bank.push g (i := 128) (w := receivedAt a.b u - v)
    (by decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) m1
  refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_,?_,?_⟩,bank,?_,?_⟩
  all_goals apply HasWord.storeKeep
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

end Quic.OnAck.RISCV64
