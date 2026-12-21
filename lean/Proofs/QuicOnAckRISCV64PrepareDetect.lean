import Proofs.QuicOnAckRISCV64DetectGate
import Proofs.QuicOnAckDetectPerm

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

def prepareDetectLog (b : Buffers) : List Event :=
  [⟨address b.entry 526,fetchWidth (address b.entry 526) 526,[]⟩,
   ⟨address b.entry 530,fetchWidth (address b.entry 530) 530,[(.write,cell .linuxRV b 120,8)]⟩,
   ⟨address b.entry 532,fetchWidth (address b.entry 532) 532,[(.write,cell .linuxRV b 128,8)]⟩,
   ⟨address b.entry 534,fetchWidth (address b.entry 534) 534,[]⟩,
   ⟨address b.entry 536,fetchWidth (address b.entry 536) 536,[]⟩]

theorem prepareDetectScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareDetectLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 526)
    (by change 526 + _ ≤ 752;have := (fw 526).2;omega) (fw 526).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 530)
    (by change 530 + _ ≤ 752;have := (fw 530).2;omega) (fw 530).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 120,8)) (.inr (g.frameWord (off := 120) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 532)
    (by change 532 + _ ≤ 752;have := (fw 532).2;omega) (fw 532).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 128,8)) (.inr (g.frameWord (off := 128) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 534)
    (by change 534 + _ ≤ 752;have := (fw 534).2;omega) (fw 534).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 536)
    (by change 536 + _ ≤ 752;have := (fw 536).2;omega) (fw 536).1 noAccess) ?_
  exact .empty


theorem prepareDetect (e : Loaded l a) (h : Sweep l a q k m u z s 526) :
    ∃ t, Path engine .linuxRV a.b (prepareDetectLog a.b) s t ∧
      Active l a q t 538 ∧
      Installed .linuxRV a.b u (bytes a t) (detectSlots .linuxRV a.b q.space (localSlots a q k m z)) ∧
      HasWord t 10 a.b.arena ∧ HasWord t 11 (detectArg .linuxRV a.b) ∧
      HasWord t 23 z.flags ∧ HasWord t 24 (k.ptr a.b) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 526 := act.atSite
  have sub : a.b.connection-a.b.arena = BitVec.ofNat 64 a.b.conn := by
    unfold Buffers.connection;rw [BitVec.add_comm,BitVec.add_sub_cancel]
  obtain ⟨mv0,p1⟩ := one_sub e p0 (lhs := 9) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst526 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ act.connection act.arena rfl
  rw [sub] at mv0 p1
  let u1 := regStep l.actualEntry 526 u0 5 (BitVec.ofNat 64 a.b.conn)
  change At (a := a) l u1 530 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 526,
    fetchWidth (address l.actualEntry 526) 526,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 5 (BitVec.ofNat 64 a.b.conn) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have ok1 := wordSlot (a := a) g (d := 120) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 530 u1 (a.physical (cell .linuxRV a.b 120)) 8
    ((BitVec.ofNat 64 a.b.conn).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 5) (by decide +kernel)
    (inst530 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.conn) (cell .linuxRV a.b 120) sp1 h1 120 rfl rfl ok1.1 ok1.1.2.1
  change At (a := a) l u2 532 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 530) (w := BitVec.ofNat 64 a.b.conn) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 530,
    fetchWidth (address l.actualEntry 530) 530,[(.write,reg u1 .x2 + 120,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank1 := h.bank.push g (i := 120) (w := BitVec.ofNat 64 a.b.conn)
    (by decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) m1
  have h2 : HasWord u2 18 q.space := by apply HasWord.storeKeep;exact act.space.regKeep (by decide)
  have ok2 := wordSlot (a := a) g (d := 128) (by decide) (by decide)
  let u3 := storeStep l.actualEntry 532 u2 (a.physical (cell .linuxRV a.b 128)) 8
    ((q.space).setWidth (8*8))
  obtain ⟨mv2,p3⟩ := one_store8 e p2 (base := 2) (src := 18) (by decide +kernel)
    (inst532 u2 (e.controls _ p2.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (q.space) (cell .linuxRV a.b 128) sp2 h2 128 rfl rfl ok2.1 ok2.1.2.1
  change At (a := a) l u3 534 at p3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.storeKeep
  have m2 := slot_store (off := 532) (w := q.space) (s := u2) e ok2
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 532,
    fetchWidth (address l.actualEntry 532) 532,[(.write,reg u2 .x2 + 128,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,reg2 sp2] at r2
  have bank2 := bank1.push g (i := 128) (w := q.space)
    (by decide) (by decide) (by unfold localSlots;split <;> simp [stageSlots,frozen,saved]) m2
  have ar : HasWord u3 25 a.b.arena := by
    iterate 2 (apply HasWord.storeKeep)
    exact act.arena.regKeep (by decide)
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst534 u3 (e.controls _ p3.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ar rfl
  rw [show (0 : Address)+a.b.arena = a.b.arena by simp] at mv3 p4
  let u4 := regStep l.actualEntry 534 u3 10 (a.b.arena)
  change At (a := a) l u4 536 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 534,
    fetchWidth (address l.actualEntry 534) 534,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  obtain ⟨mv4,p5⟩ := one_addi e (off := 536) p4 (src := 2) (dst := 11) (by decide +kernel)
    (inst536 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 120 rfl
  let u5 := regStep l.actualEntry 536 u4 11 (detectArg .linuxRV a.b)
  change At (a := a) l u5 538 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 536,
    fetchWidth (address l.actualEntry 536) 536,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 11 (detectArg .linuxRV a.b) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨p5,?_,?_,?_,?_,?_,?_,?_⟩,bank2,h4.regKeep (by decide),h5,?_,?_⟩
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  all_goals iterate 2 (apply HasWord.storeKeep)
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
