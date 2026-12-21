import Proofs.QuicOnAckRISCV64RetireOffsets
import Proofs.QuicOnAckGoneArgs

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

def prepareGoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 438,fetchWidth (address b.entry 438) 438,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 440,fetchWidth (address b.entry 440) 440,[(.write,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 442,fetchWidth (address b.entry 442) 442,[]⟩,
   ⟨address b.entry 444,fetchWidth (address b.entry 444) 444,[(.write,cell .linuxRV b 176,8)]⟩,
   ⟨address b.entry 446,fetchWidth (address b.entry 446) 446,[]⟩,
   ⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[]⟩]

theorem prepareGoneScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareGoneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 438)
    (by change 438 + _ ≤ 752;have := (fw 438).2;omega) (fw 438).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) (.inr (g.frameWord (off := 160) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by change 440 + _ ≤ 752;have := (fw 440).2;omega) (fw 440).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 168,8)) (.inr (g.frameWord (off := 168) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 442)
    (by change 442 + _ ≤ 752;have := (fw 442).2;omega) (fw 442).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 444)
    (by change 444 + _ ≤ 752;have := (fw 444).2;omega) (fw 444).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 176,8)) (.inr (g.frameWord (off := 176) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 446)
    (by change 446 + _ ≤ 752;have := (fw 446).2;omega) (fw 446).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by change 448 + _ ≤ 752;have := (fw 448).2;omega) (fw 448).1 noAccess) ?_
  exact .empty

theorem prepareGone (e : Loaded l a) (h : Indexed l a q k m u z n s 438)
    (conn : HasWord s 5 (BitVec.ofNat 64 a.b.conn))
    (ptr : HasWord s 10 v) :
    ∃ t, Path engine .linuxRV a.b (prepareGoneLog a.b) s t ∧
      Active l a q t 450 ∧
      Installed .linuxRV a.b u (bytes a t) (goneSlots .linuxRV a.b v (scanSlots a q k m z n)) ∧
      HasWord t 10 a.b.arena ∧ HasWord t 11 (recordIn .linuxRV a.b) ∧
      HasWord t 22 n ∧ HasWord t 23 z.flags ∧ HasWord t 24 (k.ptr a.b) := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : At (a := a) l u0 438 := act.atSite
  have sp0 := act.sp
  have h0 := conn
  have ok0 := wordSlot (a := a) g (d := 160) (by decide) (by decide)
  let u1 := storeStep l.actualEntry 438 u0 (a.physical (cell .linuxRV a.b 160)) 8
    ((BitVec.ofNat 64 a.b.conn).setWidth (8*8))
  obtain ⟨mv0,p1⟩ := one_store8 e p0 (base := 2) (src := 5) (by decide +kernel)
    (inst438 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (BitVec.ofNat 64 a.b.conn) (cell .linuxRV a.b 160) sp0 h0 160 rfl rfl ok0.1 ok0.1.2.1
  change At (a := a) l u1 440 at p1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := sp0.storeKeep
  have m0 := slot_store (off := 438) (w := BitVec.ofNat 64 a.b.conn) (s := u0) e ok0
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 438,
    fetchWidth (address l.actualEntry 438) 438,[(.write,reg u0 .x2 + 160,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 sp0] at r0
  have bank1 := (h.bank e).push g (i := 160) (w := BitVec.ofNat 64 a.b.conn)
    (by decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) m0
  have h1 : HasWord u1 10 v := ptr.storeKeep
  have ok1 := wordSlot (a := a) g (d := 168) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 440 u1 (a.physical (cell .linuxRV a.b 168)) 8
    ((v).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 10) (by decide +kernel)
    (inst440 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (v) (cell .linuxRV a.b 168) sp1 h1 168 rfl rfl ok1.1 ok1.1.2.1
  change At (a := a) l u2 442 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 440) (w := v) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 440,
    fetchWidth (address l.actualEntry 440) 440,[(.write,reg u1 .x2 + 168,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank2 := bank1.push g (i := 168) (w := v)
    (by decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) m1
  obtain ⟨mv2,p3⟩ := one_addi e (off := 442) p2 (src := 0) (dst := 6) (by decide +kernel)
    (inst442 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u3 := regStep l.actualEntry 442 u2 6 (1)
  change At (a := a) l u3 444 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 442,
    fetchWidth (address l.actualEntry 442) 442,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 6 (1) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  have ok3 := wordSlot (a := a) g (d := 176) (by decide) (by decide)
  let u4 := storeStep l.actualEntry 444 u3 (a.physical (cell .linuxRV a.b 176)) 8
    ((1 : Address).setWidth (8*8))
  obtain ⟨mv3,p4⟩ := one_store8 e p3 (base := 2) (src := 6) (by decide +kernel)
    (inst444 u3 (e.controls _ p3.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (1) (cell .linuxRV a.b 176) sp3 h3 176 rfl rfl ok3.1 ok3.1.2.1
  change At (a := a) l u4 446 at p4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.storeKeep
  have m3 := slot_store (off := 444) (w := 1) (s := u3) e ok3
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 444,
    fetchWidth (address l.actualEntry 444) 444,[(.write,reg u3 .x2 + 176,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,reg2 sp3] at r3
  have bank3 := bank2.push g (i := 176) (w := 1)
    (by decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) m3
  have ar : HasWord u4 25 a.b.arena := by
    apply HasWord.storeKeep
    apply HasWord.regKeep _ (by decide)
    iterate 2 (apply HasWord.storeKeep)
    exact act.arena
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 0) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst446 u4 (e.controls _ p4.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl ar rfl
  rw [show (0 : Address)+a.b.arena = a.b.arena by simp] at mv4 p5
  let u5 := regStep l.actualEntry 446 u4 10 (a.b.arena)
  change At (a := a) l u5 448 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 446,
    fetchWidth (address l.actualEntry 446) 446,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 10 (a.b.arena) := word_set (validReg _ (by decide)) _
  have sp5 : HasWord u5 2 (a.b.fp .linuxRV) := sp4.regKeep (by decide)
  obtain ⟨mv5,p6⟩ := one_addi e (off := 448) p5 (src := 2) (dst := 11) (by decide +kernel)
    (inst448 u5 (e.controls _ p5.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp5 160 rfl
  let u6 := regStep l.actualEntry 448 u5 11 (recordIn .linuxRV a.b)
  change At (a := a) l u6 450 at p6
  have r5 := mv5.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 448,
    fetchWidth (address l.actualEntry 448) 448,[]⟩] u5 u6 at r5
  rw [← e.located.entry] at r5
  have h6 : HasWord u6 11 (recordIn .linuxRV a.b) := word_set (validReg _ (by decide)) _
  refine ⟨u6,r0.append (r1.append (r2.append (r3.append (r4.append (r5))))),⟨p6,?_,?_,?_,?_,?_,?_,?_⟩,bank3,h5.regKeep (by decide),h6,?_,?_,?_⟩
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  all_goals apply HasWord.storeKeep
  all_goals apply HasWord.regKeep _ (by decide)
  all_goals iterate 2 (apply HasWord.storeKeep)
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.index
  · exact h.sweep.batch
  · exact h.sweep.selected

end Quic.OnAck.RISCV64
