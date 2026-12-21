import Proofs.QuicOnAckRISCV64RecordProbeGuard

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

namespace RecordProbe

variable {v : Held} {i : Nat} {row : Range}

def readPairLog (b : Buffers) (i : Nat) : List Event :=
  [⟨address b.entry 344,fetchWidth (address b.entry 344) 344,[]⟩,
   ⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[]⟩,
   ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[(.read,pair b i,8)]⟩,
   ⟨address b.entry 354,fetchWidth (address b.entry 354) 354,[(.read,pair b i+8,8)]⟩,
   ⟨address b.entry 358,fetchWidth (address b.entry 358) 358,[]⟩]

theorem readPairScope (e : Loaded l a) (data : PairData a.b m i row) : Scoped .linuxRV a.b (readPairLog a.b i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 344)
    (by change 344 + _ ≤ 752;have := (fw 344).2;omega) (fw 344).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 348)
    (by change 348 + _ ≤ 752;have := (fw 348).2;omega) (fw 348).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 752;have := (fw 350).2;omega) (fw 350).1 (singleAccess
      (x := (.read,pair a.b i,8)) (.inr (.inr (.inl (data.left g)))))) ?_
  refine Scoped.cons (g.observed (d := 354)
    (by change 354 + _ ≤ 752;have := (fw 354).2;omega) (fw 354).1 (singleAccess
      (x := (.read,pair a.b i+8,8)) (.inr (.inr (.inl (data.right g)))))) ?_
  refine Scoped.cons (g.observed (d := 358)
    (by change 358 + _ ≤ 752;have := (fw 358).2;omega) (fw 358).1 noAccess) ?_
  exact .empty

theorem readPair (e : Loaded l a) (h : Cursor l a q m v s 344 i)
    (data : PairData a.b m i row) :
    ∃ t, Path engine .linuxRV a.b (readPairLog a.b i) s t ∧
      Cursor l a q m v t 360 (i+1) ∧
      HasWord t 29 (wordAt m (pair a.b i)) ∧ HasWord t 30 (wordAt m (pair a.b i+8)) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  have left : wordAt (bytes a s) (pair a.b i) = wordAt m (pair a.b i) := by rw [h.mem]
  have fit := subvalid g.pairs (data.left g)
  obtain ⟨mv0,p1⟩ := one_slli e (off := 344) p0 (src := 7) (dst := 28) (by decide +kernel)
    (inst344 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.index 4 rfl
  let u1 := regStep l.actualEntry 344 u0 28 (BitVec.ofNat 64 i <<< 4)
  change At (a := a) l u1 348 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 344,
    fetchWidth (address l.actualEntry 344) 344,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 28 (BitVec.ofNat 64 i <<< 4) := word_set (validReg _ (by decide)) _
  have ranges : HasWord u1 19 a.b.ranges := act.ranges.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 28) (rhs := 19) (dst := 28) (by decide +kernel)
    (inst348 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 ranges rfl
  rw [pairShift,BitVec.add_comm (BitVec.ofNat 64 (16 * i)) a.b.ranges] at mv1 p2
  let u2 := regStep l.actualEntry 348 u1 28 (pair a.b i)
  change At (a := a) l u2 350 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 348,
    fetchWidth (address l.actualEntry 348) 348,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 28 (pair a.b i) := word_set (validReg _ (by decide)) _
  have src2 : HasWord u2 28 (pair a.b i) := h2
  have base2 : reg u2 .x28 = pair a.b i := by
    change u2.regs.get? .x28 = some (pair a.b i) at src2
    simp [reg,src2]
  have rd2 : canRead a.b (pair a.b i) 8 := ⟨by decide,data.leftAligned g,.inr (.inr (.inl (data.left g)))⟩
  have val2 : mappedBytes (mapping a u2) (pair a.b i) 8 = wordAt m (pair a.b i) :=
    (mappedWord fit rfl).trans (left)
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 28) (dst := 29) (by decide +kernel)
    (inst350 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src2 0 rfl (pair a.b i) (by simp;rfl) rd2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 350 u2 29 (wordAt m (pair a.b i))
  change At (a := a) l u3 354 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 350,
    fetchWidth (address l.actualEntry 350) 350,[(.read,reg u2 .x28,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,base2] at r2
  have h3 : HasWord u3 29 (wordAt m (pair a.b i)) := word_set (validReg _ (by decide)) _
  have right : wordAt (bytes a s) (pair a.b i+8) = wordAt m (pair a.b i+8) := by rw [h.mem]
  have fitR := subvalid g.pairs (data.right g)
  have src3 : HasWord u3 28 (pair a.b i) := h2.regKeep (by decide)
  have base3 : reg u3 .x28 = pair a.b i := by
    change u3.regs.get? .x28 = some (pair a.b i) at src3
    simp [reg,src3]
  have rd3 : canRead a.b (pair a.b i+8) 8 := ⟨by decide,data.rightAligned g,.inr (.inr (.inl (data.right g)))⟩
  have val3 : mappedBytes (mapping a u3) (pair a.b i+8) 8 = wordAt m (pair a.b i+8) :=
    (mappedWord fitR rfl).trans (right)
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 28) (dst := 30) (by decide +kernel)
    (inst354 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src3 8 rfl (pair a.b i+8) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 354 u3 30 (wordAt m (pair a.b i+8))
  change At (a := a) l u4 358 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 354,
    fetchWidth (address l.actualEntry 354) 354,[(.read,reg u3 .x28+8,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,base3] at r3
  have h4 : HasWord u4 30 (wordAt m (pair a.b i+8)) := word_set (validReg _ (by decide)) _
  have idx : HasWord u4 7 (BitVec.ofNat 64 i) := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h.index
  obtain ⟨mv4,p5⟩ := one_addi e (off := 358) p4 (src := 7) (dst := 7) (by decide +kernel)
    (inst358 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ idx 1 rfl
  let u5 := regStep l.actualEntry 358 u4 7 (BitVec.ofNat 64 i + 1)
  change At (a := a) l u5 360 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 358,
    fetchWidth (address l.actualEntry 358) 358,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 7 (BitVec.ofNat 64 i + 1) := word_set (validReg _ (by decide)) _
  have step : HasWord u5 7 (BitVec.ofNat 64 (i+1)) := by
    rw [BitVec.ofNat_add];exact h5
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨p5,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,step⟩,
    (h3.regKeep (by decide)).regKeep (by decide),h4.regKeep (by decide)⟩
  all_goals iterate 5 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.pn
  · exact h.ptr
  · exact h.progress
  · exact h.info
  · exact h.flags
  · exact h.selected

end RecordProbe
end Quic.OnAck.RISCV64
