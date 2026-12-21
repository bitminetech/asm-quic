import Proofs.QuicOnAckRISCV64HistoryProbeGuard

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

namespace HistoryProbe

variable {v : Held} {i : Nat} {row : Range}

def readPairLog (b : Buffers) (i : Nat) : List Event :=
  [⟨address b.entry 202,fetchWidth (address b.entry 202) 202,[]⟩,
   ⟨address b.entry 206,fetchWidth (address b.entry 206) 206,[]⟩,
   ⟨address b.entry 208,fetchWidth (address b.entry 208) 208,[(.read,pair b i,8)]⟩,
   ⟨address b.entry 212,fetchWidth (address b.entry 212) 212,[]⟩]

theorem readPairScope (e : Loaded l a) (data : PairData a.b m i row) : Scoped .linuxRV a.b (readPairLog a.b i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 202)
    (by change 202 + _ ≤ 752;have := (fw 202).2;omega) (fw 202).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 206)
    (by change 206 + _ ≤ 752;have := (fw 206).2;omega) (fw 206).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 208)
    (by change 208 + _ ≤ 752;have := (fw 208).2;omega) (fw 208).1 (singleAccess
      (x := (.read,pair a.b i,8)) (.inr (.inr (.inl (data.left g)))))) ?_
  refine Scoped.cons (g.observed (d := 212)
    (by change 212 + _ ≤ 752;have := (fw 212).2;omega) (fw 212).1 noAccess) ?_
  exact .empty

theorem readPair (e : Loaded l a) (h : Cursor l a q m v s 202 i)
    (data : PairData a.b m i row) :
    ∃ t, Path engine .linuxRV a.b (readPairLog a.b i) s t ∧
      Cursor l a q m v t 214 (i+1) ∧
      HasWord t 30 (pair a.b i) ∧ HasWord t 31 (wordAt m (pair a.b i)) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  have left : wordAt (bytes a s) (pair a.b i) = wordAt m (pair a.b i) := by rw [h.mem]
  have fit := subvalid g.pairs (data.left g)
  obtain ⟨mv0,p1⟩ := one_slli e (off := 202) p0 (src := 29) (dst := 30) (by decide +kernel)
    (inst202 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.index 4 rfl
  let u1 := regStep l.actualEntry 202 u0 30 (BitVec.ofNat 64 i <<< 4)
  change At (a := a) l u1 206 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 202,
    fetchWidth (address l.actualEntry 202) 202,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 30 (BitVec.ofNat 64 i <<< 4) := word_set (validReg _ (by decide)) _
  have ranges : HasWord u1 19 a.b.ranges := act.ranges.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 30) (rhs := 19) (dst := 30) (by decide +kernel)
    (inst206 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 ranges rfl
  rw [pairShift,BitVec.add_comm (BitVec.ofNat 64 (16 * i)) a.b.ranges] at mv1 p2
  let u2 := regStep l.actualEntry 206 u1 30 (pair a.b i)
  change At (a := a) l u2 208 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 206,
    fetchWidth (address l.actualEntry 206) 206,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 30 (pair a.b i) := word_set (validReg _ (by decide)) _
  have src2 : HasWord u2 30 (pair a.b i) := h2
  have base2 : reg u2 .x30 = pair a.b i := by
    change u2.regs.get? .x30 = some (pair a.b i) at src2
    simp [reg,src2]
  have rd2 : canRead a.b (pair a.b i) 8 := ⟨by decide,data.leftAligned g,.inr (.inr (.inl (data.left g)))⟩
  have val2 : mappedBytes (mapping a u2) (pair a.b i) 8 = wordAt m (pair a.b i) :=
    (mappedWord fit rfl).trans (left)
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 30) (dst := 31) (by decide +kernel)
    (inst208 u2 (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src2 0 rfl (pair a.b i) (by simp;rfl) rd2 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at mv2 p3
  let u3 := regStep l.actualEntry 208 u2 31 (wordAt m (pair a.b i))
  change At (a := a) l u3 212 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 208,
    fetchWidth (address l.actualEntry 208) 208,[(.read,reg u2 .x30,8)]⟩] u2 u3 at r2
  rw [← e.located.entry,base2] at r2
  have h3 : HasWord u3 31 (wordAt m (pair a.b i)) := word_set (validReg _ (by decide)) _
  have idx : HasWord u3 29 (BitVec.ofNat 64 i) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h.index
  obtain ⟨mv3,p4⟩ := one_addi e (off := 212) p3 (src := 29) (dst := 29) (by decide +kernel)
    (inst212 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ idx 1 rfl
  let u4 := regStep l.actualEntry 212 u3 29 (BitVec.ofNat 64 i + 1)
  change At (a := a) l u4 214 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 212,
    fetchWidth (address l.actualEntry 212) 212,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 29 (BitVec.ofNat 64 i + 1) := word_set (validReg _ (by decide)) _
  have step : HasWord u4 29 (BitVec.ofNat 64 (i+1)) := by
    rw [BitVec.ofNat_add];exact h4
  refine ⟨u4,r0.append (r1.append (r2.append (r3))),⟨⟨p4,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,step⟩,
    (h2.regKeep (by decide)).regKeep (by decide),h3.regKeep (by decide)⟩
  all_goals iterate 4 (apply HasWord.regKeep _ (by decide))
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

end HistoryProbe
end Quic.OnAck.RISCV64
