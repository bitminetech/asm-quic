import Proofs.QuicFramesOutRISCV64Inline
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}

theorem inlineGate (e : Loaded l a) (p : At (a := a) l s 732)
    {x y n : Address} (q : Three s x y n) (nz : n ≠ 0) :
    ∃ t, Runs a [⟨address a.b.entry 732,
      fetchWidth (address a.b.entry 732) 732,[]⟩] s t ∧
      At (a := a) l t 734 ∧ Three t x y n ∧ Steady s t ∧ bytes a t = bytes a s := by
  have cut := one_branch e p (target := 750) (lhs := 12) (rhs := 0) (by decide +kernel) (inst732 _ (e.controls _ p.frame).2.1) .eq 18 n 0
    (.inr (validReg _ (by decide))) (.inl rfl) q.left rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz] at cut
  obtain ⟨r,h⟩ := cut
  rw [e.located.entry]
  exact ⟨_,r,h,q.skip,(Steady.refl s).skip,skipMem _ _ _ _⟩

def inlineSingleLog (b : Buffers) (x y : Address) : List Event :=
  [⟨address b.entry 734,fetchWidth (address b.entry 734) 734,[(.read,y,1)]⟩,
   ⟨address b.entry 738,fetchWidth (address b.entry 738) 738,[(.write,x,1)]⟩]

theorem inlineSingle (e : Loaded l a) (p : At (a := a) l s 734)
    {x y n : Address} (q : Three s x y n)
    (read : a.b.state.Contains y) (write : canWrite a.b x 1) :
    ∃ t, Runs a (inlineSingleLog a.b x y) s t ∧ At (a := a) l t 742 ∧
      Three t x y n ∧ Steady s t ∧ ByteWrite (bytes a s) (bytes a t) x (bytes a s y.toNat) := by
  let val := bytes a s y.toNat
  obtain ⟨rr,pu⟩ := one_load1 e p (by decide +kernel) (inst734 _ (e.controls _ p.frame).2.2) (src := 11) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) y q.src 0 rfl y (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,.inl ⟨read.1,read.2⟩⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [readByte] at rr pu
  let u := regStep l.actualEntry 734 s 15 (val.toBitVec.zeroExtend 64)
  change At (a := a) l u 738 at pu
  have data : HasWord u 15 (val.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have qu : Three u x y n := q.move (by decide)
  have st : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  obtain ⟨rw0,pt⟩ := one_store1 e pu (by decide +kernel) (inst738 _ (e.controls _ pu.frame).2.2) (base := 10) (src := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) x _ x qu.dst data 0 rfl
    (BitVec.add_zero _) write (Nat.mod_one _)
  have trim : (val.toBitVec.zeroExtend 64).setWidth (8*1) = val.toBitVec := by simp
  rw [trim] at rw0 pt
  have run := rr.append rw0
  have readAt (b : Address) : observe (address b 734) 734 s =
      ⟨address b 734,fetchWidth (address b 734) 734,[(.read,reg s .x11,1)]⟩ := rfl
  have writeAt (b : Address) : observe (address b 738) 738 u =
      ⟨address b 738,fetchWidth (address b 738) 738,[(.write,reg u .x10,1)]⟩ := rfl
  rw [readAt,writeAt,q.see11,reg10 qu.dst] at run
  refine ⟨_,?_,pt,qu.store,st.store,?_⟩
  · rw [inlineSingleLog,e.located.entry]
    exact run
  · have h := byteStore e u 738 write val
    have mem : bytes a u = bytes a s := moveMem a s _ _ _ _
    rw [mem] at h
    exact h

def inlineAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry 742,fetchWidth (address b.entry 742) 742,[]⟩, ⟨address b.entry 744,fetchWidth (address b.entry 744) 744,[]⟩, ⟨address b.entry 746,fetchWidth (address b.entry 746) 746,[]⟩, ⟨address b.entry 748,fetchWidth (address b.entry 748) 748,[]⟩]

theorem inlineAdvance {x y n : Address} (e : Loaded l a) (p0 : At (a := a) l s 742) (q : Three s x y n) :
    ∃ t, Runs a (inlineAdvanceLog a.b) s t ∧ At (a := a) l t 732 ∧
      Three t (x + 1) (y + 1) (n - 1) ∧ Steady s t ∧ bytes a t = bytes a s := by
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 10) (dst := 10) (by decide +kernel) (inst742 _ (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) x q.dst 1 rfl
  let u1 := regStep l.actualEntry 742 s 10 (x + 1)
  change At (a := a) l u1 744 at p1
  have h0 : HasWord u1 10 (x + 1) := word_set (validReg _ (by decide)) _
  have st0 : Steady s u1 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have m0 : bytes a u1 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 11) (dst := 11) (by decide +kernel) (inst744 _ (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) y (q.src.regKeep (by decide)) 1 rfl
  let u2 := regStep l.actualEntry 744 u1 11 (y + 1)
  change At (a := a) l u2 746 at p2
  have h1 : HasWord u2 11 (y + 1) := word_set (validReg _ (by decide)) _
  have st1 : Steady s u2 := st0.move (by simp [ScratchRegister,xreg])
  have m1 : bytes a u2 = bytes a u1 := moveMem a u1 _ _ _ _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 12) (dst := 12) (by decide +kernel) (inst746 _ (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) n ((q.left.regKeep (by decide)).regKeep (by decide)) (-1) rfl
  rw [byteBack] at r2 p3
  let u3 := regStep l.actualEntry 746 u2 12 (n - 1)
  change At (a := a) l u3 748 at p3
  have h2 : HasWord u3 12 (n - 1) := word_set (validReg _ (by decide)) _
  have st2 : Steady s u3 := st1.move (by simp [ScratchRegister,xreg])
  have m2 : bytes a u3 = bytes a u2 := moveMem a u2 _ _ _ _
  obtain ⟨r3,p4⟩ := one_jal e p3 (dest := 732) (by decide +kernel) (inst748 _ (e.controls _ p3.frame).2.1) (-16) rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have run := r0.append (r1.append (r2.append r3))
  refine ⟨_,?_,p4,Three.jump ⟨(h0.regKeep (by decide)).regKeep (by decide),
    h1.regKeep (by decide),h2⟩,st2.jump,(jumpMem a u3 _ _ _).trans (m2.trans (m1.trans m0))⟩
  rw [inlineAdvanceLog,e.located.entry]
  exact run

end Quic.FramesOut.RISCV64
