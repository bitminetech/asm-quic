import Proofs.QuicPacketBuildRISCV64Inline
import Proofs.QuicPacketBuildRISCV64MoveUtil

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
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

variable {q : Transfer}


open Quic.StreamFrame.Registered (ByteWrite Placed)
variable {i : Nat} {base : Bytes}

variable (j : MoveSite)

def nextMove (j : MoveSite) (n : Nat) := j.off+(if n = 0 then 18 else 2)

theorem inlineGate (e : Loaded l a) (m : Inline l a q base s (j.off+0) i n) :
    ∃ t, Path engine .linuxRV a.b (gateLog j a.b) s t ∧
      Inline l a q base t (nextMove j n) i n := by
  have h := m.active
  have p := h.atSite
  have cut := one_branch e p (target := j.off+18) (lhs := 12) (rhs := 0) (by cases j <;> decide +kernel)
    (move0 j _ (e.controls _ p.frame).2.1) .eq 18 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) m.count rfl rfl
    (by unfold address;rw [BitVec.add_assoc];cases j <;> rfl) (by cases j <;> decide)
  have obs0 : observe (address l.actualEntry (j.off+0)) (j.off+0) s =
      ⟨address l.actualEntry (j.off+0),fetchWidth (address l.actualEntry (j.off+0)) (j.off+0),[]⟩ := by cases j <;> rfl
  rw [gateLog,e.located.entry]
  have width : j.off+0 + instructionWidth (j.off+0) = j.off+2 := by cases j <;> rfl
  cases n with
  | zero =>
    simp only [Condition.holds,show BitVec.ofNat 64 0 = 0 from rfl,decide_true,if_true,obs0] at cut
    refine ⟨_,cut.1.path,h.jumpNext cut.2,m.sprec.jump,?_,m.remaining,m.dst.jump,m.src.jump,m.count.jump⟩
    rw [jumpMem];exact m.filled
  | succ n =>
    simp only [Condition.holds,decide_eq_true_eq,if_neg m.nonzero,obs0,width] at cut
    refine ⟨_,cut.1.path,h.skipNext cut.2,m.sprec.skip,?_,m.remaining,m.dst.skip,m.src.skip,m.count.skip⟩
    rw [skipMem];exact m.filled

def inlineSingleLog (b : Buffers) (x y : Address) : List Event :=
  [⟨address b.entry (j.off+2),fetchWidth (address b.entry (j.off+2)) (j.off+2),[(.read,y,1)]⟩,
   ⟨address b.entry (j.off+6),fetchWidth (address b.entry (j.off+6)) (j.off+6),[(.write,x,1)]⟩]

theorem inlineSingle (e : Loaded l a) (p : At (a := a) l s (j.off+2))
    {x y n : Address} (q : Three s x y n)
    (read : a.b.state.Contains y) (write : canWrite a.b x 1) :
    ∃ t, Runs a (inlineSingleLog j a.b x y) s t ∧ At (a := a) l t (j.off+10) ∧
      Three t x y n ∧ Steady s t ∧ ByteWrite (bytes a s) (bytes a t) x (bytes a s y.toNat) := by
  let val := bytes a s y.toNat
  obtain ⟨rr,pu⟩ := one_load1 e p (by cases j <;> decide +kernel) (move2 j _ (e.controls _ p.frame).2.2) (src := 11) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) y q.src 0 rfl y (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,.inl ⟨read.1,read.2⟩⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [readByte] at rr pu
  let u := regStep l.actualEntry (j.off+2) s 13 (val.toBitVec.zeroExtend 64)
  rw [show j.off+2 + instructionWidth (j.off+2) = j.off+6 by cases j <;> rfl] at pu
  change At (a := a) l u (j.off+6) at pu
  have data : HasWord u 13 (val.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have qu : Three u x y n := q.move (by decide)
  have st : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  obtain ⟨rw0,pt⟩ := one_store1 e pu (by cases j <;> decide +kernel) (move6 j _ (e.controls _ pu.frame).2.2) (base := 10) (src := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) x _ x qu.dst data 0 rfl
    (BitVec.add_zero _) write (Nat.mod_one _)
  have trim : (val.toBitVec.zeroExtend 64).setWidth (8*1) = val.toBitVec := by simp
  rw [trim] at rw0 pt
  rw [show j.off+6 + instructionWidth (j.off+6) = j.off+10 by cases j <;> rfl] at pt
  have run := rr.append rw0
  have readAt (b : Address) : observe (address b (j.off+2)) (j.off+2) s =
      ⟨address b (j.off+2),fetchWidth (address b (j.off+2)) (j.off+2),[(.read,reg s .x11,1)]⟩ := by cases j <;> rfl
  have writeAt (b : Address) : observe (address b (j.off+6)) (j.off+6) u =
      ⟨address b (j.off+6),fetchWidth (address b (j.off+6)) (j.off+6),[(.write,reg u .x10,1)]⟩ := by cases j <;> rfl
  rw [readAt,writeAt,q.see11,reg10 qu.dst] at run
  refine ⟨_,?_,pt,qu.store,st.store,?_⟩
  · rw [inlineSingleLog,e.located.entry]
    exact run
  · have h := byteStore e u (j.off+6) write val
    have mem : bytes a u = bytes a s := moveMem a s _ _ _ _
    rw [mem] at h
    exact h

def inlineAdvanceLog (b : Buffers) : List Event :=
  [⟨address b.entry (j.off+10),fetchWidth (address b.entry (j.off+10)) (j.off+10),[]⟩, ⟨address b.entry (j.off+12),fetchWidth (address b.entry (j.off+12)) (j.off+12),[]⟩, ⟨address b.entry (j.off+14),fetchWidth (address b.entry (j.off+14)) (j.off+14),[]⟩, ⟨address b.entry (j.off+16),fetchWidth (address b.entry (j.off+16)) (j.off+16),[]⟩]

theorem inlineAdvance {x y n : Address} (e : Loaded l a) (p0 : At (a := a) l s (j.off+10)) (q : Three s x y n) :
    ∃ t, Runs a (inlineAdvanceLog j a.b) s t ∧ At (a := a) l t (if n - 1 = 0 then (j.off+18) else (j.off+2)) ∧
      Three t (x + 1) (y + 1) (n - 1) ∧ Steady s t ∧ bytes a t = bytes a s := by
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 11) (dst := 11) (by cases j <;> decide +kernel) (move10 j _ (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) y q.src 1 rfl
  let u1 := regStep l.actualEntry (j.off+10) s 11 (y + 1)
  rw [show j.off+10 + instructionWidth (j.off+10) = j.off+12 by cases j <;> rfl] at p1
  change At (a := a) l u1 (j.off+12) at p1
  have h0 : HasWord u1 11 (y + 1) := word_set (validReg _ (by decide)) _
  have st0 : Steady s u1 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have m0 : bytes a u1 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 10) (dst := 10) (by cases j <;> decide +kernel) (move12 j _ (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) x (q.dst.regKeep (by decide)) 1 rfl
  let u2 := regStep l.actualEntry (j.off+12) u1 10 (x + 1)
  rw [show j.off+12 + instructionWidth (j.off+12) = j.off+14 by cases j <;> rfl] at p2
  change At (a := a) l u2 (j.off+14) at p2
  have h1 : HasWord u2 10 (x + 1) := word_set (validReg _ (by decide)) _
  have st1 : Steady s u2 := st0.move (by simp [ScratchRegister,xreg])
  have m1 : bytes a u2 = bytes a u1 := moveMem a u1 _ _ _ _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 12) (dst := 12) (by cases j <;> decide +kernel) (move14 j _ (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) n ((q.left.regKeep (by decide)).regKeep (by decide)) (-1) rfl
  rw [byteBack] at r2 p3
  let u3 := regStep l.actualEntry (j.off+14) u2 12 (n - 1)
  rw [show j.off+14 + instructionWidth (j.off+14) = j.off+16 by cases j <;> rfl] at p3
  change At (a := a) l u3 (j.off+16) at p3
  have h2 : HasWord u3 12 (n - 1) := word_set (validReg _ (by decide)) _
  have st2 : Steady s u3 := st1.move (by simp [ScratchRegister,xreg])
  have m2 : bytes a u3 = bytes a u2 := moveMem a u2 _ _ _ _
  have cut := one_branch e p3 (target := j.off+2) (lhs := 12) (rhs := 0) (by cases j <;> decide +kernel)
    (move16 j _ (e.controls _ p3.frame).2.1) .ne (-14) _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];cases j <;> rfl) (by cases j <;> decide)
  have obs10 : observe (address l.actualEntry (j.off+10)) (j.off+10) s =
      ⟨address l.actualEntry (j.off+10),fetchWidth (address l.actualEntry (j.off+10)) (j.off+10),[]⟩ := by cases j <;> rfl
  have obs12 : observe (address l.actualEntry (j.off+12)) (j.off+12) u1 =
      ⟨address l.actualEntry (j.off+12),fetchWidth (address l.actualEntry (j.off+12)) (j.off+12),[]⟩ := by cases j <;> rfl
  have obs14 : observe (address l.actualEntry (j.off+14)) (j.off+14) u2 =
      ⟨address l.actualEntry (j.off+14),fetchWidth (address l.actualEntry (j.off+14)) (j.off+14),[]⟩ := by cases j <;> rfl
  have obs16 : observe (address l.actualEntry (j.off+16)) (j.off+16) u3 =
      ⟨address l.actualEntry (j.off+16),fetchWidth (address l.actualEntry (j.off+16)) (j.off+16),[]⟩ := by cases j <;> rfl
  rw [obs10] at r0
  rw [obs12] at r1
  rw [obs14] at r2
  have width : j.off+16 + instructionWidth (j.off+16) = j.off+18 := by cases j <;> rfl
  have args : Three u3 (x+1) (y+1) (n-1) :=
    ⟨h1.regKeep (by decide),(h0.regKeep (by decide)).regKeep (by decide),h2⟩
  rw [inlineAdvanceLog,e.located.entry]
  by_cases stop : n-1 = 0
  · simp only [Condition.holds,decide_eq_true_eq,ne_eq,stop,not_true_eq_false,if_false,obs16,width] at cut
    rw [if_pos stop]
    exact ⟨_,r0.append (r1.append (r2.append cut.1)),cut.2,args.skip,st2.skip,(skipMem a u3 _ _).trans (m2.trans (m1.trans m0))⟩
  · simp only [Condition.holds,decide_eq_true_eq,if_pos stop,obs16] at cut
    rw [if_neg stop]
    exact ⟨_,r0.append (r1.append (r2.append cut.1)),cut.2,args.jump,st2.jump,(jumpMem a u3 _ _ _).trans (m2.trans (m1.trans m0))⟩

end Quic.PacketBuild.RISCV64
