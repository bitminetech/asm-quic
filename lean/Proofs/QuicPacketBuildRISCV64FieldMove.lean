import Proofs.QuicPacketBuildRISCV64FieldAdvance

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : VarField}


variable {i off : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

theorem gate (e : Loaded l a) (p : At (a := a) l s (putBegin k + 54))
    {x y n : Address} (q : Three s x y n) (nz : n ≠ 0) :
    ∃ t, Runs a [⟨address a.b.entry (putBegin k + 54),
      fetchWidth (address a.b.entry (putBegin k + 54)) (putBegin k + 54),[]⟩] s t ∧
      At (a := a) l t (putBegin k + 56) ∧ Three t x y n ∧ Steady s t ∧ bytes a t = bytes a s := by
  have cut := one_branch e p (lhs := 12) (rhs := 0) (moveSite54 k).1 (decodeMove54 e p) .eq 18 n 0
    (.inr (validReg _ (by decide))) (.inl rfl) q.left rfl (moveEnc54 k) (moveTo54 k _) (moveEven54 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg nz,(moveSite54 k).2] at cut
  obtain ⟨r,h⟩ := cut
  rw [atMove54] at r
  rw [e.located.entry]
  exact ⟨_,r,h,q.skip,(Steady.refl s).skip,skipMem _ _ _ _⟩

def singleLog (b : Buffers) (k : VarField) (x y : Address) : List Event :=
  [⟨address b.entry (putBegin k + 56),fetchWidth (address b.entry (putBegin k + 56)) (putBegin k + 56),[(.read,y,1)]⟩,
   ⟨address b.entry (putBegin k + 60),fetchWidth (address b.entry (putBegin k + 60)) (putBegin k + 60),[(.write,x,1)]⟩]

theorem single (e : Loaded l a) (p : At (a := a) l s (putBegin k + 56))
    {x y n : Address} (q : Three s x y n)
    (read : (a.b.stack .linuxRV).Contains y) (write : canWrite a.b x 1) :
    ∃ t, Runs a (singleLog a.b k x y) s t ∧ At (a := a) l t (putBegin k + 64) ∧
      Three t x y n ∧ Steady s t ∧ ByteWrite (bytes a s) (bytes a t) x (bytes a s y.toNat) := by
  let val := bytes a s y.toNat
  obtain ⟨rr,pu⟩ := one_load1 e p (moveSite56 k).1 (decodeMove56 e p) (src := 11) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) y q.src 0 (moveEnc56 k) y (BitVec.add_zero _)
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr (.inr ⟨read.1,read.2⟩))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [readByte] at rr pu
  rw [(moveSite56 k).2] at pu
  let u := regStep l.actualEntry (putBegin k + 56) s 15 (val.toBitVec.zeroExtend 64)
  change At (a := a) l u (putBegin k + 60) at pu
  have data : HasWord u 15 (val.toBitVec.zeroExtend 64) := word_set (validReg _ (by decide)) _
  have qu : Three u x y n := q.move (by decide)
  have st : Steady s u := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  obtain ⟨rw0,pt⟩ := one_store1 e pu (moveSite60 k).1 (decodeMove60 e pu) (base := 10) (src := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) x _ x qu.dst data 0 (moveEnc60 k)
    (BitVec.add_zero _) write (Nat.mod_one _)
  have trim : (val.toBitVec.zeroExtend 64).setWidth (8*1) = val.toBitVec := by simp
  rw [trim] at rw0 pt
  rw [(moveSite60 k).2] at pt
  have run := rr.append rw0
  rw [atMove56,atMove60,q.see11,reg10 qu.dst] at run
  refine ⟨_,?_,pt,qu.store,st.store,?_⟩
  · rw [singleLog,e.located.entry]
    exact run
  · have h := byteStore e u (putBegin k + 60) write val
    have mem : bytes a u = bytes a s := moveMem a s _ _ _ _
    rw [mem] at h
    exact h

end Quic.PacketBuild.RISCV64
