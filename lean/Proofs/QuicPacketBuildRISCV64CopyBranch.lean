import Proofs.QuicPacketBuildRISCV64Enter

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


variable {off : Nat} {x y n : Address}

def alignedLog (b : Buffers) (k : VarField) : List Event :=
  [⟨address b.entry (putBegin k + 34),fetchWidth (address b.entry (putBegin k + 34)) (putBegin k + 34),[]⟩,
   ⟨address b.entry (putBegin k + 36),fetchWidth (address b.entry (putBegin k + 36)) (putBegin k + 36),[]⟩]

def unalignedLog (b : Buffers) (k : VarField) : List Event :=
  [⟨address b.entry (putBegin k + 34),fetchWidth (address b.entry (putBegin k + 34)) (putBegin k + 34),[]⟩]

theorem aligned (e : Loaded l a) (p : At (a := a) l s (putBegin k + 34))
    (q : Three s x y n) (mask : HasWord s 13 (checkAlign x y)) (z : checkAlign x y = 0) :
    ∃ t, Runs a (alignedLog a.b k) s t ∧ At (a := a) l t (putBegin k + 38) ∧
      Three t x y n ∧ HasWord t 14 8 ∧ Steady s t ∧ bytes a t = bytes a s := by
  have cut := one_branch e p (lhs := 13) (rhs := 0) (moveSite34 k).1 (decodeMove34 e p) .ne 20 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) mask rfl (moveEnc34 k) (moveTo34 k _) (moveEven34 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_neg (show ¬ checkAlign x y ≠ 0 from fun ne => ne z),(moveSite34 k).2] at cut
  obtain ⟨r,h⟩ := cut
  obtain ⟨d,t⟩ := one_addi e h (src := 0) (dst := 14) (moveSite36 k).1 (decodeMove36 e h)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 (moveEnc36 k)
  rw [(moveSite36 k).2] at t
  rw [atMove34] at r
  rw [atMove36] at d
  rw [alignedLog,e.located.entry]
  exact ⟨_,r.append d,t,q.skip.move (by decide),word_set (validReg _ (by decide)) _,
    (Steady.refl _).skip.move (by simp [ScratchRegister,xreg]),(moveMem a _ _ _ _ _).trans (skipMem a _ _ _)⟩

theorem unaligned (e : Loaded l a) (p : At (a := a) l s (putBegin k + 34))
    (q : Three s x y n) (mask : HasWord s 13 (checkAlign x y)) (z : checkAlign x y ≠ 0) :
    ∃ t, Runs a (unalignedLog a.b k) s t ∧ At (a := a) l t (putBegin k + 54) ∧
      Three t x y n ∧ Steady s t ∧ bytes a t = bytes a s := by
  have cut := one_branch e p (lhs := 13) (rhs := 0) (moveSite34 k).1 (decodeMove34 e p) .ne 20 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) mask rfl (moveEnc34 k) (moveTo34 k _) (moveEven34 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos z] at cut
  obtain ⟨r,h⟩ := cut
  rw [atMove34] at r
  rw [unalignedLog,e.located.entry]
  exact ⟨_,r,h,q.jump,(Steady.refl s).jump,jumpMem _ _ _ _ _⟩

def fieldCopyLog (b : Buffers) (k : VarField) (off n : Nat) :=
  enterLog b k ++
    (if checkAlign (b.atByte off) (srcBase b) = 0 then alignedLog b k ++ chooseLog b k off n
    else unalignedLog b k ++ walkLog b k off 0 n)

theorem copyField (e : Loaded l a) {m : Bytes} {xs : List (Nat × Address)} {n0 : Address}
    (h : PutResult l a m n0 (putSaved .linuxRV (a.b.atByte off) xs) k s)
    (fit : a.b.start + off + (k.encoded a.b).length ≤ 1184) :
    ∃ t, Runs a (fieldCopyLog a.b k off (k.encoded a.b).length) s t ∧ Copied l a k off s t := by
  obtain ⟨u,r0,p0,q0,mask,f0,m0⟩ := enterCopy e h
  unfold fieldCopyLog
  split
  next z =>
    obtain ⟨w,r1,p1,q1,eight,f1,m1⟩ := aligned e p0 q0 mask z
    have f := f0.chain f1
    have m := m1.trans m0
    obtain ⟨t,r2,c⟩ := chooseWidth e p1 q1 eight (f.sp h.active.sp) (checkAlign_ok z) (by rw [m];exact h.current) fit
    exact ⟨t,r0.append (r1.append r2),c.changeStart f m⟩
  next z =>
    obtain ⟨w,r1,p1,q1,f1,m1⟩ := unaligned e p0 q0 mask z
    have f := f0.chain f1
    have m := m1.trans m0
    obtain ⟨t,r2,c⟩ := fromByte e p1 q1 (f.sp h.active.sp) (by rw [m];exact h.current) fit
    exact ⟨t,r0.append (r1.append r2),c.changeStart f m⟩

end Quic.PacketBuild.RISCV64
