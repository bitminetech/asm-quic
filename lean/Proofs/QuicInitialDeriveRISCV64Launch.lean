import Proofs.QuicInitialDeriveRISCV64Data
noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem cidKept {xs : List UInt8} (size : xs.length ≤ 20) (e : Entry p base s perm)
    (d : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 416) (sep : 208 ≤ i)
    (h : Staged (rd p t) (view p t).byteAt (offset (stack s) 160) xs) :
    Staged (rd p u) (view p u).byteAt (offset (stack s) 160) xs := by
  apply h.keep
  · intro j hj
    change rd p u (atByte (atByte (stack s) 160) (8 * j)) = rd p t (atByte (atByte (stack s) 160) (8 * j))
    rw [plus]
    exact wordSame (k:=160+8 * j) e d hi (by omega) (by omega)
  · intro j hj
    have bound : j < 20 := Nat.lt_of_lt_of_le hj size
    unfold offset
    change (view p u).byteAt (atByte (atByte (stack s) 160) (24+j)) = (view p t).byteAt (atByte (atByte (stack s) 160) (24+j))
    rw [plus]
    exact d.kept (floor e) hi (by omega) (by omega)

structure ForExtract (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (hmacPC base+304)
  ret : t.regs.get? .x1 = some (offset base 240)
  held : Held p s t
  frame : Frame s t (writes p s)
  key : HasWord t 10 (offset (stack s) 112)
  msg : HasWord t 11 (offset (stack s) 160)
  scratch : HasWord t 12 (offset (stack s) 272)
  out : HasWord t 13 (offset (stack s) 208)
  size : rd p t (slot s 34) = 128
  keyBytes : Staged (rd p t) (view p t).byteAt (offset (stack s) 112) salt
  msgBytes : Staged (rd p t) (view p t).byteAt (offset (stack s) 160) (input (pointers base s) (count p s) (view p s).byteAt)

def launchLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 222,touch base 226 true (slot s 34) 8,quiet base 228,
   quiet base 230,quiet base 232,quiet base 234,quiet base 236]

theorem readCall : view p (called t a b) = view p t := rfl
theorem readSet : view p (set t a i b) = view p t := rfl

theorem launch (e : Entry p base s perm) (h : At p base s t 222) (hold : Held p s t)
    (hs : Staged (rd p t) (view p t).byteAt (offset (stack s) 112) salt)
    (hm : Staged (rd p t) (view p t).byteAt (offset (stack s) 160) (input (pointers base s) (count p s) (view p s).byteAt)) :
    ∃ u, Path base t (launchLog base s) u ∧ ForExtract p base s u := by
  have len : (input (pointers base s) (count p s) (view p s).byteAt).length ≤ 20 := by
    rw [inputSize];exact e.length
  obtain ⟨p222,a226⟩ := h.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 128 site222
  rw [show (0 : Address) + sign_extend (m:=64) (128 : BitVec 12) = 128 from BitVec.zero_add _] at p222 a226
  have h226 := heldSet a226 hold (by decide)
  obtain ⟨p226,a228⟩ := a226.store8 e h226.sp (written a226 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 5 (by decide))) 272 site226
    (show stack s + sign_extend (m:=64) (272 : BitVec 12) = slot s 34 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs226 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 226) 226 u = touch base 226 true (slot s 34) 8 := by
    rw [show slot s 34 = reg u .x2+272 by rw [reg2 sp];rfl];rfl
  rw [obs226 _ h226.sp] at p226
  have h228 := heldSlot a228 h226 e (by decide) (by decide)
  obtain ⟨p228,a230⟩ := a228.addi e h228.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site228
  have h230 := heldSet a230 h228 (by decide)
  obtain ⟨p230,a232⟩ := a230.addi e h230.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 160 site230
  have h232 := heldSet a232 h230 (by decide)
  obtain ⟨p232,a234⟩ := a232.addi e h232.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 272 site232
  have h234 := heldSet a234 h232 (by decide)
  obtain ⟨p234,a236⟩ := a234.addi e h234.sp (.inr (valid 2 (by decide))) 13 (valid 13 (by decide)) 208 site234
  have h236 := heldSet a236 h234 (by decide)
  have eq : offset base 236 + (62964 : BitVec 21).signExtend 64 = hmacPC base+304 := by
    change base+236+62964 = base+62896+304
    bv_omega
  have even : (hmacPC base+304).toNat%2 = 0 := by
    have := e.aligned
    rw [hmacPC,BitVec.toNat_add,BitVec.toNat_add]
    change (((base.toNat+62896)% (2^64)+304)%(2^64))%2 = 0
    omega
  obtain ⟨p236,pc,ret,f⟩ := a236.call e 62964 site236 eq even
  have d := afterStore a228 e (by decide)
  have sk := saltKept e d (by decide) (by decide) hs
  have mk := cidKept len e d (by decide) (by decide) hm
  refine ⟨_,p222.trans (p226.trans (p228.trans (p230.trans (p232.trans (p234.trans p236))))),⟨pc,ret,h236.call,f,?_,?_,?_,?_,?_,
    ?_,?_⟩⟩
  · exact (carried a236 (carried a234 (carried a232 (written a230 (by decide)) (by decide)) (by decide)) (by decide)).call (by decide)
  · exact (carried a236 (carried a234 (written a232 (by decide)) (by decide)) (by decide)).call (by decide)
  · exact (carried a236 (written a234 (by decide)) (by decide)).call (by decide)
  · exact (written a236 (by decide)).call (by decide)
  · unfold rd
    rw [readCall,readSet,readSet,readSet,readSet]
    exact storedWord e (slotGrant e (by decide : 34 < 52)) 128
  · unfold rd
    rw [readCall,readSet,readSet,readSet,readSet]
    exact sk
  · unfold rd
    rw [readCall,readSet,readSet,readSet,readSet]
    exact mk

#print axioms launch
end Quic.InitialDerive.RISCV64
