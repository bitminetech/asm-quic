import Proofs.QuicHkdfExtractRISCV64Zero
import Proofs.QuicHkdfExtractRISCV64Copy
noncomputable section
namespace Quic.HkdfExtract.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HkdfExtract.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem readCall (p : Placement) (t : RAMMachine) (x y : Address) :
    view p (called t x y) = view p t := rfl

theorem zeroEven (e : Entry p base s perm) : (offset base zeroOff).toNat % 2 = 0 := by
  have := e.aligned
  have lo := e.before
  have eq : offset base zeroOff = base - 17024 := by
    rw [BitVec.sub_eq_add_neg];rfl
  rw [eq,BitVec.toNat_sub];simp;omega

theorem Blank.keep (h : Blank p s t off) (e : Entry p base s perm)
    (d : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 400) (fit : off+32 ≤ 400) (sep : i+n ≤ off ∨ off+32 ≤ i) :
    Blank p s u off := by
  intro j hj
  exact (d.kept (k:=off+j) (floor e) hi (by omega) (by omega)).trans (h j hj)

theorem slotValue (e : Entry p base s perm) (hi : i < 50)
    (_ : At p base s (store p t next (slot s i) 8 v) pc) :
    rd p (store p t next (slot s i) 8 v) (slot s i) = v :=
  storedWord e (slotGrant e hi) v

def zeroLog62 (base : Address) (s : RAMMachine) :=
  [quiet base 62,
    quiet base 64,
    touch base 68 true (slot s 48) 8,
    quiet base 70,
    quiet base 72] ++ zeroLog base s 136

theorem clear62 (e : Entry p base s perm) (a62 : At p base s t 62)
    (h62 : Held p s t) (hd : Headers p s t) :
    ∃ u, Path base t (zeroLog62 base s) u ∧ At p base s u 76 ∧ Held p s u ∧
      Headers p s u ∧ Blank p s u 136 := by
  obtain ⟨p62,a64⟩ := a62.addi e h62.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 136 site62
  rw [show stack s + sign_extend (m:=64) (136 : BitVec 12) = slot s 17 from rfl] at p62 a64
  have h64 := heldSet a64 h62 (by decide)
  obtain ⟨p64,a68⟩ := a64.addi e (zero _) (.inl rfl) 11 (valid 11 (by decide)) 32 site64
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p64 a68
  have h68 := heldSet a68 h64 (by decide)
  obtain ⟨p68,a70⟩ := a68.store8 e h68.sp (written a68 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 11 (by decide))) 384 site68
    (show stack s + sign_extend (m:=64) (384 : BitVec 12) = slot s 48 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs68 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 68) 68 u = touch base 68 true (slot s 48) 8 := by
    rw [show slot s 48 = reg u .x2+384 by rw [reg2 sp];rfl];rfl
  rw [obs68 _ h68.sp] at p68
  have h70 := heldSlot a70 h68 e (by decide) (by decide)
  obtain ⟨p70,a72⟩ := a70.addi e h70.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 384 site70
  rw [show stack s + sign_extend (m:=64) (384 : BitVec 12) = slot s 48 from rfl] at p70 a72
  have h72 := heldSet a72 h70 (by decide)
  obtain ⟨p72,pc,link,frame⟩ := a72.call e (-17096) site72
    (show offset base 72 + ((-17096) : BitVec 21).signExtend 64 = offset base zeroOff by
      rw [offset,BitVec.add_assoc];rfl) (zeroEven e)
  have amt := slotValue (i:=48) e (by decide) a70
  have d := slotDelta (i:=48) e (by decide) a70
  have hd' := hd.keep e d (by decide) (by decide) (by decide)
  obtain ⟨v,run,r,f,delta,blank⟩ := zeroLeaf (off:=136) (m:=76) e ⟨pc,frame⟩ h72.call link
    ((carried a72 (carried a68 (written a64 (by decide)) (by decide)).stored (by decide)).call (by decide)) ((written a72 (by decide)).call (by decide))
    (by unfold rd;rw [readCall,readSet];exact amt) (by decide) (by decide) (by decide) (by decide)
  rw [readCall,readSet] at delta
  exact ⟨v,((p62.trans (p64.trans (p68.trans (p70)))).trans p72).trans run,r,f,
    hd'.keep e delta (by decide) (by decide) (by decide),blank⟩

def zeroLog76 (base : Address) (s : RAMMachine) :=
  [quiet base 76,
    quiet base 78,
    touch base 82 true (slot s 48) 8,
    quiet base 84,
    quiet base 86] ++ zeroLog base s 192

theorem clear76 (e : Entry p base s perm) (a76 : At p base s t 76)
    (h76 : Held p s t) (hd : Headers p s t) (prev : Blank p s t 136) :
    ∃ u, Path base t (zeroLog76 base s) u ∧ At p base s u 90 ∧ Held p s u ∧
      Headers p s u ∧ Blank p s u 136 ∧ Blank p s u 192 := by
  obtain ⟨p76,a78⟩ := a76.addi e h76.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 192 site76
  rw [show stack s + sign_extend (m:=64) (192 : BitVec 12) = slot s 24 from rfl] at p76 a78
  have h78 := heldSet a78 h76 (by decide)
  obtain ⟨p78,a82⟩ := a78.addi e (zero _) (.inl rfl) 11 (valid 11 (by decide)) 32 site78
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p78 a82
  have h82 := heldSet a82 h78 (by decide)
  obtain ⟨p82,a84⟩ := a82.store8 e h82.sp (written a82 (by decide)) (.inr (valid 2 (by decide)))
    (.inr (valid 11 (by decide))) 384 site82
    (show stack s + sign_extend (m:=64) (384 : BitVec 12) = slot s 48 from rfl)
    (slotGrant e (by decide)) (slotAligned e (by decide))
  have obs82 (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 82) 82 u = touch base 82 true (slot s 48) 8 := by
    rw [show slot s 48 = reg u .x2+384 by rw [reg2 sp];rfl];rfl
  rw [obs82 _ h82.sp] at p82
  have h84 := heldSlot a84 h82 e (by decide) (by decide)
  obtain ⟨p84,a86⟩ := a84.addi e h84.sp (.inr (valid 2 (by decide))) 11 (valid 11 (by decide)) 384 site84
  rw [show stack s + sign_extend (m:=64) (384 : BitVec 12) = slot s 48 from rfl] at p84 a86
  have h86 := heldSet a86 h84 (by decide)
  obtain ⟨p86,pc,link,frame⟩ := a86.call e (-17110) site86
    (show offset base 86 + ((-17110) : BitVec 21).signExtend 64 = offset base zeroOff by
      rw [offset,BitVec.add_assoc];rfl) (zeroEven e)
  have amt := slotValue (i:=48) e (by decide) a84
  have d := slotDelta (i:=48) e (by decide) a84
  have hd' := hd.keep e d (by decide) (by decide) (by decide)
  obtain ⟨v,run,r,f,delta,blank⟩ := zeroLeaf (off:=192) (m:=90) e ⟨pc,frame⟩ h86.call link
    ((carried a86 (carried a82 (written a78 (by decide)) (by decide)).stored (by decide)).call (by decide)) ((written a86 (by decide)).call (by decide))
    (by unfold rd;rw [readCall,readSet];exact amt) (by decide) (by decide) (by decide) (by decide)
  rw [readCall,readSet] at delta
  have prev' := prev.keep e d (by decide) (by decide) (by decide)
  exact ⟨v,((p76.trans (p78.trans (p82.trans (p84)))).trans p86).trans run,r,f,
    hd'.keep e delta (by decide) (by decide) (by decide),
    prev'.keep e delta (by decide) (by decide) (by decide),blank⟩

end Quic.HkdfExtract.RISCV64
