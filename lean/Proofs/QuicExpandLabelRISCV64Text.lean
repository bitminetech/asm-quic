import Proofs.QuicExpandLabelRISCV64Length
noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack Delta inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {tag next v x y src : Address}


def tlsPrefix (s : RAMMachine) := lengthBytes s ++ [0x74,0x6c,0x73,0x31,0x33,0x20]

def textLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 170,
   touch base 174 true (offset (stack s) 195) 1,
   quiet base 178,
   touch base 182 true (offset (stack s) 196) 1,
   quiet base 186,
   touch base 190 true (offset (stack s) 197) 1,
   quiet base 194,
   touch base 198 true (offset (stack s) 198) 1,
   quiet base 202,
   touch base 206 true (offset (stack s) 199) 1,
   quiet base 210,
   touch base 214 true (offset (stack s) 200) 1]

theorem textPath (e : Entry p base s perm) (a170 : At p base s t 170)
    (h170 : Part p s t 3 (lengthBytes s)) :
    ∃ u, Path base t (textLog base s) u ∧ At p base s u 218 ∧ Part p s u 9 (tlsPrefix s) := by
  obtain ⟨p170,a174⟩ := a170.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 116 site170
  rw [show (0 : Address) + sign_extend (m:=64) (116 : BitVec 12) = 116 from BitVec.zero_add _] at p170 a174
  have h174 := h170.other a174 (by decide)
  obtain ⟨p174,a178⟩ := a174.store1 e h174.held.infoPtr (written a174 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 3 site174
    (show infoPtr s + sign_extend (m:=64) (3 : BitVec 12) = offset (stack s) 195 from addOffset _ _ 3)
    (byteGrant p s (i:=3) (by decide)) (by omega)
  have obs174 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 174) 174 z = touch base 174 true (offset (stack s) 195) 1 := by
    rw [show offset (stack s) 195 = reg z .x24+3 by rw [reg24 ptr];exact (addOffset _ _ 3).symm];rfl
  rw [obs174 _ h174.held.infoPtr] at p174
  have h178 := h174.append e _ (by decide) a178
  obtain ⟨p178,a182⟩ := a178.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 108 site178
  rw [show (0 : Address) + sign_extend (m:=64) (108 : BitVec 12) = 108 from BitVec.zero_add _] at p178 a182
  have h182 := h178.other a182 (by decide)
  obtain ⟨p182,a186⟩ := a182.store1 e h182.held.infoPtr (written a182 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 4 site182
    (show infoPtr s + sign_extend (m:=64) (4 : BitVec 12) = offset (stack s) 196 from addOffset _ _ 4)
    (byteGrant p s (i:=4) (by decide)) (by omega)
  have obs182 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 182) 182 z = touch base 182 true (offset (stack s) 196) 1 := by
    rw [show offset (stack s) 196 = reg z .x24+4 by rw [reg24 ptr];exact (addOffset _ _ 4).symm];rfl
  rw [obs182 _ h182.held.infoPtr] at p182
  have h186 := h182.append e _ (by decide) a186
  obtain ⟨p186,a190⟩ := a186.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 115 site186
  rw [show (0 : Address) + sign_extend (m:=64) (115 : BitVec 12) = 115 from BitVec.zero_add _] at p186 a190
  have h190 := h186.other a190 (by decide)
  obtain ⟨p190,a194⟩ := a190.store1 e h190.held.infoPtr (written a190 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 5 site190
    (show infoPtr s + sign_extend (m:=64) (5 : BitVec 12) = offset (stack s) 197 from addOffset _ _ 5)
    (byteGrant p s (i:=5) (by decide)) (by omega)
  have obs190 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 190) 190 z = touch base 190 true (offset (stack s) 197) 1 := by
    rw [show offset (stack s) 197 = reg z .x24+5 by rw [reg24 ptr];exact (addOffset _ _ 5).symm];rfl
  rw [obs190 _ h190.held.infoPtr] at p190
  have h194 := h190.append e _ (by decide) a194
  obtain ⟨p194,a198⟩ := a194.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 49 site194
  rw [show (0 : Address) + sign_extend (m:=64) (49 : BitVec 12) = 49 from BitVec.zero_add _] at p194 a198
  have h198 := h194.other a198 (by decide)
  obtain ⟨p198,a202⟩ := a198.store1 e h198.held.infoPtr (written a198 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 6 site198
    (show infoPtr s + sign_extend (m:=64) (6 : BitVec 12) = offset (stack s) 198 from addOffset _ _ 6)
    (byteGrant p s (i:=6) (by decide)) (by omega)
  have obs198 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 198) 198 z = touch base 198 true (offset (stack s) 198) 1 := by
    rw [show offset (stack s) 198 = reg z .x24+6 by rw [reg24 ptr];exact (addOffset _ _ 6).symm];rfl
  rw [obs198 _ h198.held.infoPtr] at p198
  have h202 := h198.append e _ (by decide) a202
  obtain ⟨p202,a206⟩ := a202.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 51 site202
  rw [show (0 : Address) + sign_extend (m:=64) (51 : BitVec 12) = 51 from BitVec.zero_add _] at p202 a206
  have h206 := h202.other a206 (by decide)
  obtain ⟨p206,a210⟩ := a206.store1 e h206.held.infoPtr (written a206 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 7 site206
    (show infoPtr s + sign_extend (m:=64) (7 : BitVec 12) = offset (stack s) 199 from addOffset _ _ 7)
    (byteGrant p s (i:=7) (by decide)) (by omega)
  have obs206 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 206) 206 z = touch base 206 true (offset (stack s) 199) 1 := by
    rw [show offset (stack s) 199 = reg z .x24+7 by rw [reg24 ptr];exact (addOffset _ _ 7).symm];rfl
  rw [obs206 _ h206.held.infoPtr] at p206
  have h210 := h206.append e _ (by decide) a210
  obtain ⟨p210,a214⟩ := a210.addi e (zero _) (.inl rfl) 5 (valid 5 (by decide)) 32 site210
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = 32 from BitVec.zero_add _] at p210 a214
  have h214 := h210.other a214 (by decide)
  obtain ⟨p214,a218⟩ := a214.store1 e h214.held.infoPtr (written a214 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 8 site214
    (show infoPtr s + sign_extend (m:=64) (8 : BitVec 12) = offset (stack s) 200 from addOffset _ _ 8)
    (byteGrant p s (i:=8) (by decide)) (by omega)
  have obs214 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 214) 214 z = touch base 214 true (offset (stack s) 200) 1 := by
    rw [show offset (stack s) 200 = reg z .x24+8 by rw [reg24 ptr];exact (addOffset _ _ 8).symm];rfl
  rw [obs214 _ h214.held.infoPtr] at p214
  have h218 := h214.append e _ (by decide) a218
  exact ⟨_,p170.trans (p174.trans (p178.trans (p182.trans (p186.trans (p190.trans (p194.trans (p198.trans (p202.trans (p206.trans (p210.trans (p214))))))))))),a218,h218⟩

def prefixLog (base : Address) (s : RAMMachine) :=
  secretLog base s ++ (lengthLog base s ++ textLog base s)

theorem prefixPath (e : Entry p base s perm) :
    ∃ u, Path base s (prefixLog base s) u ∧ At p base s u 218 ∧ Part p s u 9 (tlsPrefix s) := by
  obtain ⟨t,q,a,h,f,key⟩ := stageSecret e
  obtain ⟨v,r,b,h'⟩ := lengthPath e a h f key
  obtain ⟨u,w,c,part⟩ := textPath e b h'
  exact ⟨u,q.trans (r.trans w),c,part⟩

end Quic.ExpandLabel.RISCV64
