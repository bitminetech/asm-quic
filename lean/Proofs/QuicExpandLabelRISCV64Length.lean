import Proofs.QuicExpandLabelRISCV64Part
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


def lengthBytes (s : RAMMachine) : List UInt8 :=
  [UInt8.ofNat ((pointers s).length.toNat / 256),UInt8.ofNat (pointers s).length.toNat,
   UInt8.ofNat (6+(pointers s).labelLen.toNat)]

def lengthLog (base : Address) (s : RAMMachine) : List Event :=
  [quiet base 146,
   quiet base 150,
   touch base 154 true (offset (stack s) 192) 1,
   touch base 158 true (offset (stack s) 193) 1,
   quiet base 162,
   touch base 166 true (offset (stack s) 194) 1]

theorem lengthPath (e : Entry p base s perm) (a146 : At p base s t 146)
    (held : Held tag p s t) (f : Local p s t) (key : Secret p s t) :
    ∃ u, Path base t (lengthLog base s) u ∧ At p base s u 170 ∧ Part p s u 3 (lengthBytes s) := by
  obtain ⟨p146,a150,g⟩ := setInfo e a146 held
  have h150 : Part p s (set t (offset base 150) 24 (infoPtr s)) 0 [] :=
    ⟨g,f,⟨key.header,key.data⟩,rfl⟩
  obtain ⟨p150,a154⟩ := a150.srli e g.length
  have h154 := h150.other a154 (by decide)
  obtain ⟨p154,a158⟩ := a154.store1 e h154.held.infoPtr (written a154 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 0 site154
    (show infoPtr s + sign_extend (m:=64) (0 : BitVec 12) = offset (stack s) 192 from addOffset _ _ 0)
    (byteGrant p s (i:=0) (by decide)) (by omega)
  have obs154 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 154) 154 z = touch base 154 true (offset (stack s) 192) 1 := by
    rw [show offset (stack s) 192 = reg z .x24 by rw [reg24 ptr]];rfl
  rw [obs154 _ h154.held.infoPtr] at p154
  have h158 := h154.append e _ (by decide) a158
  obtain ⟨p158,a162⟩ := a158.store1 e h158.held.infoPtr h158.held.length
    (.inr (valid 24 (by decide))) (.inr (valid 22 (by decide))) 1 site158
    (show infoPtr s + sign_extend (m:=64) (1 : BitVec 12) = offset (stack s) 193 from addOffset _ _ 1)
    (byteGrant p s (i:=1) (by decide)) (by omega)
  have obs158 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 158) 158 z = touch base 158 true (offset (stack s) 193) 1 := by
    rw [show offset (stack s) 193 = reg z .x24+1 by rw [reg24 ptr];exact (addOffset _ _ 1).symm];rfl
  rw [obs158 _ h158.held.infoPtr] at p158
  have h162 := h158.append e _ (by decide) a162
  obtain ⟨p162,a166⟩ := a162.addi e h162.held.labelLen (.inr (valid 19 (by decide))) 5 (valid 5 (by decide)) 6 site162
  rw [show sign_extend (m:=64) (6 : BitVec 12) = 6 from rfl] at p162 a166
  have h166 := h162.other a166 (by decide)
  obtain ⟨p166,a170⟩ := a166.store1 e h166.held.infoPtr (written a166 (by decide))
    (.inr (valid 24 (by decide))) (.inr (valid 5 (by decide))) 2 site166
    (show infoPtr s + sign_extend (m:=64) (2 : BitVec 12) = offset (stack s) 194 from addOffset _ _ 2)
    (byteGrant p s (i:=2) (by decide)) (by omega)
  have obs166 (z : RAMMachine) (ptr : HasWord z 24 (infoPtr s)) :
      observe (offset base 166) 166 z = touch base 166 true (offset (stack s) 194) 1 := by
    rw [show offset (stack s) 194 = reg z .x24+2 by rw [reg24 ptr];exact (addOffset _ _ 2).symm];rfl
  rw [obs166 _ h166.held.infoPtr] at p166
  have h170 := h166.append e _ (by decide) a170
  refine ⟨_,p146.trans (p150.trans (p154.trans (p158.trans (p162.trans (p166))))),a170,?_⟩
  rw [lengthBytes,← highValue,← byteValue (pointers s).length,
    ← labelValue (pointers s).labelLen e.buffers.labelLen]
  exact h170

end Quic.ExpandLabel.RISCV64
