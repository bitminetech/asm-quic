import Proofs.QuicExpandLabelARM64Secret

namespace Quic.ExpandLabel.ARM64
open Quic.HkdfExtract
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src dst : Address} {l : Memory}

variable {pc : Nat} {start : State}

def tlsPrefix (s : State) : List UInt8 :=
  [UInt8.ofNat ((reg s 5).toNat / 256), UInt8.ofNat (reg s 5).toNat,
    UInt8.ofNat (6 + (reg s 2).toNat),0x74,0x6c,0x73,0x31,0x33,0x20]

theorem oneByte (m : Memory) (a : Address) (b : BitVec 8) :
    collect (m.write8 a b).read8 a 1 = [UInt8.ofBitVec b] := by
  change [UInt8.ofBitVec ((m.write8 a b).read8 (atByte a 0))] = _
  simp [atByte,Memory.read8,Memory.write8]

theorem byteValue (a : Address) : UInt8.ofBitVec (a.setWidth 8) = UInt8.ofNat a.toNat := by
  apply UInt8.toNat_inj.mp
  change (a.setWidth 8).toNat = a.toNat % 256
  rw [BitVec.toNat_setWidth]

theorem highValue (a : Address) :
    UInt8.ofBitVec ((a >>> 8).setWidth 8) = UInt8.ofNat (a.toNat / 256) := by
  rw [byteValue,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem labelValue (a : Address) (h : a.toNat ≤ 32) :
    UInt8.ofBitVec ((a+6).setWidth 8) = UInt8.ofNat (6+a.toNat) := by
  rw [byteValue,BitVec.toNat_add,show (6 : Address).toNat = 6 by decide,Nat.mod_eq_of_lt (by omega),Nat.add_comm]

theorem prefixText (m : Memory) (a : Address) :
    collect (m.write64 a 0x203331736c74#64).read8 a 6 = [0x74,0x6c,0x73,0x31,0x33,0x20] := by
  let value := 0x203331736c74#64
  have v (i : Nat) (hi : i < 8) : (m.write64 a value).read8 (atByte a i) =
      value.extractLsb' (8*i) 8 := by
    unfold atByte
    rw [← Quic.MessageHash.ARM64.extractRead _ _ _ hi,word_roundtrip]
  change [UInt8.ofBitVec ((m.write64 a value).read8 (atByte a 0)),
    UInt8.ofBitVec ((m.write64 a value).read8 (atByte a 1)),
    UInt8.ofBitVec ((m.write64 a value).read8 (atByte a 2)),
    UInt8.ofBitVec ((m.write64 a value).read8 (atByte a 3)),
    UInt8.ofBitVec ((m.write64 a value).read8 (atByte a 4)),
    UInt8.ofBitVec ((m.write64 a value).read8 (atByte a 5))] = _
  rw [v 0 (by decide),v 1 (by decide),v 2 (by decide),v 3 (by decide),v 4 (by decide),v 5 (by decide)]
  unfold value
  decide +kernel

theorem prefixValue (t : State) : reg (op37 (op36 (op35 (op34 t)))) 9 = 0x203331736c74#64 := by
  simp [op37,op36,op35,op34,reg,Quic.HeapFree.ARM64.reg,State.readReg64,RegFile.read,RegFile.write]

theorem storedByte (s : State) (m : Memory) (i : Nat) (v : BitVec 8) :
    Changed s i 1 m (m.write8 (spot s i) v) := by
  refine ⟨store8 (keep _),?_⟩
  intro p outside
  have ne : p ≠ spot s i := by
    rintro rfl
    exact outside ⟨Nat.le_refl _,by omega⟩
  simp [Memory.write8,ne]

theorem prefixBytes (e : Entry os base s) (m : Memory) :
    let a := m.write8 (spot s 912) (((reg s 5) >>> 8).setWidth 8)
    let b := a.write8 (spot s 913) ((reg s 5).setWidth 8)
    let c := b.write8 (spot s 914) (((reg s 2)+6).setWidth 8)
    let d := c.write64 (spot s 915) 0x203331736c74#64
    collect d.read8 (spot s 912) 9 = tlsPrefix s := by
  intro a b c d
  have db : Changed s 913 1 a b := storedByte _ _ _ _
  have dc : Changed s 914 1 b c := storedByte _ _ _ _
  have dd : Changed s 915 8 c d := stored e _ _ (by decide)
  have b0 : Same s a d 912 1 := ((db.same e (by decide) (by decide) (by decide)).trans
      (dc.same e (by decide) (by decide) (by decide))).trans (dd.same e (by decide) (by decide) (by decide))
  have b1 : Same s b d 913 1 := (dc.same e (by decide) (by decide) (by decide)).trans
      (dd.same e (by decide) (by decide) (by decide))
  have b2 : Same s c d 914 1 := dd.same e (by decide) (by decide) (by decide)
  rw [collect_split d.read8 _ 3 6,collect_split d.read8 _ 2 1,collect_split d.read8 _ 1 1,
    show atByte (spot s 912) 1 = spot s 913 from plus (bottom s) 912 1,
    show atByte (spot s 912) 2 = spot s 914 from plus (bottom s) 912 2,
    show atByte (spot s 912) 3 = spot s 915 from plus (bottom s) 912 3,
    b0.bytes e (by decide) (by decide) (by decide),b1.bytes e (by decide) (by decide) (by decide),
    b2.bytes e (by decide) (by decide) (by decide)]
  unfold d
  rw [prefixText]
  rw [oneByte m,highValue,oneByte a,byteValue,oneByte b,labelValue (reg s 2) e.buffers.labelLen]
  rfl

end Quic.ExpandLabel.ARM64
