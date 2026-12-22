import Proofs.QuicExpandLabelX86Data

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {dst : Val} {pc : Nat}

def tlsPrefix (s : Cpu) : List UInt8 :=
  [UInt8.ofNat ((s.regs.r9).toNat / 256), UInt8.ofNat (s.regs.r9).toNat,
    UInt8.ofNat (6 + (s.regs.rdx).toNat),0x74,0x6c,0x73,0x31,0x33,0x20]

theorem oneByte (m : Mem) (a : Val) (b : Val) :
    collect (m.writeSize .b a b).read a 1 = [UInt8.ofBitVec (b.setWidth 8)] := by
  change [UInt8.ofBitVec ((m.writeSize .b a b).read (atByte a 0))] = _
  rw [show atByte a 0 = a by simp [atByte]]
  change [UInt8.ofBitVec ((m.write a (b.extractLsb' 0 8)).read a)] = _
  rw [Mem.read_write_same]
  rfl

theorem byteValue (a : Val) : UInt8.ofBitVec (a.setWidth 8) = UInt8.ofNat a.toNat := by
  apply UInt8.toNat_inj.mp
  change (a.setWidth 8).toNat = a.toNat % 256
  rw [BitVec.toNat_setWidth]

theorem highValue (a : Val) :
    UInt8.ofBitVec ((a >>> 8).setWidth 8) = UInt8.ofNat (a.toNat / 256) := by
  rw [byteValue,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem labelValue (a : Val) (h : a.toNat ≤ 32) :
    UInt8.ofBitVec ((a+6).setWidth 8) = UInt8.ofNat (6+a.toNat) := by
  rw [byteValue,BitVec.toNat_add,show (6 : Val).toNat = 6 by decide,Nat.mod_eq_of_lt (by omega),Nat.add_comm]

theorem prefixText (m : Mem) (a : Val) :
    collect (m.writeSize .q a 0x203331736c74#64).read a 6 = [0x74,0x6c,0x73,0x31,0x33,0x20] := by
  let value := 0x203331736c74#64
  have v (i : Nat) (hi : i < 8) : (m.writeSize .q a value).read (atByte a i) =
      value.extractLsb' (8*i) 8 := by
    rw [← byteAt _ _ _ hi,read_write_word]
  change [UInt8.ofBitVec ((m.writeSize .q a value).read (atByte a 0)),
    UInt8.ofBitVec ((m.writeSize .q a value).read (atByte a 1)),
    UInt8.ofBitVec ((m.writeSize .q a value).read (atByte a 2)),
    UInt8.ofBitVec ((m.writeSize .q a value).read (atByte a 3)),
    UInt8.ofBitVec ((m.writeSize .q a value).read (atByte a 4)),
    UInt8.ofBitVec ((m.writeSize .q a value).read (atByte a 5))] = _
  rw [v 0 (by decide),v 1 (by decide),v 2 (by decide),v 3 (by decide),v 4 (by decide),v 5 (by decide)]
  unfold value
  decide +kernel

theorem storedByte (s : Cpu) (m : Mem) (i : Nat) (v : Val) :
    Delta (bottom s) i 1 m.read (m.writeSize .b (spot s i) v).read := by
  intro p off
  change (m.write (spot s i) (v.extractLsb' 0 8)).read p = _
  apply Mem.read_write_ne
  intro eq
  subst p
  exact off ⟨Nat.le_refl _,Nat.lt_succ_self _⟩

theorem prefixBytes (e : Entry os base s) (m : Mem) :
    let a := m.writeSize .b (spot s 976) (s.regs.r9 >>> 8)
    let b := a.writeSize .b (spot s 977) s.regs.r9
    let c := b.writeSize .b (spot s 978) (s.regs.rdx+6)
    let d := c.writeSize .q (spot s 979) 0x203331736c74#64
    collect d.read (spot s 976) 9 = tlsPrefix s := by
  intro a b c d
  have db : Delta (bottom s) 977 1 a.read b.read := storedByte _ _ _ _
  have dc : Delta (bottom s) 978 1 b.read c.read := storedByte _ _ _ _
  have dd : Delta (bottom s) 979 8 c.read d.read := stored _ _ e _ (by decide)
  have b0 : Same s a d 976 1 := ((sameDelta e db (by decide) (by decide) (by decide)).trans
      (sameDelta e dc (by decide) (by decide) (by decide))).trans (sameDelta e dd (by decide) (by decide) (by decide))
  have b1 : Same s b d 977 1 := (sameDelta e dc (by decide) (by decide) (by decide)).trans
      (sameDelta e dd (by decide) (by decide) (by decide))
  have b2 : Same s c d 978 1 := sameDelta e dd (by decide) (by decide) (by decide)
  rw [collect_split d.read _ 3 6,collect_split d.read _ 2 1,collect_split d.read _ 1 1,
    show atByte (spot s 976) 1 = spot s 977 from plus (bottom s) 976 1,
    show atByte (spot s 976) 2 = spot s 978 from plus (bottom s) 976 2,
    show atByte (spot s 976) 3 = spot s 979 from plus (bottom s) 976 3,
    b0.bytes e (by decide) (by decide) (by decide),b1.bytes e (by decide) (by decide) (by decide),
    b2.bytes e (by decide) (by decide) (by decide)]
  unfold d
  rw [prefixText]
  rw [oneByte m,highValue,oneByte a,byteValue,oneByte b,labelValue (s.regs.rdx) e.buffers.labelLen]
  rfl

end Quic.ExpandLabel.X86_64
