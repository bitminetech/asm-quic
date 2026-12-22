import Proofs.QuicExpandLabelRISCV64Secret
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


variable {bs : List UInt8}

theorem sameDelta (e : Entry p base s perm)
    (d : Delta (stack s) i n (view p t).byteAt (view p u).byteAt)
    (hi : i < 592) (lo : k < 592) (sep : i+n ≤ k ∨ k+j ≤ i) :
    Same p s t u k j := by
  intro a hit
  apply d
  change within (atByte (stack s) k) j a at hit
  rw [within,(floor e).index lo] at hit
  rw [within,(floor e).index hi]
  omega

structure Part (p : Placement) (s t : RAMMachine) (i : Nat) (bs : List UInt8) : Prop where
  held : Held (infoPtr s) p s t
  outside : Local p s t
  key : Secret p s t
  data : collect (view p t).byteAt (infoPtr s) i = bs

theorem Part.other (h : Part p s t i bs) (_pos : At p base s (set t next k v) pc)
    (ok : tempReg k) : Part p s (set t next k v) i bs :=
  ⟨h.held.set ok,h.outside,⟨h.key.header,h.key.data⟩,h.data⟩

theorem byteGrant (p : Placement) (s : RAMMachine) (fit : i < 80) :
    writeAt p s (offset (stack s) (192+ i)) 1 :=
  stackWrite (by omega) (by decide) (by omega)

theorem Part.append (h : Part p s t i bs) (e : Entry p base s perm)
    (b : BitVec 8) (fit : i < 80)
    (_pos : At p base s (store p t next (offset (stack s) (192+ i)) 1 b) pc) :
    Part p s (store p t next (offset (stack s) (192+ i)) 1 b) (i+1)
      (bs ++ [UInt8.ofBitVec b]) := by
  let u := store p t next (offset (stack s) (192+ i)) 1 b
  have ok := byteGrant p s fit
  have d := storeDelta (t:=t) (next:=next) (d:=b) e ok (by omega) (by omega)
  have same : Same p s t u 192 i := sameDelta e d (by omega) (by decide) (by omega)
  refine ⟨h.held.write e ok (by omega) (by omega) (by omega),
    h.outside.extend e d (by omega) (by omega),
    h.key.keep e (sameDelta e d (by omega) (by decide) (by omega)),?_⟩
  change collect (view p u).byteAt (offset (stack s) 192) (i+1) = _
  rw [collect_split,same.bytes e (by decide) (Nat.le_refl _) (by omega)]
  have part : collect (view p t).byteAt (offset (stack s) 192) i = bs := h.data
  rw [part,show atByte (offset (stack s) 192) i = offset (stack s) (192+ i) from offsetPlus _ _ _]
  change bs ++ [UInt8.ofBitVec ((view p u).byteAt (atByte (offset (stack s) (192+ i)) 0))] = _
  rw [show atByte (offset (stack s) (192+ i)) 0 = offset (stack s) (192+ i) by simp [atByte]]
  unfold u
  rw [storedByte]

theorem reg24 (h : HasWord t 24 v) : reg t .x24 = v := by
  change t.regs.get? .x24 = some v at h
  simp [reg,h]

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

end Quic.ExpandLabel.RISCV64
