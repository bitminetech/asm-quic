import Proofs.QuicSendVNRISCV64Back
noncomputable section
namespace Quic.SendVN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.SendVN.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}

variable {xs ys : List UInt8} {lhs rhs : Nat}

theorem packetSet (pos : At p base s (set t next k v) pc)
    (h : Packet p s t i xs) (ok : tempReg k) :
    Packet p s (set t next k v) i xs :=
  ⟨heldSet pos h.held ok,h.slot,h.reserved,h.filled⟩

theorem Packet.append (h : Packet p s t i xs) (held : Held p s u False)
    (hi : i+j ≤ packetSize (data p s).d (data p s).s)
    (change : Changed (stackFree s) (offset (data p s).slot (64 + i)) j (view p t).byteAt (view p u).byteAt)
    (bytes : collect (view p u).byteAt (offset (data p s).slot (64 + i)) j = ys) :
    Packet p s u (i+j) (xs ++ ys) :=
  ⟨held,h.slot,h.reserved.update h.slot (by omega) (by unfold Layout.bodyEnd;omega) change,
    h.filled.append h.slot hi change bytes⟩

theorem Packet.copied (h : Packet p s t i xs)
    (g : Copied p base src s t u pc off len) (eq : off = 64 + i)
    (hi : i+len ≤ packetSize (data p s).d (data p s).s) :
    Packet p s u (i+len) (xs ++ collect (view p s).byteAt src len) := by
  subst off
  exact h.append ⟨g.held.sp,g.held.header,g.held.size,g.held.dst,g.held.node,fun z => z.elim,g.held.slots⟩
    hi g.changed g.bytes

theorem Packet.byte (h : Packet p s t i xs) (pos : At p base s t pc) (e : Entry p base s perm)
    (ptr : HasWord t lhs x) (val : HasWord t rhs y) (kl : ReadableReg lhs) (kr : ReadableReg rhs)
    (imm : BitVec 12) (site : Certified pc 4 (.STORE (imm,rx rhs,rx lhs,1)))
    (addr : x + sign_extend (m:=64) imm = offset (data p s).slot (64 + i))
    (hi : i+1 ≤ packetSize (data p s).d (data p s).s)
    (byte : UInt8) (octet : UInt8.ofBitVec (y.setWidth 8) = byte) :
    let u := store p t (offset base (pc+4)) (offset (data p s).slot (64 + i)) 1 (y.setWidth (8 * 1))
    Path base t [observe (offset base pc) pc t] u ∧ At p base s u (pc+4) ∧
    Packet p s u (i+1) (xs ++ [byte]) := by
  have bound : 64+packetSize (data p s).d (data p s).s ≤ (data p s).size := h.slot.length
  have lim : 64 + i+1 ≤ (data p s).size := by omega
  have ok := queueWrite h.slot lim (.inl rfl) (by omega)
  obtain ⟨path,next⟩ := pos.store1 e ptr val kl kr imm site addr ok (by omega)
  obtain ⟨held,change⟩ := heldWrite next h.held e h.slot lim ok
  refine ⟨path,next,h.append held hi change ?_⟩
  rw [first,storedByte,octet];rfl

theorem lowByte (n : Nat) : UInt8.ofBitVec ((BitVec.ofNat 64 n).setWidth 8) = UInt8.ofNat n := by
  apply UInt8.toBitVec_inj.mp
  simp
  rfl

theorem nonceBit (x : BitVec 8) :
    UInt8.ofBitVec ((x.zeroExtend 64 ||| sign_extend (m:=64) (128 : BitVec 12)).setWidth 8) =
      UInt8.ofBitVec x ||| 128 := by
  apply UInt8.toBitVec_inj.mp
  change ((x.zeroExtend 64 ||| 128#64).setWidth 8) = x ||| 128#8
  simp [BitVec.setWidth_or]

end Quic.SendVN.RISCV64
