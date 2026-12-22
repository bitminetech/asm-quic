import Proofs.QuicSendVNRISCV64Lead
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

def sourceLog (base sp : Address) (l : Layout) (ptr : Pointers) :=
  [touch base 216 false (ptr.header+24) 8,touch base 220 true (l.slot+64+5) 1,
    quiet base 224,touch base 228 false (ptr.header+16) 8] ++ copyLog base sp l l.scid 232 70 l.s

theorem fromNat (a : Address) : a = BitVec.ofNat 64 a.toNat := by simp

theorem Held.late (h : Held p s t False) (ne : off ≠ 24) : Held p s t (off = 24) :=
  ⟨h.sp,h.header,h.size,h.dst,h.node,fun eq => (ne eq).elim,h.slots⟩

theorem source (e : Entry p base s perm) (pos : At p base s t 216)
    (h : Packet p s t 5 [nonce p s ||| 128,0,0,0,0])
    (dst : HasWord t 22 ((data p s).slot+64)) :
    ∃ u, Path base t (sourceLog base (stack s) (data p s) (pointers s)) u ∧
      At p base s u 302 ∧ Packet p s u (6+(data p s).s)
        (withSource (data p s) (view p s).byteAt (nonce p s)) ∧
      HasWord u 10 (cursor (data p s) (70+(data p s).s)) := by
  obtain ⟨p216,a220⟩ := pos.load8 e h.held.header (.inr (valid 18 (by decide))) 12 (valid 12 (by decide))
    24 site216 (show (pointers s).header + sign_extend (m:=64) (24 : BitVec 12) =
      offset (pointers s).header 24 from rfl) (headerRead e (by decide) (by decide))
      (alignedOffset _ e.geometry.headerAlign _ (by decide))
  have size : mappedBytes (view p t) (offset (pointers s).header 24) 8 =
      BitVec.ofNat 64 (data p s).s := (pos.read e e.geometry.header (by decide)).trans (fromNat _)
  rw [size] at p216 a220
  have f := packetSet a220 h (by decide)
  have d := carried a220 dst (by decide)
  have count := written a220 (by decide)
  obtain ⟨p220,a224,g⟩ := f.byte a220 e d count (.inr (valid 22 (by decide)))
    (.inr (valid 12 (by decide))) 5 site220 (by rw [BitVec.add_assoc];rfl)
    (by unfold packetSize;omega) _ (lowByte _)
  obtain ⟨p224,a228⟩ := a224.addi e d.stored (.inr (valid 22 (by decide))) 10 (valid 10 (by decide)) 6 site224
  rw [show (data p s).slot+64 + sign_extend (m:=64) (6 : BitVec 12) = cursor (data p s) 70 by
    rw [BitVec.add_assoc];rfl] at p224 a228
  have j := packetSet a228 g (by decide)
  obtain ⟨p228,a232⟩ := a228.load8 e j.held.header (.inr (valid 18 (by decide))) 11 (valid 11 (by decide))
    16 site228 (show (pointers s).header + sign_extend (m:=64) (16 : BitVec 12) =
      offset (pointers s).header 16 from rfl) (headerRead e (by decide) (by decide))
      (alignedOffset _ e.geometry.headerAlign _ (by decide))
  rw [a228.read e e.geometry.header (by decide)] at p228 a232
  have packet := packetSet a232 j (by decide)
  have args : CopyArgs p base (data p s).scid s _ 232 70 (data p s).s :=
    ⟨a232,packet.held.late (by decide),carried a232 (written a228 (by decide)) (by decide),
      written a232 (by decide),carried a232 (carried a228 count.stored (by decide)) (by decide)⟩
  obtain ⟨u,log,c⟩ := copy e (.inr (.inl rfl)) (srcSpan e h.slot) args
  rw [obs216 base h.held.header] at p216
  rw [obs220 base d] at p220
  rw [obs228 base j.held.header] at p228
  exact ⟨u,(p216.trans (p220.trans (p224.trans p228))).trans log,c.pos,
    packet.copied c rfl (by unfold packetSize;omega),c.last⟩

#print axioms source
end Quic.SendVN.RISCV64
