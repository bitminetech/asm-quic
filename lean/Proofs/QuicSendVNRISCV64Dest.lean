import Proofs.QuicSendVNRISCV64Source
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

def destLog (base sp : Address) (l : Layout) (ptr : Pointers) :=
  [touch base 302 false (ptr.header+8) 8,touch base 306 true (cursor l (70+l.s)) 1,
    quiet base 310,touch base 312 false ptr.header 8] ++ copyLog base sp l l.dcid 316 (71+l.s) l.d

theorem destination (e : Entry p base s perm) (pos : At p base s t 302)
    (h : Packet p s t (6+(data p s).s) (withSource (data p s) (view p s).byteAt (nonce p s)))
    (dst : HasWord t 10 (cursor (data p s) (70+(data p s).s))) :
    ∃ u, Path base t (destLog base (stack s) (data p s) (pointers s)) u ∧
      At p base s u 386 ∧ Packet p s u (7+(data p s).s+(data p s).d)
        (withIDs (data p s) (view p s).byteAt (nonce p s)) ∧
      HasWord u 10 (cursor (data p s) (71+(data p s).s+(data p s).d)) := by
  obtain ⟨p302,a306⟩ := pos.load8 e h.held.header (.inr (valid 18 (by decide))) 12 (valid 12 (by decide))
    8 site302 (show (pointers s).header + sign_extend (m:=64) (8 : BitVec 12) =
      offset (pointers s).header 8 from rfl) (headerRead e (by decide) (by decide))
      (alignedOffset _ e.geometry.headerAlign _ (by decide))
  have size : mappedBytes (view p t) (offset (pointers s).header 8) 8 =
      BitVec.ofNat 64 (data p s).d := (pos.read e e.geometry.header (by decide)).trans (fromNat _)
  rw [size] at p302 a306
  have f := packetSet a306 h (by decide)
  have d := carried a306 dst (by decide)
  have count := written a306 (by decide)
  obtain ⟨p306,a310,g⟩ := f.byte a306 e d count (.inr (valid 10 (by decide)))
    (.inr (valid 12 (by decide))) 0 site306
    (by rw [show sign_extend (m:=64) (0 : BitVec 12) = 0 from rfl];simp [cursor,← Nat.add_assoc])
    (by unfold packetSize;omega) _ (lowByte _)
  rw [show 6+(data p s).s+1 = 7+(data p s).s by omega] at g
  obtain ⟨p310,a312⟩ := a310.addi e d.stored (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 1 site310
  have adv : cursor (data p s) (70+(data p s).s) + sign_extend (m:=64) (1 : BitVec 12) =
      cursor (data p s) (71+(data p s).s) := by
    exact (addOffset (data p s).slot (70+(data p s).s) 1).trans (congrArg (offset (data p s).slot) (by omega))
  rw [adv] at p310 a312
  have j := packetSet a312 g (by decide)
  obtain ⟨p312,a316⟩ := a312.load8 e j.held.header (.inr (valid 18 (by decide))) 11 (valid 11 (by decide))
    0 site312 (show (pointers s).header + sign_extend (m:=64) (0 : BitVec 12) =
      offset (pointers s).header 0 from rfl) (headerRead e (by decide) (by decide))
      (alignedOffset _ e.geometry.headerAlign _ (by decide))
  rw [a312.read e e.geometry.header (by decide),show offset (pointers s).header 0 = (pointers s).header by
    simp [offset]] at p312 a316
  have packet := packetSet a316 j (by decide)
  have args : CopyArgs p base (data p s).dcid s _ 316 (71+(data p s).s) (data p s).d :=
    ⟨a316,packet.held.late (by omega),carried a316 (written a312 (by decide)) (by decide),
      written a316 (by decide),carried a316 (carried a312 count.stored (by decide)) (by decide)⟩
  obtain ⟨u,log,c⟩ := copy e (.inr (.inr rfl)) (dstSpan e h.slot) args
  rw [obs302 base h.held.header] at p302
  rw [obs306 base d] at p306
  rw [obs312 base j.held.header] at p312
  exact ⟨u,(p302.trans (p306.trans (p310.trans p312))).trans log,c.pos,
    packet.copied c (by omega) (by unfold packetSize;omega),c.last⟩

#print axioms destination
end Quic.SendVN.RISCV64
