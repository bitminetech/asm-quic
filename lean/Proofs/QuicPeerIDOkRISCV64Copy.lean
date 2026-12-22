import Proofs.QuicPeerIDOkRISCV64Resume
import Proofs.QuicPeerIDOkRISCV64SetupShort
import Proofs.QuicPeerIDOkRISCV64SetupLong


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def copyLog (p : Placement) (base : Address) (s : RAMMachine) :=
  pre base s ++ if size p s ≤ 42 then
    shortLog base s ++ (setupLog base s 48 ++ callLog p base s 70 272 76)
  else longLog base s ++ (setupLog base s 144 ++ callLog p base s 166 136 172)

theorem copy (e : Entry p base s perm) :
    ∃ u, Path base s (copyLog p base s) u ∧
      (if size p s ≤ 42 then Copied p base s u 126 272 else Copied p base s u 222 136) := by
  obtain ⟨v,q,h⟩ := choose e
  have f : Fixed p base s v (if 42 < size p s then 132 else 40) :=
    ⟨h.pos,h.sp,h.bp,h.len,h.init,h.slots⟩
  unfold copyLog
  by_cases small : size p s ≤ 42
  · rw [if_neg (by omega : ¬ 42 < size p s)] at f
    obtain ⟨w,r,g,hdr⟩ := shortHeader e f
    obtain ⟨x,l,j⟩ := setupShort e g
    obtain ⟨u,a,b⟩ := copied e j hdr (by decide) (by decide) (by omega)
    simp only [if_pos small]
    exact ⟨u,q.trans (r.trans (l.trans a)),b⟩
  · rw [if_pos (by omega : 42 < size p s)] at f
    obtain ⟨w,r,g,hdr⟩ := longHeader e f
    obtain ⟨x,l,j⟩ := setupLong e g
    have := e.hostBound
    obtain ⟨u,a,b⟩ := copied e j hdr (by decide) (by decide) (by omega)
    simp only [if_neg small]
    exact ⟨u,q.trans (r.trans (l.trans a)),b⟩

structure Ready (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  fixed : Fixed p base s t 242
  count : HasWord t 20 (BitVec.ofNat 64 (idSize (size p s)))
  bytes : collect (view p t).byteAt (cursor s 270) (idSize (size p s)) =
    peerID (collect (view p s).byteAt (host s) (size p s))

theorem identity (e : Entry p base s perm) (h : Copied p base s t 126 272) (small : size p s ≤ 42) :
    ∃ u, Path base t [quiet base 126,quiet base 130] u ∧ Ready p base s u := by
  obtain ⟨a,q⟩ := h.fixed.pos.addi e h.fixed.len (.inr (valid 19 (by decide))) 20 (valid 20 (by decide)) 2 site126
  have g := h.fixed.temp q (by decide) (by decide) (by decide)
  obtain ⟨b,r⟩ := q.go (dest:=242) e 112 site130 (by rw [offset,BitVec.add_assoc];rfl) (by decide)
  refine ⟨_,a.trans b,⟨r,g.sp.jump,g.bp.jump,g.len.jump,?_,g.slots⟩,?_,?_⟩
  · repeat apply Native.initialized_put
    exact h.fixed.init
  · rw [idSize,if_pos small,BitVec.ofNat_add]
    exact (written q (by decide)).jump
  · have hdr := h.hdr
    rw [Header,if_pos rfl] at hdr
    change collect (view p t).byteAt _ _ = _
    have length : (collect (view p s).byteAt (host s) (size p s)).length = size p s := by simp [collect]
    rw [idSize,if_pos small,prefixed,peerID,length,if_pos small,hdr.1,
      show cursor s 270 + 1 = cursor s 271 from addOffset _ 270 1,
      show cursor s 270 + 2 = cursor s 272 from addOffset _ 270 2,hdr.2,h.bytes]
    have byte : UInt8.ofBitVec ((BitVec.ofNat 64 (size p s)).setWidth 8) = UInt8.ofNat (size p s) := by
      apply UInt8.toBitVec_inj.mp
      change (BitVec.ofNat 64 (size p s)).setWidth 8 = BitVec.ofNat 8 (size p s)
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega
    rw [byte];rfl

end Quic.PeerIDOk.RISCV64
