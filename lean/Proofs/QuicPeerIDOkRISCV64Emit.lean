import Proofs.QuicPeerIDOkRISCV64Live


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

theorem offset_ne {a : Address} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    offset a i ≠ offset a j := by
  intro eq
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
  exact ne h

variable {d : BitVec (8*len)}

theorem dstGrant (e : Entry p base s perm) (width : len = 1 ∨ len = 8)
    (fit : i + len ≤ 320) (align : (cursor s i).toNat % len = 0) :
    writeAt s (cursor s i) len := by
  rcases width with rfl|rfl
  · exact .inr ⟨rfl,i,by omega,rfl⟩
  have := stackNat e
  have := e.spAligned
  have := e.lower
  rw [cursor,offset,offset_nat _ _ (by omega)] at align
  exact .inl ⟨rfl,i/8,by omega,by rw [show 8*(i/8) = i by omega];rfl⟩

theorem Keep.emit (h : Keep p s z t off k) (e : Entry p base s perm)
    (fit : off+k+len ≤ 320) (room : k+len ≤ 128)
    (ok : writeAt s (cursor s (off+k)) len)
    (bytes : ∀ j < len, (view p (store p t next (cursor s (off+k)) len d)).byteAt
      (offset (cursor s (off+k)) j) = (view p t).byteAt (offset (offset (host s) k) j)) :
    Keep p s z (store p t next (cursor s (off+k)) len d) off (k+len) := by
  let u := store p t next (cursor s (off+k)) len d
  have earlier (i : Nat) (hi : i < off+k) :
      (view p u).byteAt (cursor s i) = (view p t).byteAt (cursor s i) := by
    apply outside e ok
    intro j hj
    rw [cursor,cursor,plus]
    exact offset_ne (by omega) (by omega) (by omega)
  have sameHost (i : Nat) (hi : i < 128) :
      (view p u).byteAt (offset (host s) i) = (view p t).byteAt (offset (host s) i) := by
    apply outside e ok
    intro j hj eq
    rw [hostAt,cursor,plus] at eq
    apply e.tlsSep (320 + i) (by omega)
    rw [eq]
    exact .inl ⟨off+k+j,by omega,rfl⟩
  refine ⟨?_,h.lower,fun i hi => (earlier i (by omega)).trans (h.prefixKept _ hi),?_⟩
  · intro i hi
    refine Eq.trans ?_ (h.slots _ hi)
    apply mapped_agrees
    intro j hj
    have := h.lower
    rw [slot,addOffset]
    exact earlier _ (by omega)
  · intro i hi
    refine Eq.trans ?_ (sameHost i (by omega)).symm
    by_cases small : i < k
    · exact (earlier _ (by omega)).trans (h.filled _ small)
    have hit := bytes (i-k) (by omega)
    rw [cursor,plus,plus,show off+k+(i-k) = off + i by omega,show k+(i-k) = i by omega] at hit
    exact hit

theorem Live.emit (h : Live p base s z t pc off m k)
    (pos : At p base s (store p t next a len d) pc2)
    (keep : Keep p s z (store p t next a len d) off (k+len)) :
    Live p base s z (store p t next a len d) pc2 off m (k+len) := by
  refine ⟨pos,h.sp.stored,h.bp.stored,h.rem.stored,?_,keep⟩
  apply Native.initialized_put
  intro r hr hn hs
  rw [patch_regs]
  exact Native.initialized_put h.init .nextPC next r hr hn hs

end Quic.PeerIDOk.RISCV64
