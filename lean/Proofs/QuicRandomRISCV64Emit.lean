import Proofs.QuicRandomRISCV64Resume


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len : Nat} {next v x y : Address}

theorem offset_ne {a : Address} (hi : i < 2^64) (hj : j < 2^64) (ne : i ≠ j) :
    offset a i ≠ offset a j := by
  intro eq
  have h := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at h
  exact ne h

theorem digestSlot (s : RAMMachine) (i : Nat) :
    offset (digestPtr s) i = offset (stack s) (176 + i) := plus _ 176 i

theorem Keep.slotWrite (e : Entry p base s perm) (h : Keep p s z t off 0)
    (bound : off ≤ size s) (hi : 26 ≤ i) (lt : i < 28) :
    Keep p s z (store p t next (slot s i) 8 v) off 0 := by
  refine ⟨Slots.save e h.slots (by omega) lt,?_,?_,?_,by intro j hj;omega⟩
  · refine Eq.trans ?_ h.count
    apply mapped_agrees
    intro j hj
    apply outside e (slotGrant s lt)
    intro l hl eq
    change offset (counter s) j = _ at eq
    apply (e.counterSep _ hj).1
    rw [eq]
    exact slotOwn p s lt hl
  · refine Eq.trans ?_ h.digest
    apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.mp hj
    apply congrArg UInt8.ofBitVec
    apply outside e (slotGrant s lt)
    intro l hl
    rw [digestSlot,slot,plus]
    exact offset_ne (by omega) (by omega) (by omega)
  · intro j hj
    refine Eq.trans ?_ (h.prefixKept _ hj)
    apply outside e (slotGrant s lt)
    intro l hl eq
    apply (e.dstSep j (by omega)).1
    change cursor s j = _ at eq
    change outer p s (p.physical (cursor s j)).toNat
    rw [eq]
    exact slotOwn p s lt hl

theorem Live.putSlot (h : Live p base s z t pc off m 0) (e : Entry p base s perm)
    (pos : At p base s (store p t next (slot s i) 8 v) pc2)
    (bound : off ≤ size s) (hi : 26 ≤ i) (lt : i < 28) :
    Live p base s z (store p t next (slot s i) 8 v) pc2 off m 0 :=
  ⟨pos,h.sp.stored,h.bp.stored,h.rem.stored,initializedStore h.init,h.keep.slotWrite e bound hi lt⟩

variable {d : BitVec (8*len)}

theorem dstGrant (s : RAMMachine) (width : len = 1 ∨ len = 8)
    (fit : i + len ≤ size s) (align : (cursor s i).toNat % len = 0) :
    writeAt s (cursor s i) len := .inr (.inr ⟨width,i,fit,rfl,align⟩)

theorem Keep.emit (h : Keep p s z t off k) (e : Entry p base s perm)
    (fit : off+k+len ≤ size s) (room : k+len ≤ 32)
    (ok : writeAt s (cursor s (off+k)) len)
    (bytes : ∀ j < len, (view p (store p t next (cursor s (off+k)) len d)).byteAt
      (offset (cursor s (off+k)) j) = (view p t).byteAt (offset (offset (digestPtr s) k) j)) :
    Keep p s z (store p t next (cursor s (off+k)) len d) off (k+len) := by
  let u := store p t next (cursor s (off+k)) len d
  have ownsDst (j : Nat) (hj : j < len) :
      owns p (dst s) (size s) (p.physical (offset (cursor s (off+k)) j)).toNat :=
    ⟨off+k+j,by omega,by rw [cursor,plus];rfl⟩
  have unchanged (a : Address) (sep : ¬owns p (dst s) (size s) (p.physical a).toNat) :
      (view p u).byteAt a = (view p t).byteAt a := by
    apply outside e ok
    intro j hj eq
    apply sep
    rw [eq]
    exact ownsDst _ hj
  have earlier (i : Nat) (hi : i < off+k) :
      (view p u).byteAt (cursor s i) = (view p t).byteAt (cursor s i) := by
    have bound : size s < 2^64 := BitVec.isLt _
    apply outside e ok
    intro j hj
    rw [cursor,cursor,plus]
    exact offset_ne (by omega) (by omega) (by omega)
  have digest (i : Nat) (hi : i < 32) :
      (view p u).byteAt (offset (digestPtr s) i) = (view p t).byteAt (offset (digestPtr s) i) := by
    apply outside e ok
    intro j hj eq
    apply (e.dstSep (off+k+j) (by omega)).2.1
    right
    refine ⟨i,hi,?_⟩
    change (p.physical (offset (digestPtr s) i)).toNat = _
    rw [eq,cursor,plus]
  refine ⟨?_,?_,?_,fun i hi => (earlier i (by omega)).trans (h.prefixKept _ hi),?_⟩
  · intro i hi
    refine Eq.trans ?_ (h.slots _ hi)
    apply mapped_agrees
    intro j hj
    apply outside e ok
    intro l hl eq
    apply (e.dstSep (off+k+l) (by omega)).1
    have own := slotOwn p s (i:=i) (by omega) hj
    change offset (slot s i) j = _ at eq
    rw [eq,cursor,plus] at own
    exact own
  · refine Eq.trans ?_ h.count
    apply mapped_agrees
    intro j hj
    exact unchanged _ (e.counterSep _ hj).2.2
  · refine Eq.trans ?_ h.digest
    apply List.map_congr_left
    intro i hi
    exact congrArg UInt8.ofBitVec (digest _ (List.mem_range.mp hi))
  · intro i hi
    refine Eq.trans ?_ (digest i (by omega)).symm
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

end Quic.Random.RISCV64
