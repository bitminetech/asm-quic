import Proofs.QuicAckFrameWork
import Proofs.QuicVputReference

namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem subinside wordAt)

def number (v : Varint) := BitVec.ofNat 64 v.val

theorem numberNat (v : Varint) : (number v).toNat = v.val := by
  have := v.isLt
  rw [number,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem put_success {u cap : Address} {v : Varint} (h : u = number v)
    (hc : cap = 8) (lt : u.toNat < 2^62) :
    Vput.result (UInt64.ofBitVec u) (UInt64.ofBitVec cap) lt = .ok (Varint.encodeList v) := by
  have bound : Vlen.width (UInt64.ofBitVec u) lt ≤ 8 := by
    rw [Vlen.width_cases]
    repeat first | decide | split
  have eq : (⟨(UInt64.ofBitVec u).toNat,lt⟩ : Varint) = v := by
    apply Fin.ext
    change u.toNat = v.val
    rw [h,numberNat]
  have enough : (UInt64.ofBitVec cap).toNat = 8 := by rw [hc];rfl
  rw [Vput.result,if_neg (by omega),Vput.encode,eq]

structure Staged (p : Profile) (b : Buffers) (m : Bytes) (v : Varint) : Prop where
  value : wordAt m (b.work p) = number v
  available : wordAt m (b.cap p) = 8

variable {p : Profile} {b : Buffers} {l : Load p} {d : Calls p}

theorem Bound.resume (h : Bound l d b) (g : Geometry p b) (k : Fin 6) :
    (b.code p).Contains (continuation (d k)) ∧
    (continuation (d k)).toNat = b.entry.toNat + putOffset p k + p.callLength := by
  obtain ⟨_,_,len,ok⟩ := putFacts p k
  unfold partOf at ok
  obtain ⟨_,fit,_⟩ := of_decide_eq_true ok
  change putOffset p k + (putBlock p k).2.length ≤ _ at fit
  rw [len,Vput.Registered.callExtent] at fit
  have pos : 0 < Vput.Registered.continuationLength p := by cases p <;> decide
  have lt : putOffset p k + p.callLength + 1 ≤ (fetchImage p).length := by omega
  rw [continuation,h.call k,BitVec.add_assoc,← BitVec.ofNat_add]
  have eq : (b.entry + BitVec.ofNat 64 (putOffset p k + p.callLength)).toNat =
      b.entry.toNat + (putOffset p k + p.callLength) :=
    offset_nat g.code (w := 1) lt (by decide)
  refine ⟨?_,eq.trans (Nat.add_assoc _ _ _).symm⟩
  simp only [Region.Contains,Buffers.code,eq]
  omega

theorem addrDistinct {v u : Address} {n m : Nat} (a : (Region.mk v n).Valid)
    (b : (Region.mk u m).Valid) (dis : (Region.mk v n).Disjoint ⟨u,m⟩)
    (i j : Nat) (hi : i < n) (hj : j < m) :
    v + BitVec.ofNat 64 i ≠ u + BitVec.ofNat 64 j := by
  intro eq
  have h := inside_offset a (d := i) (w := 1) hi (by decide)
  have f := inside_offset b (d := j) (w := 1) hj (by decide)
  rw [eq] at h
  exact dis (u + BitVec.ofNat 64 j) (submem h (by simp [Region.Contains])) (submem f (by simp [Region.Contains]))

end Quic.AckFrame.Registered
