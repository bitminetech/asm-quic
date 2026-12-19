import Proofs.QuicAckFrameCopy

namespace Quic.AckFrame.Registered
open Quic.Baseline Quic.HeapAlloc EthLib.Networking.Quic
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)

variable {b : Buffers} {p : Profile} {off : Nat} {x : Input}

theorem Geometry.isSpilled (g : Geometry p b) (fit : off+8 ≤ frame p)
    (sep : off+8 ≤ workOffset p ∨ workOffset p + 40 ≤ off) :
    Spilled p b (b.fp p + BitVec.ofNat 64 off) := by
  refine ⟨inside_offset g.frameValid fit (by decide),?_⟩
  rw [g.work_nat,offset_nat g.frameValid fit (by decide)]
  dsimp only
  omega

def rangeAt (b : Buffers) (i : Nat) : Address := b.space + BitVec.ofNat 64 (80+16*i)

theorem range_next (b : Buffers) (i : Nat) : rangeAt b i + 16 = rangeAt b (i+1) := by
  have h : 80+16*(i+1) = 80+16*i+16 := by omega
  rw [rangeAt,rangeAt,h,BitVec.ofNat_add _ 16,BitVec.add_assoc]
  rfl

theorem range_high (b : Buffers) (i : Nat) :
    rangeAt b i + 8 = b.space + BitVec.ofNat 64 (88+16*i) := by
  rw [rangeAt,BitVec.add_assoc,show (8 : Address) = BitVec.ofNat 64 8 by rfl,← BitVec.ofNat_add]
  rw [show 80+16*i+8 = 88+16*i by omega]

def available (x : Input) := (room x - 32)/16

theorem selected_count (x : Input) : (selected x).length = min (available x) x.rest.length :=
  List.length_take

theorem countNumber (h : Valid x) : number (countField h) = BitVec.ofNat 64 (selected x).length := by
  change BitVec.ofNat 64 (additional x.first.low (selected x)).length = _
  rw [additional_length]

theorem subNat {n k : Nat} (ok : k ≤ n) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 k = BitVec.ofNat 64 (n-k) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel ok)
  rw [BitVec.ofNat_add] at eq
  exact (congrArg (· - BitVec.ofNat 64 k) eq).symm.trans (BitVec.add_sub_cancel _ _)

theorem shrNat {n : Nat} (ok : n < 2^64) (k : Nat) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n/2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ok,
    Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ok)]

theorem roomValue (h : Valid x) :
    (1184 : Address) - BitVec.ofNat 64 x.start = BitVec.ofNat 64 (room x) := subNat h.offset

theorem availableValue (h : 40 ≤ room x) :
    (BitVec.ofNat 64 (room x) - 32) >>> 4 = BitVec.ofNat 64 (available x) := by
  change (BitVec.ofNat 64 (room x) - BitVec.ofNat 64 32) >>> 4 = _
  rw [subNat (by omega),shrNat (by unfold room;omega)]
  rfl

theorem roomNat (x : Input) : (BitVec.ofNat 64 (room x)).toNat = room x :=
  Nat.mod_eq_of_lt (by unfold room;omega)

theorem availableNat (x : Input) : (BitVec.ofNat 64 (available x)).toNat = available x :=
  Nat.mod_eq_of_lt (by unfold available room;omega)

theorem restNat (h : Valid x) : (BitVec.ofNat 64 x.rest.length).toNat = x.rest.length :=
  Nat.mod_eq_of_lt (by have := h.count;omega)

end Quic.AckFrame.Registered
