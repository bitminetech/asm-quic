import Proofs.QuicStreamFrameRecovery

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes Write readLE)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt written subvalid)
open Quic.StreamDropRx (readLE_agree readLE_succ read_write_eq)
open Quic.StreamRead (address)

structure Stored (m t : Bytes) (v : Address) (n value : Nat) : Prop where
  data : readLE t v.toNat n = value
  kept : ∀ a : Address, a.toNat < v.toNat ∨ v.toNat+n ≤ a.toNat → t a.toNat = m a.toNat

variable {m t u : Bytes} {v : Address} {n k x y : Nat}

theorem Stored.ofWrite (store : t = (Write.mk v.toNat n x).apply m)
    (bound : x < 256^n) : Stored m t v n x := by
  subst t
  constructor
  · exact (read_write_eq m ⟨v.toNat,n,x⟩).trans (Nat.mod_eq_of_lt bound)
  · intro a away
    change (if v.toNat ≤ a.toNat ∧ a.toNat < v.toNat+n then _ else _) = _
    rw [if_neg (by omega)]

theorem ByteWrite.stored {b : UInt8} (h : ByteWrite m t v b) : Stored m t v 1 b.toNat := by
  refine ⟨?_,h.single.kept⟩
  rw [readLE_succ,h,if_pos rfl]
  simp [readLE,EthLib.Base.ByteOrder.ofLE]

theorem readLE_split (m : Bytes) (base n k : Nat) :
    readLE m base (n+k) = readLE m base n + 256^n * readLE m (base+n) k := by
  induction n generalizing base with
  | zero => rw [Nat.zero_add,Nat.add_zero,Nat.pow_zero,Nat.one_mul,show readLE m base 0 = 0 from rfl,Nat.zero_add]
  | succ n ih =>
    rw [Nat.succ_add,readLE_succ,ih,readLE_succ m base n, Nat.pow_succ,
      show base+1+n = base+n.succ by omega, Nat.mul_add, Nat.add_assoc,
      Nat.mul_comm (256^n) 256,Nat.mul_assoc]

theorem Stored.append (first : Stored m t v n x) (second : Stored t u (address v n) k y)
    (valid : v.toNat+(n+k) ≤ 2^64) (pos : 0 < k) :
    Stored m u v (n+k) (x+256^n*y) := by
  have base : (address v n).toNat = v.toNat+n := by
    rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  have same : readLE u v.toNat n = readLE t v.toNat n := by
    apply readLE_agree
    intro i hi
    have addr : (address v i).toNat = v.toNat+i := by
      rw [address,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    rw [← addr]
    exact second.kept _ (.inl (by omega))
  constructor
  · rw [readLE_split,same,first.data,← base,second.data]
  · intro a away
    exact (second.kept a (by omega)).trans (first.kept a (by omega))

theorem Stored.asWord {w : Address} (h : Stored m t v 8 w.toNat) :
    wordAt t v = w := by
  rw [wordAt,h.data,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Stored.changeValue (h : Stored m t v n x) (eq : x = y) : Stored m t v n y := eq ▸ h

private theorem appendNat {a b : Nat} (hi : BitVec a) (lo : BitVec b) :
    (hi ++ lo).toNat = hi.toNat * 2^b + lo.toNat := by
  rw [BitVec.toNat_append,← Nat.shiftLeft_add_eq_or_of_lt lo.isLt,Nat.shiftLeft_eq]

theorem storeHeader {s r : Bytes} (ref : AddRef.FrameRef) (valid : v.toNat+8 ≤ 2^64)
    (kind : Stored m s v 1 ref.kind.toNat)
    (flags : Stored s r (v+1) 1 ref.flags.toNat)
    (gen : Stored r t (v+2) 2 ref.generation.toNat)
    (slot : Stored t u (v+4) 4 ref.value.toNat) :
    Stored m u v 8 ref.header.toNat := by
  have lo := kind.append flags (by omega) (by decide)
  have mid := lo.append gen (by omega) (by decide)
  apply (mid.append slot valid (by decide)).changeValue
  unfold AddRef.FrameRef.header
  erw [appendNat,appendNat,appendNat]
  simp only [Nat.reduceAdd,Nat.reducePow]
  omega

theorem recoverWords (ref : AddRef.FrameRef) :
    (⟨ref.header.extractLsb' 0 8,ref.header.extractLsb' 8 8,ref.header.extractLsb' 16 16,
      ref.header.extractLsb' 32 32,ref.offsetLength⟩ : AddRef.FrameRef) = ref := by
  rcases ref with ⟨k,f,g,v,o⟩
  simp only [AddRef.FrameRef.header,AddRef.FrameRef.mk.injEq]
  refine ⟨BitVec.extractLsb'_append_eq_right,?_,?_,?_,trivial⟩
  · erw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · erw [BitVec.extractLsb'_append_eq_of_le (by decide),BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_right
  · erw [BitVec.extractLsb'_append_eq_of_le (by decide),BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_append_eq_left

end Quic.StreamFrame.Registered
