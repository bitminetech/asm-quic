import Proofs.QuicAppFramesClear
import Proofs.QuicAppFramesWire

namespace Quic.AppFrames.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt written subvalid)
open Quic.StreamRead (address)
open Quic.StreamFrame.Registered (Placed address_add)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamDropRx (readLE_succ readLE_bound)

variable {p : Profile} {b : Buffers} {n : Nat} {m t : Bytes} {v w : Address}

def echoBytes (w : Address) :=
  List.ofFn (fun i : Fin 8 => UInt8.ofBitVec (AddRef.littleEndianByte w i.val))

@[simp] theorem echoLength (w : Address) : (echoBytes w).length = 8 := by simp [echoBytes]

theorem echoGet (w : Address) (i : Nat) (hi : i < (echoBytes w).length) :
    (echoBytes w)[i] = UInt8.ofBitVec (AddRef.littleEndianByte w i) := by
  simp only [echoBytes,List.getElem_ofFn]

theorem Geometry.echoRead (g : Geometry p b) : inside b.state (b.connection+2376) 8 :=
  g.connectionRead (i := 2376) (by decide)

theorem Geometry.echoWrite (g : Geometry p b) (fit : n+8 ≤ b.q.room) :
    writes p b (b.atByte n) 8 := by
  refine .inr (.inr (.inl ?_))
  change inside b.wire (address (address b.output b.q.skip) n) 8
  rw [address_add]
  exact inside_offset g.wire (d := b.q.skip+n)
    (by change _ ≤ b.q.skip + b.q.room;omega) (by decide)

theorem echoStore (valid : v.toNat+8 ≤ 2^64) (store : t = written m v w) :
    Placed m t v (echoBytes w) := by
  subst t
  constructor
  · intro i hi
    rw [echoGet]
    rw [echoLength] at hi
    have addr : (address v i).toNat = v.toNat+i :=
      offset_nat (r := ⟨v,8⟩) valid (d := i) (w := 1) (by change i+1 ≤ 8;omega) (by decide)
    rw [addr,written,Quic.HeapAlloc.Write.apply,if_pos (by
      change v.toNat ≤ v.toNat+i ∧ v.toNat+i < v.toNat+8;omega)]
    change (EthLib.Base.ByteOrder.toLE 8 w.toNat).getD (v.toNat+i-v.toNat) 0 = _
    rw [Nat.add_sub_cancel_left]
    apply UInt8.toNat_inj.mp
    simp [EthLib.Base.ByteOrder.toLE,Vector.getD,hi,AddRef.littleEndianByte,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  · intro x away
    rw [echoLength] at away
    rw [written,Quic.HeapAlloc.Write.apply,if_neg (by
      change ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8);omega)]

private theorem readPart (m : Bytes) (a k i : Nat) (hi : i < k) :
    readLE m a k / 256^i % 256 = (m (a+i)).toNat := by
  induction i generalizing a k with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [readLE_succ,Nat.pow_zero,Nat.div_one]
      change _ = (m a).toNat
      have := (m a).toNat_lt
      omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [readLE_succ,Nat.pow_succ',← Nat.div_div_eq_div_mul]
      have := (m a).toNat_lt
      rw [show ((m a).toNat + 256 * readLE m (a+1) k) / 256 = readLE m (a+1) k by omega,
        ih _ _ (by omega),show a+1+i = a+i.succ by omega]

theorem echoLoad (valid : v.toNat+8 ≤ 2^64) (word : wordAt m v = w)
    (i : Nat) (hi : i < 8) :
    m (address v i).toNat = UInt8.ofBitVec (AddRef.littleEndianByte w i) := by
  have addr : (address v i).toNat = v.toNat+i :=
    offset_nat (r := ⟨v,8⟩) valid (d := i) (w := 1) (by change i+1 ≤ 8;omega) (by decide)
  have bd : readLE m v.toNat 8 < 2^64 := readLE_bound _ _ _
  apply UInt8.toNat_inj.mp
  rw [addr,← word,← readPart m _ _ i hi]
  simp [wordAt,AddRef.littleEndianByte,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt bd,Nat.pow_mul]

end Quic.AppFrames.Registered
