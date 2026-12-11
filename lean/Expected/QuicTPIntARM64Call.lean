import Expected.QuicTPIntARM64Finish
import Expected.QuicTPIntARM64Pipeline

namespace Quic.TPInt.ARM64
open Arm64
open Linked (Word)

structure CallEntry (base : Word) (s : State) : Prop extends PrefixEntry base s where
  writerImage : Quic.Vput.ARM64.HasImage (writerBase base) s.mem
  writerStack : apart (writerBase base) 128 (stackBase s) 176
  writerExtent : (writerBase base).toNat + 128 ≤ 2^64
  stackRead : ∀ i k, i+k ≤ 176 → s.mem.canRead (copyAt (stackBase s) i) k = true
  stackWrite : ∀ i k, i+k ≤ 176 → s.mem.canWrite (copyAt (stackBase s) i) k = true
  outputWrite : ∀ i k, i+k ≤ 32 → s.mem.canWrite (copyAt (ptr s 3) i) k = true
  stackOutput : apart (stackBase s) 176 (ptr s 3) 32
  codeOutput : apart base 400 (ptr s 3) 32
  scalarAlignment : ∀ i : Fin 3, (ptr s (BitVec.ofNat 5 i.val)).toNat % 8 = 0
  outputAlignment : (ptr s 3).toNat % 8 = 0
  idBound : (s.mem.read64 (ptr s 0)).toNat < 2^62

def CallAtExpected (base : Word) : Prop :=
  ∀ (s : State) (e : CallEntry base s),
    let id := UInt64.ofBitVec (s.mem.read64 (ptr s 0))
    let value := UInt64.ofBitVec (s.mem.read64 (ptr s 1))
    let available := UInt64.ofBitVec (s.mem.read64 (ptr s 2))
    let wi := Quic.Vput.encode id e.idBound
    let wl := Quic.Vput.encode (Quic.TPInt.widthWord value e.valueBound)
      (Quic.TPInt.widthWord_valid value e.valueBound)
    let wv := Quic.Vput.encode value e.valueBound
    let wire := (wi ++ wl) ++ wv
    ∃ (v u a b c d f g h t : State) (widthTrace : List Quic.Vlen.ARM64.Observation)
      (finishTrace : List Observation),
      Fetched base s (prefixTrace base s) v ∧
      Quic.Vlen.ARM64.final (widthBase base) v = some (u, widthTrace) ∧
      Fetched base u (bridgeTrace base 0 u) a ∧ StagedCall base 0 a b wi ∧
      Fetched base b (bridgeTrace base 1 b) c ∧ StagedCall base 1 c d wl ∧
      Fetched base d (bridgeTrace base 2 d) f ∧ StagedCall base 2 f g wv ∧
      Fetched base g (bridgeTrace base 3 g) h ∧ Fetched base h finishTrace t ∧
      t.pc = ptr s 30 ∧ t.status = .Running ∧ t.sp = s.sp ∧
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat ≤ 30 → ptr t i = ptr s i) ∧
      (if available.toNat < wire.length then
        finishTrace = capacityTrace base ++ restoreTrace base h ∧ ptr t 0 = 1 ∧
        (∀ p, ¬ InSpan p (stackBase s) 176 → t.mem.cells p = s.mem.cells p)
      else
        finishTrace = capacityTrace base ++ publishSetupTrace base h ++
          publicationEvents base (stackBase s) (ptr s 3 + 8) true wire.length ++ restoreTrace base h ∧
        ptr t 0 = 0 ∧ t.mem.read64 (ptr s 3) = BitVec.ofNat 64 wire.length ∧
        (∀ i (hi : i < wire.length), t.mem.read8 (copyAt (ptr s 3+8) i) = wire[i].toBitVec) ∧
        (∀ p, ¬ InSpan p (stackBase s) 176 → ¬ InSpan p (ptr s 3) (8+wire.length) →
          t.mem.cells p = s.mem.cells p)) ∧
      Quic.TPInt.result ⟨id.toNat, e.idBound⟩ ⟨value.toNat, e.valueBound⟩ available =
        (if available.toNat < wire.length then .error 1 else .ok wire)

def CallExpected : Prop := ∀ base, CallAtExpected base

end Quic.TPInt.ARM64
