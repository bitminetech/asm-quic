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
  scalarExtent : ∀ i : Fin 3, (ptr s (BitVec.ofNat 5 i.val)).toNat + 8 ≤ 2^64
  outputExtent : (ptr s 3).toNat + 32 ≤ 2^64
  outputScalars : ∀ i : Fin 3, apart (ptr s 3) 32 (ptr s (BitVec.ofNat 5 i.val)) 8
  returnAligned : (ptr s 30).toNat % 4 = 0
  idBound : (s.mem.read64 (ptr s 0)).toNat < 2^62

def CallExecution (base : Word) (s : State) (e : CallEntry base s)
    (v u a b c d f g h t : State) (widthTrace : List Quic.Vlen.ARM64.Observation)
    (finishTrace : List Observation) : Prop :=
    let id := UInt64.ofBitVec (s.mem.read64 (ptr s 0))
    let value := UInt64.ofBitVec (s.mem.read64 (ptr s 1))
    let available := UInt64.ofBitVec (s.mem.read64 (ptr s 2))
    let wi := Quic.Vput.encode id e.idBound
    let wl := Quic.Vput.encode (Quic.TPInt.widthWord value e.valueBound)
      (Quic.TPInt.widthWord_valid value e.valueBound)
    let wv := Quic.Vput.encode value e.valueBound
    let wire := (wi ++ wl) ++ wv
    Fetched base s (prefixTrace base s) v ∧
    Quic.Vlen.ARM64.final (widthBase base) v = some (u, widthTrace) ∧
    Fetched base u (bridgeTrace base 0 u) a ∧ StagedCall base 0 a b wi ∧
    Fetched base b (bridgeTrace base 1 b) c ∧ StagedCall base 1 c d wl ∧
    Fetched base d (bridgeTrace base 2 d) f ∧ StagedCall base 2 f g wv ∧
    Fetched base g (bridgeTrace base 3 g) h ∧ Fetched base h finishTrace t ∧
    t.pc = ptr s 30 ∧ t.status = .Running ∧ t.sp = s.sp ∧
    (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat ≤ 30 → ptr t i = ptr s i) ∧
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
      (if available.toNat < wire.length then .error 1 else .ok wire) ∧
    Quic.Vlen.ARM64.Entry (widthBase base) v ∧
    ptr v 0 = ptr s 1 ∧ ptr v 1 = stackBase s + 24 ∧ ptr v 30 = addr base 15 ∧
    v.mem.read64 (ptr v 0) = s.mem.read64 (ptr s 1) ∧
    a.sp = stackBase s ∧ c.sp = stackBase s ∧ f.sp = stackBase s ∧ b.sp = stackBase s ∧
    ptr a 0 = stackBase s ∧ ptr c 0 = copyAt (stackBase s) wi.length ∧
    ptr f 0 = copyAt (stackBase s) (wi.length+wl.length) ∧ h.sp = stackBase s ∧ ptr h 22 = ptr s 3

def CallAtExpected (base : Word) : Prop :=
  ∀ (s : State) (e : CallEntry base s), ∃ v u a b c d f g h t widthTrace finishTrace,
    CallExecution base s e v u a b c d f g h t widthTrace finishTrace

def CallExpected : Prop := ∀ base, CallAtExpected base

end Quic.TPInt.ARM64
