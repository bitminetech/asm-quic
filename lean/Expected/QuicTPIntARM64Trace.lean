import Expected.QuicTPIntARM64Call

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def idWire (s : State) (e : CallEntry base s) : List UInt8 :=
  Quic.Vput.encode (UInt64.ofBitVec (s.mem.read64 (ptr s 0))) e.idBound

def valueWire (s : State) (e : CallEntry base s) : List UInt8 :=
  Quic.Vput.encode (UInt64.ofBitVec (s.mem.read64 (ptr s 1))) e.valueBound

def lengthWire (s : State) (e : CallEntry base s) : List UInt8 :=
  let v := UInt64.ofBitVec (s.mem.read64 (ptr s 1))
  Quic.Vput.encode (Quic.TPInt.widthWord v e.valueBound) (Quic.TPInt.widthWord_valid v e.valueBound)

structure StageObservation where
  setup : List Observation
  writer : List Quic.Vput.ARM64.Observation
  copy : List Observation

def StageObserved (base : Word) (stage : Fin 3) (s t : State) (wire : List UInt8)
    (o : StageObservation) : Prop :=
  ∃ (initial ret : State),
    Fetched base s (writerTrace base stage s) initial ∧
    Quic.Vput.ARM64.final (writerBase base) initial = some (ret, o.writer) ∧
    Fetched base ret (copySetupTrace base stage ret ++
      copyEvents base stage (s.sp + 56) (ptr s 0) wire.length) t ∧
    Quic.Vput.ARM64.Entry (writerBase base) initial ∧
    ptr initial 0 = s.sp + 32 ∧ ptr initial 1 = s.sp + 40 ∧ ptr initial 2 = s.sp + 48 ∧
    ptr initial 30 = writerResume base stage ∧ Quic.Vput.ARM64.available initial = 8 ∧
    Quic.Vput.widthClass (Quic.Vput.ARM64.value initial) = wire.length ∧ ret.sp = s.sp ∧
    o.setup = writerTrace base stage s ∧
    o.copy = copySetupTrace base stage ret ++ copyEvents base stage (s.sp + 56) (ptr s 0) wire.length

structure CallObservation where
  prologue : List Observation
  width : List Quic.Vlen.ARM64.Observation
  bridgeZero : List Observation
  id : StageObservation
  bridgeOne : List Observation
  length : StageObservation
  bridgeTwo : List Observation
  value : StageObservation
  bridgeThree : List Observation
  finish : List Observation

def CallObserved (base : Word) (s : State) (e : CallEntry base s) (o : CallObservation) : Prop :=
  ∃ v u a b c d f g h t,
    CallExecution base s e v u a b c d f g h t o.width o.finish ∧
    StageObserved base 0 a b (idWire s e) o.id ∧
    StageObserved base 1 c d (lengthWire s e) o.length ∧
    StageObserved base 2 f g (valueWire s e) o.value ∧
    o.prologue = prefixTrace base s ∧
    o.bridgeZero = bridgeTrace base 0 u ∧ o.bridgeOne = bridgeTrace base 1 b ∧
    o.bridgeTwo = bridgeTrace base 2 d ∧ o.bridgeThree = bridgeTrace base 3 g

/-- Address, capacity and encoded lengths are public. The ID and value bits,
    other initial memory and unobserved register contents may differ. The
    result releases the encoded parameter on success and status on shortage.
    The caller controls argument preparation, invocation timing and use of
    the result. Only architectural instruction and access observations are
    represented. -/
structure PublicEquivalent (s t : State) : Prop where
  stack : s.sp = t.sp
  args : ∀ i : Fin 4, ptr s (BitVec.ofNat 5 i.val) = ptr t (BitVec.ofNat 5 i.val)
  target : ptr s 30 = ptr t 30
  capacity : s.mem.read64 (ptr s 2) = t.mem.read64 (ptr t 2)
  idWidth : Quic.Vput.widthClass (s.mem.read64 (ptr s 0)) =
    Quic.Vput.widthClass (t.mem.read64 (ptr t 0))
  valueWidth : Quic.Vput.widthClass (s.mem.read64 (ptr s 1)) =
    Quic.Vput.widthClass (t.mem.read64 (ptr t 1))

def TraceAtExpected (base : Word) : Prop :=
  (∀ s (e : CallEntry base s), ∃ o, CallObserved base s e o) ∧
  ∀ s t (es : CallEntry base s) (et : CallEntry base t) os ot,
    PublicEquivalent s t → CallObserved base s es os → CallObserved base t et ot → os = ot

def TraceExpected : Prop := ∀ base, TraceAtExpected base

end Quic.TPInt.ARM64
