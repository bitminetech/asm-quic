import Expected.QuicTPIntARM64StageBridge
import Expected.QuicTPIntARM64StageFrame
import Expected.QuicTPIntReference

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

structure ScratchFrame (base sp : Word) (m : Memory) : Prop where
  image : HasImage base m
  writerImage : Quic.Vput.ARM64.HasImage (writerBase base) m
  wrapperStack : apart base 400 sp 176
  writerStack : apart (writerBase base) 128 sp 176
  read : ∀ i n, i+n ≤ 176 → m.canRead (copyAt sp i) n = true
  write : ∀ i n, i+n ≤ 176 → m.canWrite (copyAt sp i) n = true
  aligned : sp.toNat % 16 = 0
  extent : sp.toNat + 176 ≤ 2 ^ 64
  writerExtent : (writerBase base).toNat + 128 ≤ 2^64

def StagedCall (base : Word) (stage : Fin 3) (s t : State) (wire : List UInt8) : Prop :=
  ∃ (initial ret : State) (trace : List Quic.Vput.ARM64.Observation),
    Fetched base s (writerTrace base stage s) initial ∧
    Quic.Vput.ARM64.final (writerBase base) initial = some (ret, trace) ∧
    Fetched base ret (copySetupTrace base stage ret ++
      copyEvents base stage (s.sp + 56) (ptr s 0) wire.length) t ∧
    Quic.Vput.ARM64.Entry (writerBase base) initial ∧
    ptr initial 0 = s.sp + 32 ∧ ptr initial 1 = s.sp + 40 ∧ ptr initial 2 = s.sp + 48 ∧
    ptr initial 30 = writerResume base stage ∧ Quic.Vput.ARM64.available initial = 8 ∧
    Quic.Vput.widthClass (Quic.Vput.ARM64.value initial) = wire.length ∧ ret.sp = s.sp

def StagingCallExpected : Prop :=
  ∀ (base : Word) (stage : Fin 3) (s : State) (cursor : Nat)
    (bound : (ptr s 1).toNat < 2^62),
    ScratchFrame base s.sp s.mem → s.pc = addr base (writerSetup stage) →
    s.status = .Running → ptr s 0 = copyAt s.sp cursor → cursor + 8 ≤ 24 →
    ∃ t, let wire := Quic.Vput.encode (UInt64.ofBitVec (ptr s 1)) bound
      StagedCall base stage s t wire ∧
      t.pc = addr base (copyHead stage + 4) ∧ t.status = .Running ∧ t.sp = s.sp ∧
      ptr t 0 = copyAt s.sp (cursor + wire.length) ∧
      ScratchFrame base t.sp t.mem ∧ t.mem = stageMem s wire ∧
      (∀ i : BitVec 5, 18 ≤ i.toNat → i.toNat < 30 → ptr t i = ptr s i)

def StagingExpected : Prop :=
  ∀ (base : Word) (s : State) (idBound : (ptr s 20).toNat < 2^62)
    (valueBound : (ptr s 19).toNat < 2^62),
    ScratchFrame base s.sp s.mem → s.pc = addr base 15 → s.status = .Running →
    s.mem.read64 (s.sp + 24) = (Quic.TPInt.widthWord (UInt64.ofBitVec (ptr s 19)) valueBound).toBitVec →
    let wireID := Quic.Vput.encode (UInt64.ofBitVec (ptr s 20)) idBound
    let wireLength := Quic.Vput.encode (Quic.TPInt.widthWord (UInt64.ofBitVec (ptr s 19)) valueBound)
      (Quic.TPInt.widthWord_valid (UInt64.ofBitVec (ptr s 19)) valueBound)
    let wireValue := Quic.Vput.encode (UInt64.ofBitVec (ptr s 19)) valueBound
    let wire := (wireID ++ wireLength) ++ wireValue
    ∃ (t a b c d e f : State),
      Fetched base s (bridgeTrace base 0 s) a ∧ StagedCall base 0 a b wireID ∧
      Fetched base b (bridgeTrace base 1 b) c ∧ StagedCall base 1 c d wireLength ∧
      Fetched base d (bridgeTrace base 2 d) e ∧ StagedCall base 2 e f wireValue ∧
      Fetched base f (bridgeTrace base 3 f) t ∧
      t.pc = addr base 74 ∧ t.status = .Running ∧ t.sp = s.sp ∧ ScratchFrame base t.sp t.mem ∧
      ptr t 18 = ptr s 18 ∧ ptr t 21 = ptr s 21 ∧ ptr t 22 = ptr s 22 ∧ ptr t 1 = s.sp ∧
      ptr t 0 - ptr t 1 = BitVec.ofNat 64 wire.length ∧
      (∀ i (h : i < wire.length), t.mem.read8 (copyAt s.sp i) = wire[i].toBitVec) ∧
      (∀ a, ¬ InSpan a s.sp 24 → ¬ InSpan a (s.sp + 32) 40 → t.mem.cells a = s.mem.cells a) ∧
      a.sp = s.sp ∧ c.sp = s.sp ∧ e.sp = s.sp ∧ b.sp = s.sp ∧
      ptr a 0 = s.sp ∧ ptr c 0 = copyAt s.sp wireID.length ∧
      ptr e 0 = copyAt s.sp (wireID.length + wireLength.length)

end Quic.TPInt.ARM64
