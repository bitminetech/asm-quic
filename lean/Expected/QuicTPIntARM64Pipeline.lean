import Expected.QuicTPIntARM64StageBridge
import Expected.QuicTPIntARM64StageFrame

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
      copyEvents base stage (s.sp + 56) (ptr s 0) wire.length) t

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
      (∀ i : BitVec 5, 19 ≤ i.toNat → i.toNat < 30 → ptr t i = ptr s i)

end Quic.TPInt.ARM64
