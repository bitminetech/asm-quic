import Expected.QuicTPIntX86_64Stage
import Expected.QuicTPIntX86_64StageAddresses

namespace Quic.TPInt.X86_64
open X86

def ObservedStage (base : Val) (stage : Fin 3) (s t : Cpu) (n : Nat) (leaf : List Observation) : Prop :=
  ∃ initial ret start,
    AddressFetched base s (writerSetupEvents base stage s.regs.rsp) initial ∧
    Quic.Vput.X86_64.final (writerBase base) initial = some (ret,leaf) ∧
    AddressFetched base ret (copySetupEvents base stage s.regs.rsp) start ∧
    AddressFetched base start
      (copyEvents (address base (stageCopyAddress stage)) (s.regs.rsp+88) s.regs.rdi n) t

def ObservedStageExpected : Prop :=
  ∀ base stage s (e : WriterCallEntry base stage s),
    let wire := Quic.Vput.encode (UInt64.ofBitVec s.regs.rsi) e.valueBound
    ∀ prior : Nat, prior+wire.length ≤ 24 →
      s.regs.rdi = address (s.regs.rsp+32) prior →
      s.flags.df = false →
      canonical (address base (writerSetupOffset stage+45)) = true →
      ∃ finish leaf, ObservedStage base stage s finish wire.length leaf

end Quic.TPInt.X86_64
