import Expected.QuicTPIntX86_64WriterCall

namespace Quic.TPInt.X86_64

open X86

def WriterObserved (base : Val) (stage : Fin 3) (s : Cpu) (events : List Quic.Vput.X86_64.Observation) : Prop :=
  ∃ initial final,
    Fetched base s (writerSetupPCs base stage) initial ∧
    Quic.Vput.X86_64.Entry (writerBase base) initial ∧
    Quic.Vput.X86_64.final (writerBase base) initial = some (final,events)

def WriterTraceExpected : Prop :=
  ∀ base stage s t, WriterCallEntry base stage s → WriterCallEntry base stage t →
    s.regs.rsp = t.regs.rsp → Quic.Vput.widthClass s.regs.rsi = Quic.Vput.widthClass t.regs.rsi →
    ∀ a b, WriterObserved base stage s a → WriterObserved base stage t b → a = b

end Quic.TPInt.X86_64
