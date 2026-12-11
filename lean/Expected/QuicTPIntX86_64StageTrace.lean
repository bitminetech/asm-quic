import Expected.QuicTPIntX86_64Bounds
import Expected.QuicTPIntX86_64WriterTrace

namespace Quic.TPInt.X86_64

open X86

def bridgeStart (base : Val) (stage : Fin 3) (s : Cpu) : Cpu :=
  {s with rip := address base (writerSetupOffset stage), regs := bridgeRegs stage s}

def StagedObserved (base : Val) (stage : Fin 3) (s t : Cpu) (n : Nat)
    (events : List Quic.Vput.X86_64.Observation) (pcs : List Val) : Prop :=
  ∃ i r c,
    Fetched base s (bridgePCs base stage) (bridgeStart base stage s) ∧
    Fetched base (bridgeStart base stage s) (writerSetupPCs base stage) i ∧
    Quic.Vput.X86_64.Entry (writerBase base) i ∧
    Quic.Vput.X86_64.final (writerBase base) i = some (r,events) ∧
    Fetched base r (copySetupPCs base stage) c ∧
    Fetched base c (List.replicate (n+1) (address base (stageCopyAddress stage))) t ∧
    pcs = bridgePCs base stage ++ writerSetupPCs base stage ++ writerPCs events ++
      copySetupPCs base stage ++ List.replicate (n+1) (address base (stageCopyAddress stage))

def StageTraceExpected : Prop :=
  (∀ base stage s t n, StageRun base stage s t n →
    ∃ events pcs, StagedObserved base stage s t n events pcs ∧ StageControl base stage s t n pcs) ∧
  (∀ base stage s t a b n,
    WriterCallEntry base stage (bridgeStart base stage s) →
    WriterCallEntry base stage (bridgeStart base stage t) →
    s.regs.rsp = t.regs.rsp →
    Quic.Vput.widthClass (bridgeRegs stage s).rsi = Quic.Vput.widthClass (bridgeRegs stage t).rsi →
    ∀ es et ps pt, StagedObserved base stage s a n es ps → StagedObserved base stage t b n et pt →
    es = et ∧ ps = pt)

end Quic.TPInt.X86_64
