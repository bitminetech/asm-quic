import Expected.QuicTPIntX86_64Call

namespace Quic.TPInt.X86_64

open X86

def writerPCs (trace : List Quic.Vput.X86_64.Observation) : List Val :=
  trace.filterMap (fun event => match event with
    | .fetch pc => some pc
    | _ => none)

def StageControl (base : Val) (stage : Fin 3) (s t : Cpu) (n : Nat) (pcs : List Val) : Prop :=
  ∃ (u i r c : Cpu) (events : List Quic.Vput.X86_64.Observation),
    Fetched base s (bridgePCs base stage) u ∧ Fetched base u (writerSetupPCs base stage) i ∧
    Quic.Vput.X86_64.final (writerBase base) i = some (r,events) ∧
    Fetched base r (copySetupPCs base stage) c ∧
    Fetched base c (List.replicate (n+1) (address base (stageCopyAddress stage))) t ∧
    pcs = bridgePCs base stage ++ writerSetupPCs base stage ++ writerPCs events ++
      copySetupPCs base stage ++ List.replicate (n+1) (address base (stageCopyAddress stage))

def FinishControl (base : Val) (s t : Cpu) (n : Nat) (pcs : List Val) : Prop :=
  ∃ g, Fetched base s (capacityPCs base) g ∧
    if s.regs.r14.toNat < n then t = g ∧ pcs = capacityPCs base
    else ∃ c f,
      Fetched base g (publicationPCs base) c ∧
      Fetched base c (List.replicate (n+1) (address base 296)) f ∧
      Fetched base f [address base 298,address base 301] t ∧
      pcs = capacityPCs base ++ publicationPCs base ++ List.replicate (n+1) (address base 296) ++
        [address base 298,address base 301]

def CallControl (base : Val) (s t : Cpu) (wire : List UInt8) (pcs : List Val) : Prop :=
  ∃ (initial p a b z f : Cpu) (w c0 c1 c2 e : List Val)
    (hi : p.regs.r13.toNat < 2^62) (hv : p.regs.r12.toNat < 2^62),
    Fetched base s (prefixPCs base) initial ∧
    widthRun (widthBase base) (Quic.Vlen.X86_64.fuel initial) initial = some (p,w) ∧
    StageControl base 0 p a (stagedID p hi).length c0 ∧
    StageControl base 1 a b (stagedValueLength p hv).length c1 ∧
    StageControl base 2 b z (stagedValue p hv).length c2 ∧
    wire = (stagedID p hi ++ stagedValueLength p hv) ++ stagedValue p hv ∧
    FinishControl base z f wire.length e ∧ Fetched base f (restorePCs base) t ∧
    pcs = prefixPCs base ++ w ++ c0 ++ c1 ++ c2 ++ e ++ restorePCs base

def BoundsExpected : Prop :=
  ∀ base s t wire, CallRun base s t wire → ∃ pcs,
    CallControl base s t wire pcs ∧ pcs.length ≤ 320

end Quic.TPInt.X86_64
