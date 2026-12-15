import Expected.QuicTPIntX86_64Control
import Expected.QuicTPIntX86_64Path

namespace Quic.TPInt.X86_64
open X86

def stageEvents (base : Val) (k : Fin 3) (sp dst : Val) (n : Nat) (es : List Observation) :=
  bridgeEvents base k sp ++ writerSetupEvents base k sp ++ es ++ copySetupEvents base k sp ++
  copyEvents (address base (stageCopyAddress k)) (sp+88) dst n

def StageSeen (base : Val) (k : Fin 3) (sp dst : Val) (n : Nat)
    (s t : Cpu) (events : List Observation) : Prop :=
  ∃ src es, AddressFetched base s (bridgeEvents base k sp) src ∧
    WriterCallEntry base k src ∧ src.regs.rsp = sp ∧ src.regs.rdi = dst ∧
    Quic.Vput.widthClass src.regs.rsi = n ∧ WriterObserved base k src es ∧
    ObservedStage base k src t n es ∧ events = stageEvents base k sp dst n es

def idSize (s : Cpu) := Quic.Vput.widthClass (s.mem.readSize .q s.regs.rdi)
def valueSize (s : Cpu) := Quic.Vput.widthClass (s.mem.readSize .q s.regs.rsi)
def wireSize (s : Cpu) := idSize s + 1 + valueSize s

def finishEvents (base sp out cap : Val) (n : Nat) :=
  capacityEvents base ++ if cap.toNat < n then [] else
    publicationEvents base out ++ copyEvents (address base 296) (sp+32) (out+8) n ++ suffixEvents base

structure Trace where
  prologue : List Observation
  width : List Val × List Val
  id : List Observation
  length : List Observation
  value : List Observation
  finish : List Observation
  restore : List Observation

/-- The width leaf uses its own observation format (PCs, data addresses).
All other segments include each data reference in their fetched traces. -/
def Seen (base : Val) (s t : Cpu) (o : Trace) : Prop :=
  let sp := stackBase s+8
  let dst := sp+32
  ∃ w p a b z f,
    AddressFetched base s (prefixEvents base s) w ∧
    Quic.Vlen.X86_64.Entry (widthBase base) w ∧
    w.regs.rdi = s.regs.rsi ∧ w.regs.rsi = stackBase s + 64 ∧ w.regs.rsp = stackBase s ∧
    w.mem.readSize .q w.regs.rdi = s.mem.readSize .q s.regs.rsi ∧
    widthRun (widthBase base) (Quic.Vlen.X86_64.fuel w) w = some (p,o.width.1) ∧
    o.width = Quic.Vlen.X86_64.observations (widthBase base) w ∧
    StageSeen base 0 sp dst (idSize s) p a o.id ∧
    StageSeen base 1 sp (address dst (idSize s)) 1 a b o.length ∧
    StageSeen base 2 sp (address dst (idSize s+1)) (valueSize s) b z o.value ∧
    z.regs.rsp = sp ∧ z.regs.r14 = s.mem.readSize .q s.regs.rdx ∧ z.regs.r15 = s.regs.rcx ∧
    FinishObserved base z f (wireSize s) ∧ AddressFetched base f o.restore t ∧
    o.prologue = prefixEvents base s ∧
    o.finish = finishEvents base sp s.regs.rcx (s.mem.readSize .q s.regs.rdx) (wireSize s) ∧
    o.restore = restoreEvents base sp (s.mem.readSize .q s.regs.rsp)

def TraceExpected : Prop :=
  (∀ base s t wire, CallRun base s t wire → ∃ o, Seen base s t o) ∧
  ∀ base s t a b x y, PublicEquivalent s t → Seen base s a x → Seen base t b y → x = y

end Quic.TPInt.X86_64
