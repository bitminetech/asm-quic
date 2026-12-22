import Expected.QuicFinishedMacX86Supply
namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract (atByte)

structure Trace where
  initial : List Event
  expand : Quic.ExpandLabel.X86_64.Trace
  setup : List Event
  beforeHash : List Observation
  sha : List Crypto.X86_64.Event
  afterHash : List Observation
  transfer : List Event
  copy : List Quic.Copy.X86_64.Event
  prepare : List Event
  hmac : List Crypto.X86_64.Event
  final : List Event

def Run (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  let child := hmacPC (win os) base
  let area := Quic.HkdfExtract.X86_64.grants child (atByte (bottom s) 592) s.regs.rsi
  ∃ a b c d f g h i out,
    Path base s log.initial a ∧ log.initial.length = 24 ∧
    Quic.ExpandLabel.X86_64.Entry os (expandPC base) a ∧
    Quic.ExpandLabel.X86_64.RunTo os (expandPC base) a b log.expand ∧
    Path base b log.setup c ∧ log.setup.length = 2 ∧
    Native.Entry link (hashPC base) c ∧ Native.countAt c = count s ∧
    Native.Run link (hashPC base) c d log.beforeHash log.sha log.afterHash ∧
    Path base d log.transfer f ∧ log.transfer.length = 12 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.copy f g ∧ log.copy.length = 36 ∧
    Path base g log.prepare h ∧ log.prepare.length = 9 ∧
    Quic.HkdfExtract.X86_64.Run child area h log.hmac i ∧ log.hmac.length ≤ 21023 ∧
    Path base i log.final out ∧ log.final.length = 8 ∧ out.ms = none ∧
    out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧ out.regs.rax = 0 ∧
    nonvolatile out = nonvolatile s ∧ out.flags.df = false ∧
    Post (bottom s) 1824 (pointers base s) (count s) s.mem.read out.mem.read

def EqualAt (os : OS) (link : LinkProfile) (base : Val) : Prop :=
  ∀ s t, Entry os base s ∧ Supply os link base s → Entry os base t ∧ Supply os link base t →
    Public s t → ∃ log, Run os link base s log ∧ Run os link base t log

end Quic.FinishedMac.X86_64
