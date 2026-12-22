import Expected.QuicInitialDeriveX86Front
import Expected.QuicHandshakeKeysX86Outcome
import Expected.QuicInstallKeysX86Outcome
namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)


def Available (s t : Cpu) :=
  t.regs.rsp = atByte (bottom s) 1528 ∧ ∀ a, free s a → t.mem.read a = s.mem.read a

structure Grants (os : OS) (base : Val) (s : Cpu) : Prop where
  copy : CopyCode base s
  expandValid : canonical (expandPC base) = true
  extract : ExtractCode os base s
  expand : ∀ t, Available s t → ∀ d,
    Quic.ExpandLabel.X86_64.pointers t = InitialDerive.expand (pointers base s) (atByte (bottom s) 1664) (atByte (bottom s) 1696) d →
    Quic.ExpandLabel.X86_64.Environment os (expandPC base) t
  derive : ∀ t, Available s t → ∀ d,
    Quic.DeriveKeys.X86_64.pointers (derivePC base) t = InitialDerive.derive (pointers base s) (atByte (bottom s) 1696) d →
      Quic.DeriveKeys.X86_64.readsImage t.mem.read (derivePC base) Quic.DeriveKeys.Registered.x86Image ∧
      Quic.DeriveKeys.X86_64.Grants os (derivePC base) t
  childEnd : (derivePC base).toNat+147 ≤ 2^64
  childFree : ∀ i < 147, let a := atByte (derivePC base) i
    free s a ∧ canonical a = true

def Update (os : OS) (base : Val) (s t : Cpu) (log : Quic.ExpandLabel.X86_64.Trace) :=
  Quic.ExpandLabel.X86_64.Entry os (expandPC base) s ∧
  Quic.ExpandLabel.X86_64.RunTo os (expandPC base) s t log

def Call (os : OS) (base : Val) (s t : Cpu) (log : Quic.DeriveKeys.X86_64.Trace) :=
  (Quic.DeriveKeys.X86_64.Entry (derivePC base) s ∧ Quic.DeriveKeys.X86_64.Grants os (derivePC base) s) ∧
  Quic.DeriveKeys.X86_64.RunTo os (derivePC base) s t log

structure SideLog where
  setup : List Event
  expand : Quic.ExpandLabel.X86_64.Trace
  prepare : List Event
  derive : Quic.DeriveKeys.X86_64.Trace

def SideRun (os : OS) (base : Val) (s out : Cpu) (log : SideLog) :=
  ∃ a b c, Path base s log.setup a ∧ log.setup.length = 8 ∧
    Update os base a b log.expand ∧
    Path base b log.prepare c ∧ log.prepare.length = 3 ∧ Call os base c out log.derive

structure Trace where
  front : Front
  client : SideLog
  server : SideLog
  restore : List Event

def Run (os : OS) (base : Val) (s : Cpu) (log : Trace) :=
  ∃ a b c out, Start os base s log.front a ∧
    SideRun os base a b log.client ∧ SideRun os base b c log.server ∧
    Path base c log.restore out ∧ log.restore.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
    out.regs.rax = s.regs.rdi+96 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1936 (pointers base s) (count s) s.mem.read out.mem.read

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry os base s ∧ Grants os base s →
    Entry os base t ∧ Grants os base t → Public s t →
    ∃ trace, Run os base s trace ∧ Run os base t trace

end Quic.InitialDerive.X86_64
