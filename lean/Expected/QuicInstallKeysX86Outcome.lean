import Expected.QuicDeriveKeysX86Outcome
import Expected.QuicInstallKeysX86Entry
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)

def RunTo (os : OS) (base : Val) (s out : Cpu) (log : Trace) : Prop :=
  ∃ a b c d e f, Path base s log.initial a ∧ log.initial.length = 17 ∧
    Call os base a b log.key ∧ Path base b log.middle c ∧ log.middle.length = 8 ∧
    Call os base c d log.iv ∧ Path base d log.last e ∧ log.last.length = 9 ∧
    Call os base e f log.hp ∧ Path base f log.final out ∧ log.final.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = s.regs.rsi + 48 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1536 (pointers base s) s.mem.read out.mem.read

end Quic.DeriveKeys.X86_64

namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)

def clear (s : Cpu) (a : Val) := stackFree s a ∧ ¬writable (pointers 0 s) a

structure Grants (os : OS) (base : Val) (s : Cpu) : Prop where
  extent : (childPC base).toNat + 147 ≤ 2^64
  codeFree : ∀ i < 147, clear s (offset (childPC base) i)
  codeValid : ∀ i < 147, canonical (offset (childPC base) i) = true
  expandValid : canonical (Quic.DeriveKeys.X86_64.expandPC (childPC base)) = true
  loaded : ∀ t : Cpu, (∀ a, clear s a → t.mem.read a = s.mem.read a) →
    t.regs.rsp = s.regs.rsp - 96 →
    ∀ d, Quic.DeriveKeys.X86_64.pointers (childPC base) t = args (pointers base s) s.mem.read d →
      readsImage t.mem.read (childPC base) Quic.DeriveKeys.Registered.x86Image ∧
      Quic.DeriveKeys.X86_64.Grants os (childPC base) t

structure Trace where
  initial : List Event
  rx : Quic.DeriveKeys.X86_64.Trace
  middle : List Event
  tx : Quic.DeriveKeys.X86_64.Trace
  final : List Event

def Call (os : OS) (base : Val) (s t : Cpu) (log : Quic.DeriveKeys.X86_64.Trace) :=
  (Quic.DeriveKeys.X86_64.Entry (childPC base) s ∧ Quic.DeriveKeys.X86_64.Grants os (childPC base) s) ∧
  Quic.DeriveKeys.X86_64.RunTo os (childPC base) s t log

def Run (os : OS) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ a b c d out, Path base s log.initial a ∧ log.initial.length ≤ 18 ∧
    Call os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 9 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = record (pointers base s) + 368 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1632 (pointers base s) s.mem.read out.mem.read

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.InstallKeys.X86_64
