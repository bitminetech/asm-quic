import Expected.QuicDeriveKeysX86Entry
import Expected.QuicDeriveSecretX86Invoke
namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

variable {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

open Quic.ExpandLabel.X86_64 (hmacPC win copyPC Area)

def clear (s : Cpu) (a : Val) :=
  stackFree s a ∧ ¬within s.regs.rsi 48 a

structure Images (os : OS) (b : Val) (s : Cpu) (m : Mem) : Prop where
  extent : b.toNat + 530 ≤ 2^64
  code : Quic.ExpandLabel.X86_64.readsImage m.read b (Quic.ExpandLabel.Registered.x86Image (win os))
  codeSeparate : ∀ i < 530, clear s (atByte b i)
  codeValid : ∀ i < 530, canonical (atByte b i) = true
  copyEnd : (copyPC b).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC b) m
  copySeparate : ∀ i < 11, clear s (atByte (copyPC b) i) ∧ canonical (atByte (copyPC b) i) = true
  bodiesFree : ∀ r ∈ Crypto.HMACSHA256.X86_64.localBodies, ∀ i < r.image.size,
    clear s (atByte (Crypto.HMACSHA256.X86_64.routineAddress (hmacPC (win os) b) r) i)
  shaFree : ∀ i < Crypto.X86_64.image.size,
    clear s (atByte (Crypto.HMACSHA256.X86_64.shaAddress (hmacPC (win os) b)) i)
  crypto : Quic.HkdfExtract.X86_64.Images (hmacPC (win os) b) m

structure Grants (os : OS) (base : Val) (s : Cpu) : Prop where
  area : Area (hmacPC (win os) (expandPC base)) (bottom s)
  secret : ∀ i < 32, canonical (atByte s.regs.rdi i) = true
  label : ∀ k : Part, ∀ i < k.label.length, canonical (atByte (atByte (base+4230) k.literal) i) = true
  dst : ∀ i < 48, canonical (atByte s.regs.rsi i) = true
  loaded : ∀ m : Mem, (∀ a, clear s a → m.read a = s.mem.read a) →
    Images os (expandPC base) s m

structure Trace where
  initial : List Event
  key : Quic.ExpandLabel.X86_64.Trace
  middle : List Event
  iv : Quic.ExpandLabel.X86_64.Trace
  last : List Event
  hp : Quic.ExpandLabel.X86_64.Trace
  final : List Event

def Call (os : OS) (base : Val) (s t : Cpu) (log : Quic.ExpandLabel.X86_64.Trace) :=
  Quic.ExpandLabel.X86_64.Entry os (expandPC base) s ∧
  Quic.ExpandLabel.X86_64.RunTo os (expandPC base) s t log

def Run (os : OS) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ a b c d e f out, Path base s log.initial a ∧ log.initial.length = 17 ∧
    Call os base a b log.key ∧ Path base b log.middle c ∧ log.middle.length = 8 ∧
    Call os base c d log.iv ∧ Path base d log.last e ∧ log.last.length = 9 ∧
    Call os base e f log.hp ∧ Path base f log.final out ∧ log.final.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = s.regs.rsi + 48 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1536 (pointers base s) s.mem.read out.mem.read

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.DeriveKeys.X86_64
