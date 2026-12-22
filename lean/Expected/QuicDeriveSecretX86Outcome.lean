import Expected.QuicDeriveSecretX86Entry
import Expected.QuicDeriveSecretX86Invoke
namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash (offset region)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000

variable {link : LinkProfile} {base : Val} {s t u v : Cpu} {a : Val} {os : OS}

open Quic.ExpandLabel.X86_64 (hmacPC win copyPC Area)

def clear (s : Cpu) (a : Val) :=
  stackFree s a ∧ ¬region (tls s) 616 32 a ∧ ¬within s.regs.rcx 32 a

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
  label : ∀ i < s.regs.rdx.toNat, canonical (atByte s.regs.rsi i) = true
  dst : ∀ i < 32, canonical (atByte s.regs.rcx i) = true
  loaded : ∀ m : Mem, (∀ a, stackFree s a → ¬region (tls s) 616 32 a → m.read a = s.mem.read a) →
    Images os (expandPC base) s m

structure Trace where
  initial : List Event
  beforeHash : List Observation
  sha : List Crypto.X86_64.Event
  afterHash : List Observation
  setup : List Event
  expand : Quic.ExpandLabel.X86_64.Trace
  final : List Event

def Run (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ a t u v out, Path base s log.initial a ∧ log.initial.length = 13 ∧
    Native.Entry link (hashPC base) a ∧ Native.countAt a = count s ∧
    Native.Run link (hashPC base) a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.setup u ∧ log.setup.length = 8 ∧
    Quic.ExpandLabel.X86_64.Entry os (expandPC base) u ∧
    Quic.ExpandLabel.X86_64.RunTo os (expandPC base) u v log.expand ∧
    Path base v log.final out ∧ log.final.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = s.regs.rcx + 32 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1536 (pointers s) (count s) s.mem.read out.mem.read

def EqualAt (os : OS) (link : LinkProfile) (base : Val) : Prop :=
  ∀ s t, Entry link base s ∧ Grants os base s → Entry link base t ∧ Grants os base t →
    Public s t → ∃ log, Run os link base s log ∧ Run os link base t log

end Quic.DeriveSecret.X86_64
