import Expected.QuicHandshakeKeysX86Entry
import Expected.QuicAppKeysX86Outcome

namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HkdfExtract.Registered

structure Environment (os : OS) (base : Val) (s : Cpu) : Prop where
  codeEnd : base.toNat + 371 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 371, free s (atByte base i)
  codeValid : ∀ i < 371, canonical (atByte base i) = true
  area : Area (hmacPC (win os) base) (bottom s) s.regs.rdx
  sourceValid : ∀ a, (a = s.regs.rdi ∨ a = s.regs.rsi) → a ≠ 0 →
    ∀ i < 32, canonical (atByte a i) = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, free s (atByte (copyPC base) i) ∧ canonical (atByte (copyPC base) i) = true
  zeroEnd : (zeroPC base).toNat + 11 ≤ 2^64
  zeroLoaded : Quic.Zero.X86_64.HasImage (zeroPC base) s.mem
  zeroSeparate : ∀ i < 11, free s (atByte (zeroPC base) i) ∧ canonical (atByte (zeroPC base) i) = true
  crypto : Images (hmacPC (win os) base) s.mem

end Quic.HkdfExtract.X86_64

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.ExpandLabel.Registered

structure Environment (os : OS) (base : Val) (s : Cpu) : Prop where
  codeEnd : base.toNat + 530 ≤ 2^64
  code : readsImage s.mem.read base (x86Image (win os))
  codeSeparate : ∀ i < 530, free s (atByte base i)
  codeValid : ∀ i < 530, canonical (atByte base i) = true
  area : Area (hmacPC (win os) base) (bottom s)
  secretValid : ∀ i < 32, canonical (atByte s.regs.rdi i) = true
  labelValid : ∀ i < s.regs.rdx.toNat, canonical (atByte s.regs.rsi i) = true
  contextValid : ∀ i < s.regs.r8.toNat, canonical (atByte s.regs.rcx i) = true
  dstValid : ∀ i < s.regs.r9.toNat, canonical (atByte s.regs.r10 i) = true
  copyEnd : (copyPC base).toNat + 11 ≤ 2^64
  copyLoaded : Quic.Copy.X86_64.HasImage (copyPC base) s.mem
  copySeparate : ∀ i < 11, free s (atByte (copyPC base) i) ∧ canonical (atByte (copyPC base) i) = true
  bodiesFree : ∀ r ∈ Crypto.HMACSHA256.X86_64.localBodies, ∀ i < r.image.size,
    free s (atByte (Crypto.HMACSHA256.X86_64.routineAddress (hmacPC (win os) base) r) i)
  shaFree : ∀ i < Crypto.X86_64.image.size,
    free s (atByte (Crypto.HMACSHA256.X86_64.shaAddress (hmacPC (win os) base)) i)
  crypto : Quic.HkdfExtract.X86_64.Images (hmacPC (win os) base) s.mem

end Quic.ExpandLabel.X86_64

namespace Quic.HandshakeKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.X86_64 (OS)

def Available (base : Val) (s t : Cpu) :=
  Outside (bottom s) 1728 (writable (pointers base s)) s.mem.read t.mem.read ∧
    t.regs.rsp = s.regs.rsp-96 ∧ t.regs.rbx = s.regs.rbx ∧ tls t = tls s

structure Grants (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  secrets : ∀ t, Available base s t → ∀ d, Quic.DeriveSecret.X86_64.pointers t = derive (pointers base s) d →
    Quic.DeriveSecret.X86_64.Environment link (secretPC base) t ∧
    Quic.DeriveSecret.X86_64.Grants os (secretPC base) t
  install : ∀ t, Available base s t → Quic.InstallKeys.X86_64.pointers (installPC base) t = pair (pointers base s) →
    Quic.InstallKeys.X86_64.Environment (installPC base) t ∧ Quic.InstallKeys.X86_64.Grants os (installPC base) t
  extract : ∀ t, Available base s t →
    (Quic.HkdfExtract.X86_64.pointers t = initial (pointers base s) ∨
      Quic.HkdfExtract.X86_64.pointers t = finalArgs (pointers base s)) →
    Quic.HkdfExtract.X86_64.Environment os (extractPC base) t
  expand : ∀ t, Available base s t → Quic.ExpandLabel.X86_64.pointers t = expandArgs (pointers base s) →
    Quic.ExpandLabel.X86_64.Environment os (expandPC base) t

structure Trace where
  initial : List Event
  start : Quic.HkdfExtract.X86_64.Trace
  prepare : List Event
  client : Quic.DeriveSecret.X86_64.Trace
  middle : List Event
  server : Quic.DeriveSecret.X86_64.Trace
  setup : List Event
  keys : Quic.InstallKeys.X86_64.Trace
  last : List Event
  expand : Quic.ExpandLabel.X86_64.Trace
  done : List Event
  master : Quic.HkdfExtract.X86_64.Trace
  final : List Event

def Secret (os : OS) (link : LinkProfile) (base : Val) (s t : Cpu) (log : Quic.DeriveSecret.X86_64.Trace) :=
  (Quic.DeriveSecret.X86_64.Entry link (secretPC base) s ∧ Quic.DeriveSecret.X86_64.Grants os (secretPC base) s) ∧
    Quic.DeriveSecret.X86_64.RunTo os link (secretPC base) s t log

def Install (os : OS) (base : Val) (s t : Cpu) (log : Quic.InstallKeys.X86_64.Trace) :=
  (Quic.InstallKeys.X86_64.Entry (installPC base) s ∧ Quic.InstallKeys.X86_64.Grants os (installPC base) s) ∧
    Quic.InstallKeys.X86_64.RunTo os (installPC base) s t log

def Extract (os : OS) (base : Val) (s t : Cpu) (log : Quic.HkdfExtract.X86_64.Trace) :=
  Quic.HkdfExtract.X86_64.Entry os (extractPC base) s ∧
    Quic.HkdfExtract.X86_64.RunTo os (extractPC base) s t log

def Expand (os : OS) (base : Val) (s t : Cpu) (log : Quic.ExpandLabel.X86_64.Trace) :=
  Quic.ExpandLabel.X86_64.Entry os (expandPC base) s ∧
    Quic.ExpandLabel.X86_64.RunTo os (expandPC base) s t log

def Run (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ i j a b c d e f g h k l out, Path base s log.initial i ∧ log.initial.length = 11 ∧
    Extract os base i j log.start ∧ Path base j log.prepare a ∧ log.prepare.length = 5 ∧
    Secret os link base a b log.client ∧ Path base b log.middle c ∧ log.middle.length = 5 ∧
    Secret os link base c d log.server ∧ Path base d log.setup e ∧ log.setup.length = 4 ∧
    Install os base e f log.keys ∧ Path base f log.last g ∧ log.last.length = 8 ∧
    Expand os base g h log.expand ∧ Path base h log.done k ∧ log.done.length = 4 ∧
    Extract os base k l log.master ∧ Path base l log.final out ∧ log.final.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = 0 ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1728 (pointers base s) (count s) s.mem.read out.mem.read

def EqualAt (os : OS) (link : LinkProfile) (base : Val) :=
  ∀ s t, Entry base s ∧ Grants os link base s → Entry base t ∧ Grants os link base t →
    Public s t → ∃ log, Run os link base s log ∧ Run os link base t log

end Quic.HandshakeKeys.X86_64
