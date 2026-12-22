import Expected.QuicAppKeysX86Entry

namespace Quic.DeriveSecret.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

structure Environment (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  codeEnd : base.toNat + 91 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 91, let a := offset base i; stackFree s a ∧ tlsFree s a
  codeValid : ∀ i < 91, canonical (offset base i) = true
  aligned : (tls s).toNat % 8 = 0
  layout : tlsLayout s.mem (tls s + 704) (tls s + 616)
  tlsValid : ∀ a, ¬tlsFree s a → canonical a = true
  outFree : ∀ i < 91, ¬Quic.HkdfExtract.within s.regs.rcx 32 (offset base i)
  hashImage : memoryBytes s.mem (hashPC base) (image link).length = image link
  hashEnd : (hashPC base).toNat + (image link).length ≤ 2^64
  hashValid : ∀ i < (image link).length, canonical (offset (hashPC base) i) = true
  hashSeparate : ∀ i < (image link).length,
    let a := offset (hashPC base) i
    stackFree s a ∧ tlsFree s a
  shaLoaded : Crypto.X86_64.ImageLoaded (shaPC link base) s.mem
  shaEnd : (shaPC link base).toNat + Crypto.X86_64.image.size ≤ 2^64
  shaCanonical : ∀ p, Native.inside p (shaPC link base) Crypto.X86_64.image.size → canonical p = true
  shaSeparate : ∀ p, Native.inside p (shaPC link base) Crypto.X86_64.image.size →
    stackFree s p ∧ tlsFree s p

end Quic.DeriveSecret.X86_64

namespace Quic.InstallKeys.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
open Quic.MessageHash

open Quic.HkdfExtract (within atByte)
structure Environment (base : Val) (s : Cpu) : Prop where
  codeEnd : base.toNat + 103 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 103, let a := offset base i; stackFree s a ∧ ¬writable (pointers base s) a
  codeValid : ∀ i < 103, canonical (offset base i) = true
  roleValid : ∀ i < 8, canonical (offset (s.regs.rbx+16) i) = true
  flagsValid : ∀ i < 8, canonical (offset (record (pointers base s)) i) = true
  expandValid : canonical (childPC base) = true

end Quic.InstallKeys.X86_64

namespace Quic.NextRxKeys.X86_64
open X86
open Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

open Quic.HkdfExtract (within atByte)
structure Environment (base : Val) (s : Cpu) : Prop where
  codeEnd : base.toNat + 125 ≤ 2^64
  code : readsImage s.mem.read base x86Image
  codeSeparate : ∀ i < 125, let a := offset base i; stackFree s a ∧ ¬writable (pointers base s) a
  codeValid : ∀ i < 125, canonical (offset base i) = true
  roleValid : ∀ i < 8, canonical (offset (s.regs.rbx+16) i) = true
  hpValid : ∀ i < 16, canonical (offset (s.regs.rbx+1640) i) = true
  outValid : ∀ i < 16, canonical (offset (s.regs.rbx+1928) i) = true
  firstValid : canonical (expandPC base) = true
  expandValid : canonical (childPC base) = true

end Quic.NextRxKeys.X86_64

namespace Quic.AppKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.X86_64 (OS)

def Available (base : Val) (s t : Cpu) :=
  Outside (bottom s) 1808 (writable (pointers base s)) s.mem.read t.mem.read ∧
    t.regs.rsp = s.regs.rsp-96 ∧ t.regs.rbx = s.regs.rbx ∧ tls t = tls s

structure Grants (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) : Prop where
  secrets : ∀ t, Available base s t → ∀ d, Quic.DeriveSecret.X86_64.pointers t = derive (pointers base s) d →
    Quic.DeriveSecret.X86_64.Environment link (secretPC base) t ∧
    Quic.DeriveSecret.X86_64.Grants os (secretPC base) t
  install : ∀ t, Available base s t → Quic.InstallKeys.X86_64.pointers (installPC base) t = pair (pointers base s) →
    Quic.InstallKeys.X86_64.Environment (installPC base) t ∧ Quic.InstallKeys.X86_64.Grants os (installPC base) t
  next : ∀ t, Available base s t →
    Quic.NextRxKeys.X86_64.pointers (nextPC base) t = updateArgs (pointers base s) →
    Quic.NextRxKeys.X86_64.Environment (nextPC base) t ∧ Quic.NextRxKeys.X86_64.Grants os (nextPC base) t

structure Trace where
  initial : List Event
  client : Quic.DeriveSecret.X86_64.Trace
  middle : List Event
  server : Quic.DeriveSecret.X86_64.Trace
  setup : List Event
  keys : Quic.InstallKeys.X86_64.Trace
  last : List Event
  next : Quic.NextRxKeys.X86_64.Trace
  final : List Event

def Secret (os : OS) (link : LinkProfile) (base : Val) (s t : Cpu) (log : Quic.DeriveSecret.X86_64.Trace) :=
  (Quic.DeriveSecret.X86_64.Entry link (secretPC base) s ∧ Quic.DeriveSecret.X86_64.Grants os (secretPC base) s) ∧
    Quic.DeriveSecret.X86_64.RunTo os link (secretPC base) s t log

def Install (os : OS) (base : Val) (s t : Cpu) (log : Quic.InstallKeys.X86_64.Trace) :=
  (Quic.InstallKeys.X86_64.Entry (installPC base) s ∧ Quic.InstallKeys.X86_64.Grants os (installPC base) s) ∧
    Quic.InstallKeys.X86_64.RunTo os (installPC base) s t log

def Next (os : OS) (base : Val) (s t : Cpu) (log : Quic.NextRxKeys.X86_64.Trace) :=
  (Quic.NextRxKeys.X86_64.Entry (nextPC base) s ∧ Quic.NextRxKeys.X86_64.Grants os (nextPC base) s) ∧
    Quic.NextRxKeys.X86_64.RunTo os (nextPC base) s t log

def Run (os : OS) (link : LinkProfile) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ a b c d e f g h out, Path base s log.initial a ∧ log.initial.length = 12 ∧
    Secret os link base a b log.client ∧ Path base b log.middle c ∧ log.middle.length = 5 ∧
    Secret os link base c d log.server ∧ Path base d log.setup e ∧ log.setup.length = 4 ∧
    Install os base e f log.keys ∧ Path base f log.last g ∧ log.last.length = 1 ∧
    Next os base g h log.next ∧ Path base h log.final out ∧ log.final.length = 8 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = out.mem.readSize .q (s.regs.rbx+1640) ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1808 (pointers base s) (count s) s.mem.read out.mem.read

def EqualAt (os : OS) (link : LinkProfile) (base : Val) :=
  ∀ s t, Entry base s ∧ Grants os link base s → Entry base t ∧ Grants os link base t →
    Public s t → ∃ log, Run os link base s log ∧ Run os link base t log

end Quic.AppKeys.X86_64
