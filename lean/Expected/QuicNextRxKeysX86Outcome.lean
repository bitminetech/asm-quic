import Expected.QuicInstallKeysX86Outcome
import Expected.QuicNextRxKeysX86Entry
namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
open Quic.MessageHash (offset)
open Quic.HkdfExtract (atByte within)
open Quic.ExpandLabel.X86_64 (OS)

def clear (s : Cpu) (a : Val) := stackFree s a ∧ ¬writable (pointers 0 s) a


open Quic.ExpandLabel.X86_64 (hmacPC win copyPC Area)

def low (s : Cpu) := s.regs.rsp - 1608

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
  area : Area (hmacPC (win os) (expandPC base)) (low s)
  secret : ∀ i < 32, canonical (atByte (source (pointers base s) s.mem.read) i) = true
  label : ∀ i < 7, canonical (atByte (base+18111) i) = true
  images : ∀ m : Mem, (∀ a, clear s a → m.read a = s.mem.read a) → Images os (expandPC base) s m
  extent : (childPC base).toNat + 147 ≤ 2^64
  codeFree : ∀ i < 147, clear s (offset (childPC base) i)
  codeValid : ∀ i < 147, canonical (offset (childPC base) i) = true
  expandValid : canonical (Quic.DeriveKeys.X86_64.expandPC (childPC base)) = true
  loaded : ∀ t : Cpu, (∀ a, clear s a → t.mem.read a = s.mem.read a) →
    t.regs.rsp = s.regs.rsp - 176 →
    Quic.DeriveKeys.X86_64.pointers (childPC base) t = derive (pointers base s) →
      readsImage t.mem.read (childPC base) Quic.DeriveKeys.Registered.x86Image ∧
      Quic.DeriveKeys.X86_64.Grants os (childPC base) t

structure Trace where
  initial : List Event
  rx : Quic.ExpandLabel.X86_64.Trace
  middle : List Event
  tx : Quic.DeriveKeys.X86_64.Trace
  final : List Event

def Update (os : OS) (base : Val) (s t : Cpu) (log : Quic.ExpandLabel.X86_64.Trace) :=
  Quic.ExpandLabel.X86_64.Entry os (expandPC base) s ∧ Quic.ExpandLabel.X86_64.RunTo os (expandPC base) s t log

def Call (os : OS) (base : Val) (s t : Cpu) (log : Quic.DeriveKeys.X86_64.Trace) :=
  (Quic.DeriveKeys.X86_64.Entry (childPC base) s ∧ Quic.DeriveKeys.X86_64.Grants os (childPC base) s) ∧
  Quic.DeriveKeys.X86_64.RunTo os (childPC base) s t log

def Run (os : OS) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ a b c d out, Path base s log.initial a ∧ log.initial.length ≤ 18 ∧
    Update os base a b log.rx ∧ Path base b log.middle c ∧ log.middle.length = 3 ∧
    Call os base c d log.tx ∧ Path base d log.final out ∧ log.final.length = 12 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp + 8 ∧
    out.regs.rax = s.mem.readSize .q (s.regs.rbx+1640) ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1712 (pointers base s) s.mem.read out.mem.read

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.NextRxKeys.X86_64
