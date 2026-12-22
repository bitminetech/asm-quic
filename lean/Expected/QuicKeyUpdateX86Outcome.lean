import Expected.QuicKeyUpdateX86Entry

namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.MessageHash (offset)
open Quic.ExpandLabel.X86_64 (OS)
open Quic.HeapFree.Registered (Event)

def Available (base : Val) (s t : Cpu) :=
  (∀ a, stackFree s a → ¬writable (pointers base s) a → t.mem.read a = s.mem.read a) ∧
    t.regs.rsp = inner s ∧ t.regs.rbx = s.regs.rbx

structure Grants (os : OS) (base : Val) (s : Cpu) : Prop where
  expand : ∀ t, Available base s t → ∀ d,
    Quic.ExpandLabel.X86_64.pointers t = KeyUpdate.expand (pointers base s) d →
    Quic.ExpandLabel.X86_64.Environment os (expandPC base) t
  derive : ∀ t, Available base s t →
    Quic.DeriveKeys.X86_64.pointers (childPC base) t = KeyUpdate.derive (pointers base s) s.mem.read →
      Quic.DeriveKeys.X86_64.readsImage t.mem.read (childPC base) Quic.DeriveKeys.Registered.x86Image ∧
      Quic.DeriveKeys.X86_64.Grants os (childPC base) t
  childEnd : (childPC base).toNat+147 ≤ 2^64
  childFree : ∀ i < 147, let a := offset (childPC base) i
    stackFree s a ∧ ¬writable (pointers base s) a ∧ canonical a = true
  next : ∀ t, Available base s t →
    Quic.NextRxKeys.X86_64.pointers (nextPC base) t = nextArgs (pointers base s) →
    Quic.NextRxKeys.X86_64.Environment (nextPC base) t ∧ Quic.NextRxKeys.X86_64.Grants os (nextPC base) t

structure Trace where
  initial : List Event
  save : List Quic.Copy.X86_64.Event
  promote : List Event
  move : List Quic.Copy.X86_64.Event
  start : List Event
  client : Quic.ExpandLabel.X86_64.Trace
  first : List Event
  copyClient : List Quic.Copy.X86_64.Event
  repeatStep : List Event
  server : Quic.ExpandLabel.X86_64.Trace
  second : List Event
  copyServer : List Quic.Copy.X86_64.Event
  setup : List Event
  tx : Quic.DeriveKeys.X86_64.Trace
  restore : List Event
  next : Quic.NextRxKeys.X86_64.Trace
  final : List Event

def Update (os : OS) (base : Val) (s t : Cpu) (log : Quic.ExpandLabel.X86_64.Trace) :=
  Quic.ExpandLabel.X86_64.Entry os (expandPC base) s ∧
  Quic.ExpandLabel.X86_64.RunTo os (expandPC base) s t log

def Call (os : OS) (base : Val) (s t : Cpu) (log : Quic.DeriveKeys.X86_64.Trace) :=
  (Quic.DeriveKeys.X86_64.Entry (childPC base) s ∧ Quic.DeriveKeys.X86_64.Grants os (childPC base) s) ∧
  Quic.DeriveKeys.X86_64.RunTo os (childPC base) s t log

def Next (os : OS) (base : Val) (s t : Cpu) (log : Quic.NextRxKeys.X86_64.Trace) :=
  (Quic.NextRxKeys.X86_64.Entry (nextPC base) s ∧ Quic.NextRxKeys.X86_64.Grants os (nextPC base) s) ∧
  Quic.NextRxKeys.X86_64.RunTo os (nextPC base) s t log

def Run (os : OS) (base : Val) (s : Cpu) (log : Trace) : Prop :=
  ∃ a b c d e f g h i j k l m n u v out,
    Path base s log.initial a ∧ log.initial.length = 20 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.save a b ∧ log.save.length = 52 ∧
    Path base b log.promote c ∧ log.promote.length = 15 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.move c d ∧ log.move.length = 52 ∧
    Path base d log.start e ∧ log.start.length = 16 ∧
    Update os base e f log.client ∧ Path base f log.first g ∧ log.first.length = 12 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.copyClient g h ∧ log.copyClient.length = 36 ∧
    Path base h log.repeatStep i ∧ log.repeatStep.length = 18 ∧
    Update os base i j log.server ∧ Path base j log.second k ∧ log.second.length = 12 ∧
    Quic.Copy.X86_64.Executes (copyPC base) log.copyServer k l ∧ log.copyServer.length = 36 ∧
    Path base l log.setup m ∧ log.setup.length ≤ 16 ∧
    Call os base m n log.tx ∧ Path base n log.restore u ∧ log.restore.length = 5 ∧
    Next os base u v log.next ∧ Path base v log.final out ∧ log.final.length = 11 ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
    out.regs.rax = out.mem.readSize .q (s.regs.rbx+1640) ∧ nonvolatile out = nonvolatile s ∧
    Post (bottom s) 1856 (pointers base s) s.mem.read out.mem.read

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry base s ∧ Grants os base s → Entry base t ∧ Grants os base t →
    Public s t → ∃ log, Run os base s log ∧ Run os base t log

end Quic.KeyUpdate.X86_64
