import Expected.QuicExpandLabelX86Entry

namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

inductive Segment
  | body (events : List Event)
  | copy (events : List Quic.Copy.X86_64.Event)

def Segment.steps : Segment → Nat
  | .body xs => xs.length
  | .copy xs => xs.length

def steps (xs : List Segment) := (xs.map Segment.steps).sum

inductive Portion (base : Val) : Cpu → Segment → Cpu → Prop
  | body {s t xs} (run : Path base s xs t) : Portion base s (.body xs) t
  | copy {s t xs} (run : Quic.Copy.X86_64.Executes (copyPC base) xs s t) :
      Portion base s (.copy xs) t

inductive Outer (base : Val) : Cpu → List Segment → Cpu → Prop
  | done (s) : Outer base s [] s
  | cons {s t u x xs} (head : Portion base s x t) (rest : Outer base t xs u) :
      Outer base s (x :: xs) u

def Exit (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp+8 ∧ t.rip = returnPC s ∧ t.ms = none ∧
  nonvolatile t = nonvolatile s ∧ t.flags.df = false ∧ t.regs.rax = atByte s.regs.r10 s.regs.r9.toNat ∧
  Post (bottom s) 1432 (pointers s) s.mem.read t.mem.read

end Quic.ExpandLabel.X86_64
