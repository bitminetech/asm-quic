import Expected.QuicInitialKeysX86Entry
import Expected.QuicInitialKeysX86Child
import Expected.QuicInitialKeysMemory
namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)
open Quic.HeapFree.Registered (Event)


def Available (s t : Cpu) :=
  t.regs.rsp = atByte (bottom s) 1928 ∧ t.regs.rdi = s.regs.rsi ∧ t.regs.rsi = s.regs.rdi ∧
  ∀ a, ¬within (bottom s) 2032 a → t.mem.read a = s.mem.read a

structure Grants (os : OS) (base : Val) (s : Cpu) : Prop where
  childEnd : (childPC base).toNat + 429 ≤ 2^64
  childCode : readsImage s.mem.read (childPC base) (Quic.InitialDerive.Registered.x86Image (win os))
  childFree : ∀ i < 429, free s (atByte (childPC base) i)
  childValid : ∀ i < 429, canonical (atByte (childPC base) i) = true
  resources : ∀ t, Available s t → Quic.InitialDerive.X86_64.Grants os (childPC base) t

inductive Trace where
  | reject (path : List Event)
  | accept (before : List Event) (nested : Quic.InitialDerive.X86_64.Trace) (after : List Event)

def Route (os : OS) (base : Val) (s out : Cpu) : Trace → Prop
  | .reject path => 20 < count s ∧ Path base s path out ∧ path.length = 21
  | .accept pre nested tail =>
    count s ≤ 20 ∧ ∃ a b, Path base s pre a ∧ pre.length = 16 ∧
      (Quic.InitialDerive.X86_64.Entry os (childPC base) a ∧
       Quic.InitialDerive.X86_64.Grants os (childPC base) a) ∧
      Quic.InitialDerive.X86_64.RunTo os (childPC base) a b nested ∧
      Path base b tail out ∧ tail.length = 9

def Run (os : OS) (base : Val) (s : Cpu) (trace : Trace) :=
  ∃ out, Route os base s out trace ∧
    out.ms = none ∧ out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧
    nonvolatile out = nonvolatile s ∧ out.flags.df = false ∧
    Post (bottom s) 2032 (pointers base s) (count s) s.mem.read out.mem.read out.regs.rax

def EqualAt (os : OS) (base : Val) : Prop :=
  ∀ s t, Entry os base s ∧ Grants os base s →
    Entry os base t ∧ Grants os base t → Public s t →
    ∃ trace, Run os base s trace ∧ Run os base t trace

end Quic.InitialKeys.X86_64
