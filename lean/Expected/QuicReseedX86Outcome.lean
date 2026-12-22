import Expected.QuicReseedX86Entry
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

def HashRun (pc : Val) (s : Cpu) (body : List Crypto.X86_64.Event) (t : Cpu) :=
  Crypto.X86_64.ObservedExecution pc s body t ∧
  Crypto.X86_64.returnAt pc body.length s = some t ∧ body.length = Native.steps 64 ∧
  ShaReturn s t

def Run (win : Bool) (base : Val) (s : Cpu) (before : List Event)
    (body : List Crypto.X86_64.Event) (after : List Event) :=
  ∃ a b out, Path base s before a ∧ before.length = 29 ∧
    HashRun (shaPC win base) a body b ∧ Path base b after out ∧ after.length = 8 ∧
    out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧ out.ms = none ∧
    nonvolatile out = nonvolatile s ∧ Updated s.mem.read out.mem.read (key s) (entropy s) ∧
    (∀ p, outside p (s.regs.rsp.toNat-696) 696 → keyFree s p → out.mem.read p = s.mem.read p)

def EqualAt (win : Bool) (base : Val) :=
  ∀ s t, Entry win base s → Entry win base t → Public s t →
    ∃ before body after, Run win base s before body after ∧ Run win base t before body after

end Quic.Reseed.X86_64
