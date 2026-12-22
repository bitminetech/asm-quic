import Expected.QuicRandomX86Outcome

namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

def CallRun (win : Bool) (base : Val) (s : Cpu) (before : List Event) (rounds : List Round)
    (after : List Event) (out : Cpu) :=
  ∃ a b, Path base s before a ∧ before.length = 9 ∧
    (model win base s).Runs a rounds b ∧ rounds.length = (size s+31)/32 ∧
    Path base b after out ∧ after.length = 10 ∧
    out.rip = returnPC s ∧ out.regs.rsp = s.regs.rsp+8 ∧ out.ms = none ∧
    nonvolatile out = nonvolatile s ∧
    out.flags.df = false ∧
    Effect s.mem.read out.mem.read (s.mem.readSize .q) (out.mem.readSize .q) (key s) (dst s) (size s) ∧
    (∀ p, outside p (s.regs.rsp.toNat-712) 712 → counterFree s p → dstFree s p →
      out.mem.read p = s.mem.read p)

def Calls (win : Bool) (base : Val) :=
  ∀ s t, Entry win base s → Entry win base t → Public s t →
    ∃ before body after u v, CallRun win base s before body after u ∧ CallRun win base t before body after v

end Quic.Random.X86_64
