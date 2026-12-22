import Expected.QuicSendVNX86Entry
import Expected.QuicSendVNKey

namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Action.Registered (InstructionEvent)

def launch (s t : Cpu) : Quic.Action.X86_64.Input :=
  ⟨t,(data s).extent,fun a => canonical a,fun a => canonical a,fun a => canonical a⟩

def Offered (base : Val) (s : Cpu) (start : List Event) (child : List InstructionEvent) (u : Cpu) :=
  ∃ t, Path base s start t ∧
    Quic.Action.X86_64.Executes (actionPC base) (base+74) (launch s t) child t u

def Exit (s t : Cpu) :=
  t.regs.rsp = s.regs.rsp+8 ∧ t.rip = returnPC s ∧ t.ms = none ∧
  nonvolatile t = nonvolatile s ∧ t.flags.df = false ∧
  Effect s.mem.read t.mem.read (s.mem.readSize .q) (t.mem.readSize .q) (pointers s) (stackFree s)

end Quic.SendVN.X86_64
