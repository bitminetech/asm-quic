import Proofs.QuicRecvPNX86Steps

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Linked (addr)

def wrapperEvent (base : Address) (off width : Nat) (read write : Option (Address × Nat)) : Access :=
  ⟨addr base off, addr base off, width, read, write⟩

def instruction (base : Address) (off width : Nat) : Access := wrapperEvent base off width none none
def readWordEvent (base : Address) (off width : Nat) (a : Address) : Access :=
  wrapperEvent base off width (some (a,8)) none
def writeWordEvent (base : Address) (off width : Nat) (a : Address) : Access :=
  wrapperEvent base off width none (some (a,8))
def updateWordEvent (base : Address) (off width : Nat) (a : Address) : Access :=
  wrapperEvent base off width (some (a,8)) (some (a,8))

set_option hygiene false in
macro "observe_word" : tactic => `(tactic| (
  simp only [row, Fin.getElem_fin, receiverEncodings, List.getElem_cons_zero, List.getElem_cons_succ, observe, instruction,
    readWordEvent, writeWordEvent, updateWordEvent, wrapperEvent, Ea.addr, Ea.offset, Cpu.getReg, Regs.get,
    BitVec.add_zero, Bool.false_eq_true, if_false]))

end Quic.RecvPN.X86_64
