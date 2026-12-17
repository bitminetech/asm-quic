import Expected.QuicStreamNewX86Program
import Expected.QuicStreamNewExecution
import Expected.QuicAllocSlotX86
import Expected.QuicConnIndexX86
import Expected.QuicStreamIndexX86

namespace Quic.StreamNew.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamNew.Registered

def fetchAt (k : Part) (base : Address) (s : Cpu) : Option Instr :=
  match k with
  | .wrapper => fetch base (s.rip - base).toNat s
  | .alloc => Quic.AllocSlot.X86_64.fetch base s
  | .conn => Quic.ConnIndex.X86_64.fetch base s
  | .index => Quic.StreamIndex.X86_64.fetch base s

def observation (k : Part) (base : Address) (s : Cpu) (i : Instr) : Event :=
  match k with
  | .alloc => allocation (Quic.AllocSlot.X86_64.observe base (s.rip - base).toNat s)
  | _ => observe s i

def engine : Engine Cpu where
  pc s := some s.rip
  instruction k base s e u :=
    s.ms = none ∧ ∃ i, fetchAt k base s = some i ∧
      e = observation k base s i ∧ u = step i s

end Quic.StreamNew.X86_64
