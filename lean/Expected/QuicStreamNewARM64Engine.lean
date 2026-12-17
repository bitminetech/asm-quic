import Expected.QuicStreamNewARM64Program
import Expected.QuicStreamNewExecution
import Expected.QuicAllocSlotARM64
import Expected.QuicConnIndexARM64
import Expected.QuicStreamIndexARM64

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamNew.Registered

def code : Part → Address → Program
  | .wrapper => program
  | .alloc => Quic.AllocSlot.ARM64.program
  | .conn => Quic.ConnIndex.ARM64.program
  | .index => Quic.StreamIndex.ARM64.program

def lookupEvent (store : Nat) (s : State) (site : Nat) : Event :=
  ⟨s.pc, 4, if site = 0 then [(.read, reg s 1, 8)]
    else if site = 1 then [(.read, reg s 0, 8)]
    else if site = store then [(.write, reg s 2, 8)] else []⟩

def observation (k : Part) (base : Address) (s : State) : Event :=
  let site := (s.pc - base).toNat / 4
  match k with
  | .wrapper => observe base site s
  | .alloc => allocation (Quic.AllocSlot.ARM64.observe base site s)
  | .index => lookupEvent 7 s site
  | .conn => lookupEvent 7 s site

def engine : Engine State where
  pc s := some s.pc
  instruction k base s e u :=
    Step (code k base) s u ∧ e = observation k base s

end Quic.StreamNew.ARM64
