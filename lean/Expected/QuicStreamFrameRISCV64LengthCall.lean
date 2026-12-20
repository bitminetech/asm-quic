import Expected.QuicStreamFrameLength
import Expected.QuicStreamFrameRISCV64Platform
import Expected.QuicVput2RVBaseline

noncomputable section
namespace Quic.StreamFrame.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile Public)

def lengthScope (b : Buffers) (v : Address) (n : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => ∃ pc ∈ [b.child .length,b.child .length+2,b.child .length+6,
      b.child .length+10,b.child .length+14,b.child .length+18,b.child .length+20],
    (v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc+2 ∧ n = 2)
  | .Load .Data => v = localPtr .linuxRV b 40 ∧ n = 8
  | _ => False

structure LengthText (m : LinuxMapping) (s : RAMMachine) (pc : Address) : Prop where
  fetch0 : InitialFetchGranules m s pc 0x6110 0x5693
  fetch2 : InitialFetchGranules m s (pc+2) 0x5693 0x0086
  fetch6 : InitialFetchGranules m s (pc+6) 0xe693 0x0406
  fetch10 : InitialFetchGranules m s (pc+10) 0x8023 0x00d5
  fetch14 : InitialFetchGranules m s (pc+14) 0x80a3 0x00c5
  fetch18 : InitialFetchGranules m s (pc+18) 0x4501 0x8082
  fetch20 : InitialFetchGranules m s (pc+20) 0x8082 0x0013

structure LengthImage (a : Invocation) where
  valid : (lengthCode .linuxRV a.b).Valid
  stack : (a.b.stack .linuxRV).Disjoint (lengthCode .linuxRV a.b)
  aligned : (a.b.child .length).toNat % 4 = 0
  protectedBytes : Nat → Prop
  reserve : ∀ i < 2, ¬ protectedBytes (a.physical (localPtr .linuxRV a.b 48 + BitVec.ofNat 64 i)).toNat
  stable : ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) protectedBytes (lengthScope a.b)
  read : ∀ s, PlatformFrame a s → OrdinaryRead (mapping a s) s (localPtr .linuxRV a.b 40) 8 (.Load .Data)
  fetch : ∀ s, PlatformFrame a s → LengthText (mapping a s) s (a.b.child .length)

def lengthRun (s t : RAMMachine) := (Vput2.RISCV64.retireSteps 7).run s = .ok true t

def lengthChildren (a : Invocation) (rest : Children RAMMachine) :=
  withLength rest lengthRun fun s t key =>
    ∃ c : Vput2.RISCV64Entry.Context, c.state = s ∧ c.mapping = mapping a s ∧
      c.physical0 = a.physical c.output ∧ c.physical1 = a.physical (c.output+1) ∧
      Vput2.RISCV64Entry.LoadedEntry (a.calls (lengthSite .linuxRV)) c (childSP .linuxRV a.b) ∧
      Vput2.RISCV64Entry.publicKey c (childSP .linuxRV a.b) = key ∧
      Vput2.RISCV64Entry.Projected c (childSP .linuxRV a.b) ∧
      Vput2.Contract.Footprint .linuxRV key ∧ lengthRun s t

end Quic.StreamFrame.RISCV64
