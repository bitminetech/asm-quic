import Expected.QuicPacketBuildRISCV64ZeroImage
import Proofs.QuicPacketBuildZeroFacts
import Proofs.QuicPacketBuildRISCV64ZeroUnique
import Proofs.QuicZeroRISCV64Baseline
import Proofs.QuicPacketBuildRISCV64ZeroSetup

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)



def clearKey (a : Invocation) :=
  zeroKey .linuxRV a.b a.calls

def zeroEvents (a : Invocation) :=
  Quic.Zero.RISCV64.traceAt (clearKey a)

structure AtZero (a : Invocation) (s : RAMMachine) : Prop where
  frame : CallFrame a s
  amount : wordAt (bytes a s) (cell .linuxRV a.b (countSlot .linuxRV)) = 160
  pc : s.regs.get? .PC = some (a.b.child .clear)
  sp : HasWord s 2 (childSP .linuxRV a.b)
  destination : HasWord s 10 (a.b.packet)
  size : HasWord s 11 (cell .linuxRV a.b (countSlot .linuxRV))
  link : s.regs.get? .x1 = some (continuation (a.calls (zeroSite .linuxRV)))

def zeroInput (a : Invocation) (s : RAMMachine) :
    Quic.Zero.RISCV64.Input :=
  ⟨⟨a.b.child .clear,(clearKey a).dst,cell .linuxRV a.b (countSlot .linuxRV),s⟩,
    mapping a s,a.physical,childSP .linuxRV a.b⟩

theorem zero_amount (e : Loaded l a) (k : AtZero a s) :
    (zeroInput a s).call.remaining (mapping a s) = 160 :=
  (mappedWord (a := a) (s := s) (subvalid e.geometry.stack (countArea e.geometry)) rfl).trans k.amount

theorem zero_length (e : Loaded l a) (k : AtZero a s) :
    ((zeroInput a s).call.remaining (mapping a s)).toNat = 160 := by
  rw [zero_amount e k];rfl

theorem zero_key (e : Loaded l a) (k : AtZero a s) :
    Quic.Zero.RISCV64.key (a.calls (zeroSite .linuxRV)) (zeroInput a s) = clearKey a := by
  change (⟨a.b.child .clear,(clearKey a).dst,cell .linuxRV a.b (countSlot .linuxRV),
    childSP .linuxRV a.b,continuation (a.calls (zeroSite .linuxRV)),((zeroInput a s).call.remaining (mapping a s)).toNat⟩ :
    Zero.Registered.Public) = _
  rw [zero_length e k]
  rfl

theorem zero_geometry (e : Loaded l a) (k : AtZero a s) (z : ZeroImage a) :
    Zero.Registered.EntryGeometry .linuxRV (clearKey a) :=
  zeroGeometry e.geometry a.calls z.valid z.record

end Quic.PacketBuild.RISCV64
