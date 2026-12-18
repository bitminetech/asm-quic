import Proofs.QuicRecordSentCopyFacts
import Proofs.QuicRecordSentRISCV64EnterCopy

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.Copy.Registered (EntryGeometry)
open Quic.StreamFree.Registered (subinside)

def payload (a : Invocation) := a.b.copyBuffers .linuxRV a.x

theorem copy_geometry (e : Loaded load a) :
    EntryGeometry .linuxRV (payload a) :=
  (e.geometry.copyGrant e.input).geometry

theorem copy_ret (e : Loaded load a) : (payload a).returnPC = continuation a.calls.copy :=
  copyReturn e.located e.link e.incoming.1 a.x

theorem copy_sp (a : Invocation) :
    (payload a).stack = frameBase a.b := by
  change a.b.childSP .linuxRV = _
  rw [Buffers.childSP,frame_eq]
  change a.b.fp _ - 0 = _ <;> bv_omega


def copyInput (a : Invocation) (s : RAMMachine) : Quic.Copy.RISCV64.Input :=
  ⟨⟨a.b.copy,(payload a).dst,(payload a).src,a.b.length .linuxRV,s⟩,
    mapping a s,a.physical,frameBase a.b⟩

theorem copy_amount (e : Loaded load a) (k : CopyReady a s) :
    (copyInput a s).call.remaining (mapping a s) = BitVec.ofNat 64 a.x.refBytes :=
  (mappedWord (a := a) (s := s) (length_cell e.geometry).fit rfl).trans k.amount

theorem copy_key (e : Loaded load a) (k : CopyReady a s) :
    Quic.Copy.RISCV64.key a.calls.copy (copyInput a s) = payload a := by
  have amount := congrArg BitVec.toNat (copy_amount e k)
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.input.smallCount] at amount
  change (⟨a.b.copy,(payload a).dst,(payload a).src,a.b.length .linuxRV,frameBase a.b,
    continuation a.calls.copy,((copyInput a s).call.remaining (mapping a s)).toNat⟩ :
    Copy.Registered.Public) = _
  rw [amount,← copy_ret e,← copy_sp]
  rfl

end Quic.RecordSent.RISCV64
