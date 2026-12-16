import Proofs.QuicDiscardSpaceRISCV64FreePair
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



structure ResetAt (a : Invocation) (s : RAMMachine) (off : Nat) (m : Bytes) : Prop extends Control a s where
  pc : AtSite a s off
  base : HasWord s 25 (buffers a).state
  connPtr : HasWord s 9 (connection a)
  ptr : HasWord s 19 (pn a)
  timerRegs : TimerRegs s
  ones : (off = 130 ∨ off = 134) → HasWord s 5 (-1)
  view : View (buffers a) (arena a s) m

theorem FreeReturn.reset (h : FreeReturn a .receive s) :
    ResetAt a s 104 (arena a s) :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr,h.timerRegs,(by intro no; omega),fun _ _ => rfl⟩

theorem pto_field (a : Invocation) :
    Field (buffers a) (connection a + 2296) ((req a).connection + 2296) :=
  by
    unfold connection req
    simp only [DropSpaceRecords.decode]
    have f := Input.connField (p := buffers a) (mem := bytes a a.initial) a.input 2296 (by decide) (by decide)
    unfold connIndex at f
    exact f

end Quic.DiscardSpace.Machine.RISCV64
