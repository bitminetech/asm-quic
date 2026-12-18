import Proofs.QuicOnStreamWriteRISCV64ResetMemory

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {i : ResetInput a s} {es : List Event} {out : Bytes}

theorem reset_exit (e : Loaded load a) (k : ResetReady a s)
    (h : Quic.StreamResetLocal.RISCV64.Completed a.calls.reset (resetCall a s i) es t)
    (result : Mirror a.b.extent (view (bytes a t) a.b.state) out)
    : Restorable a (placed a.b (original a) out) t ∧
      t.regs.get? .PC = some (a.b.entry + 216) := by
  obtain ⟨frame,spill⟩ := reset_memory e k h
  have viewAfter : View a.b (bytes a t) (placed a.b (original a) out) := by
    refine View.placed_view e.geometry ?_ result
    intro v hit
    have away : untouched .linuxRV a.b v :=
      ⟨e.geometry.eventApart (by simp) _ hit,fun bad =>
        e.geometry.eventApart (by simp) _ hit (Within.sub
          (Within.stack (b := a.b) (p := .linuxRV) (r := a.b.scratch .linuxRV) ⟨Nat.le_refl _,Nat.le_refl _⟩) bad)⟩
    exact frame.2 v away
  have ret : (a.b.resetBuffers .linuxRV).ret = StreamDrop.Registered.continuation a.calls.reset :=
    (return_sites e.link e.located e.incoming.1).2.2.1
  have g := e.geometry
  refine ⟨?_,?_⟩
  · refine ⟨frame,viewAfter,spill,?_⟩
    have same := h.abi.2.regs .x2 (by simp [StreamResetLocal.RISCV64.LocalScratch,ScratchRegister])
    exact same.symm.trans k.sp
  · have pc := h.path.2.2
    rw [← ret] at pc
    exact pc

end Quic.OnStreamWrite.RISCV64
