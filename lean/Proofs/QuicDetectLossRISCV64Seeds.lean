import Proofs.QuicDetectLossRISCV64TimingRun
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

structure Seeds (a : Invocation) (mem : Bytes) : Prop where
  first : getLocal (buffers a) mem 32 = 0
  last : getLocal (buffers a) mem 40 = 0
  span : getLocal (buffers a) mem 48 = 0

structure Initialized (a : Invocation) (s : RAMMachine) (off : Nat) : Prop extends ClockState a s off where
  delay : HasWord s 20 (delayW a.input.x)
  cutoff : HasWord s 21 (cutoffW a.input.x)
  latest : HasWord s 24 0
  cursor : HasWord s 22 0
  seeds : Seeds a (bytes a s)

def seedWords (a : Invocation) (before : Bytes) :=
  let p := buffers a
  let m1 := putLocal p before 32 0
  let m2 := putLocal p m1 40 0
  let m3 := putLocal p m2 48 0
  m3

theorem seed_effect (e : Loaded l a) (h : WithCutoff a s) :
    Spills (buffers a) a.initial (seedWords a (bytes a s)) ∧
    MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a s) (seedWords a (bytes a s)) ∧
    Seeds a (seedWords a (bytes a s)) := by
  have g := e.geometry
  refine ⟨?_,?_,?_⟩
  · unfold seedWords
    exact ((h.saved.put g 32 (by decide) (0)).put g 40 (by decide) (0)).put g 48 (by decide) (0)
  · dsimp only [seedWords]
    refine MemoryFrame.trans ?_ (local_frame g _ 48 (by decide) (0))
    refine MemoryFrame.trans ?_ (local_frame g _ 40 (by decide) (0))
    exact local_frame g _ 32 (by decide) (0)
  · constructor <;> dsimp only [seedWords]
    · rw [local_keep g _ 48 32 (by decide) (by decide) (by decide),
          local_keep g _ 40 32 (by decide) (by decide) (by decide),
          local_written g _ 32 (by decide)]
    · rw [local_keep g _ 48 40 (by decide) (by decide) (by decide),
          local_written g _ 40 (by decide)]
    · rw [local_written g _ 48 (by decide)]

end Quic.DetectLoss.Machine.RISCV64
