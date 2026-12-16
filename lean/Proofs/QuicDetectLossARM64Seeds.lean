import Proofs.QuicDetectLossARM64TimingRun
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

structure Seeds (a : Invocation os) (mem : Memory) : Prop where
  first : getLocal (buffers a) mem 32 = 0
  last : getLocal (buffers a) mem 40 = 0
  span : getLocal (buffers a) mem 48 = 0

structure Initialized (a : Invocation os) (s : State) (off : Nat) : Prop extends ClockState a s off where
  delay : reg s 22 = delayW a.input.x
  cutoff : reg s 23 = cutoffW a.input.x
  latest : reg s 26 = 0
  cursor : reg s 24 = 0
  seeds : Seeds a s.mem

def seedWords (a : Invocation os) (before : Memory) :=
  let p := buffers a
  let m1 := putLocal p before 32 0
  let m2 := putLocal p m1 40 0
  let m3 := putLocal p m2 48 0
  m3

theorem seed_effect (e : Loaded l a) (h : WithCutoff a s) :
    Spills (buffers a) a.initial (seedWords a s.mem) ∧
    MemoryFrame ((buffers a).stackWrite os.profile).Contains s.mem (seedWords a s.mem) ∧
    Seeds a (seedWords a s.mem) := by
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

end Quic.DetectLoss.Machine.ARM64
