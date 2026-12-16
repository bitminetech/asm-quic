import Proofs.QuicDetectLossX86TimingRun
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

structure Seeds (a : Invocation os) (mem : Mem) : Prop where
  cutoff : mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : mem.readSize .q (slot (buffers a) 24) = 0
  cursor : mem.readSize .q (slot (buffers a) 8) = 0
  first : mem.readSize .q (slot (buffers a) 80) = 0
  last : mem.readSize .q (slot (buffers a) 88) = 0
  span : mem.readSize .q (slot (buffers a) 96) = 0
  remaining : mem.readSize .q (slot (buffers a) 72) = 0
  ack : mem.readSize .q (slot (buffers a) 16) = largest a

structure Initialized (a : Invocation os) (s : Cpu) (off : Nat) : Prop extends ClockState a s off where
  delay : s.regs.r13 = delayW a.input.x
  seeds : Seeds a s.mem

def seedWords (a : Invocation os) (before : Mem) :=
  let p := buffers a
  let m1 := before.writeSize .q (slot p 0) (cutoffW a.input.x)
  let m2 := m1.writeSize .q (slot p 24) (0)
  let m3 := m2.writeSize .q (slot p 8) (0)
  let m4 := m3.writeSize .q (slot p 80) (0)
  let m5 := m4.writeSize .q (slot p 88) (0)
  let m6 := m5.writeSize .q (slot p 96) (0)
  let m7 := m6.writeSize .q (slot p 72) (0)
  m7

theorem seed_effect (e : Loaded l a) (h : WithCutoff a s) :
    Spills (buffers a) a.initial (seedWords a s.mem) ∧
    MemoryFrame ((buffers a).stackWrite os.profile).Contains s.mem (seedWords a s.mem) ∧
    Seeds a (seedWords a s.mem) := by
  have g := e.geometry
  refine ⟨?_,?_,?_⟩
  · unfold seedWords
    exact ((((((h.saved.stackPut g 0 (by decide) (cutoffW a.input.x)).stackPut g 24 (by decide) (0)).stackPut g 8 (by decide) (0)).stackPut g 80 (by decide) (0)).stackPut g 88 (by decide) (0)).stackPut g 96 (by decide) (0)).stackPut g 72 (by decide) (0)
  · dsimp only [seedWords]
    refine MemoryFrame.trans ?_ (scratch_frame g _ 72 (by decide) (0))
    refine MemoryFrame.trans ?_ (scratch_frame g _ 96 (by decide) (0))
    refine MemoryFrame.trans ?_ (scratch_frame g _ 88 (by decide) (0))
    refine MemoryFrame.trans ?_ (scratch_frame g _ 80 (by decide) (0))
    refine MemoryFrame.trans ?_ (scratch_frame g _ 8 (by decide) (0))
    refine MemoryFrame.trans ?_ (scratch_frame g _ 24 (by decide) (0))
    exact scratch_frame g _ 0 (by decide) (cutoffW a.input.x)
  · constructor <;> dsimp only [seedWords]
    · rw [scratch_keep g _ 72 0 (by decide) (by decide) (by decide),
          scratch_keep g _ 96 0 (by decide) (by decide) (by decide),
          scratch_keep g _ 88 0 (by decide) (by decide) (by decide),
          scratch_keep g _ 80 0 (by decide) (by decide) (by decide),
          scratch_keep g _ 8 0 (by decide) (by decide) (by decide),
          scratch_keep g _ 24 0 (by decide) (by decide) (by decide),
          scratch_written g _ 0 (by decide)]
    · rw [scratch_keep g _ 72 24 (by decide) (by decide) (by decide),
          scratch_keep g _ 96 24 (by decide) (by decide) (by decide),
          scratch_keep g _ 88 24 (by decide) (by decide) (by decide),
          scratch_keep g _ 80 24 (by decide) (by decide) (by decide),
          scratch_keep g _ 8 24 (by decide) (by decide) (by decide),
          scratch_written g _ 24 (by decide)]
    · rw [scratch_keep g _ 72 8 (by decide) (by decide) (by decide),
          scratch_keep g _ 96 8 (by decide) (by decide) (by decide),
          scratch_keep g _ 88 8 (by decide) (by decide) (by decide),
          scratch_keep g _ 80 8 (by decide) (by decide) (by decide),
          scratch_written g _ 8 (by decide)]
    · rw [scratch_keep g _ 72 80 (by decide) (by decide) (by decide),
          scratch_keep g _ 96 80 (by decide) (by decide) (by decide),
          scratch_keep g _ 88 80 (by decide) (by decide) (by decide),
          scratch_written g _ 80 (by decide)]
    · rw [scratch_keep g _ 72 88 (by decide) (by decide) (by decide),
          scratch_keep g _ 96 88 (by decide) (by decide) (by decide),
          scratch_written g _ 88 (by decide)]
    · rw [scratch_keep g _ 72 96 (by decide) (by decide) (by decide),
          scratch_written g _ 96 (by decide)]
    · rw [scratch_written g _ 72 (by decide)]
    · rw [scratch_keep g _ 72 16 (by decide) (by decide) (by decide),
          scratch_keep g _ 96 16 (by decide) (by decide) (by decide),
          scratch_keep g _ 88 16 (by decide) (by decide) (by decide),
          scratch_keep g _ 80 16 (by decide) (by decide) (by decide),
          scratch_keep g _ 8 16 (by decide) (by decide) (by decide),
          scratch_keep g _ 24 16 (by decide) (by decide) (by decide),
          scratch_keep g _ 0 16 (by decide) (by decide) (by decide)];exact h.number

end Quic.DetectLoss.Machine.X86_64
