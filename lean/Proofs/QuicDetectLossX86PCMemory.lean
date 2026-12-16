import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCExecute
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

theorem PCStart.memory (h : PCStart a s) (e : Loaded l a)
    (mem : t.mem = PersistentCongestion.X86_64.referenceMemory s) :
    MemoryFrame (buffers a).ram.Contains s.mem t.mem ∧
    View (buffers a) (arena a t) (pcResult (arena a s) a.input.c a.input.x) := by
  obtain ⟨state,value⟩ := h.values e
  unfold PersistentCongestion.X86_64.referenceMemory at mem
  have conn : PersistentCongestion.X86_64.conn s = connection a := h.conn
  rw [state,value,conn] at mem
  unfold pcResult
  dsimp only
  split
  · rename_i yes
    rw [if_pos yes] at mem
    exact threeWrites (s := s) (t := t) e
      (a.input.connField 2232 (by decide) (by decide)) (a.input.connField 2248 (by decide) (by decide)) (a.input.connField 2264 (by decide) (by decide))
      _ _ _ mem
  · rename_i no
    rw [if_neg no] at mem
    unfold arena
    rw [mem]
    exact ⟨MemoryFrame.refl _ _,fun _ _ => rfl⟩

end Quic.DetectLoss.Machine.X86_64
