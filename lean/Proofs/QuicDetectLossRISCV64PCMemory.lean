import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCExecute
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {off : Nat}

theorem PCStart.memory (h : PCStart a s) (e : Loaded l a) {child : Load .linuxRV} {c : PersistentCongestion.RISCV64.Entry} (b : PCBinding a child s c)
    (mem : t.mem = PersistentCongestion.RISCV64.referenceMemory c) :
    RetainsRAM s t ∧ (∀ b, a.footprint b → s.mem[b]? = t.mem[b]?) ∧
    MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a t) ∧
    View (buffers a) (arena a t) (pcResult (arena a s) a.input.c a.input.x) := by
  obtain ⟨state,value⟩ := h.values e b
  unfold PersistentCongestion.RISCV64.referenceMemory at mem
  rw [state,value,b.initial,b.phys] at mem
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
    have same := bytes_mem_congr (a := a) (s := t) (t := s) mem
    refine ⟨(by intro i hi; rw [mem]; exact hi),(fun b _ => by rw [mem]),?_,?_⟩
    · rw [same];exact fun _ _ => rfl
    · unfold arena;rw [same];exact fun _ _ => rfl

end Quic.DetectLoss.Machine.RISCV64
