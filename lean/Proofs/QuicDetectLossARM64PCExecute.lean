import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PCAdmission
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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {off : Nat}

theorem PCStart.execute (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (z : PCEnv a d) :
    ∃ es t, PCRun a (d.load .persistent) s es t ∧ es.length ≤ 27 ∧
      PersistentCongestion.ARM64.NormalReturn s t ∧
      t.mem = PersistentCongestion.ARM64.referenceMemory s := by
  have entry := h.core e z
  obtain ⟨t,run,mem,ret,bound⟩ := PersistentCongestion.ARM64.observes _ _ entry
  have raw : pcRaw (d.load .persistent) s t :=
    ⟨pc_fetched_path run (pc_away e z (PersistentCongestion.ARM64.addresses (d.load .persistent).actualEntry s) rfl _),
      ret.1.trans (h.ret e d)⟩
  refine ⟨_,t,⟨entry,?_,?_,h.summary e valid ne,rfl,run,raw⟩,bound,ret,mem⟩
  · have conn : PersistentCongestion.ARM64.conn s = connection a := h.conn
    rw [conn];exact h.linked e z
  · rw [pc_return];exact h.ret e d

theorem PCRun.raw {es} (h : PCRun a l s es t) : pcRaw l s t := h.2.2.2.2.2.2

end Quic.DetectLoss.Machine.ARM64
