import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PCAdmission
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

theorem PCStart.execute (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (z : PCEnv a d) :
    ∃ es t, PCRun a (d.load .persistent) s es t ∧ es.length ≤ 25 ∧
      PersistentCongestion.X86_64.NormalReturn s t ∧
      t.mem = PersistentCongestion.X86_64.referenceMemory s := by
  have entry := h.core e z
  obtain ⟨t,run,mem,ret,bound⟩ := PersistentCongestion.X86_64.observes _ _ entry
  have raw : pcRaw (d.load .persistent) s t :=
    ⟨pc_fetched_path run (pc_away e z (PersistentCongestion.X86_64.addresses (d.load .persistent).actualEntry s) rfl _),
      ret.1.trans (h.ret e d)⟩
  refine ⟨_,t,⟨entry,?_,?_,h.summary e valid ne,rfl,run,raw⟩,bound,ret,mem⟩
  · have conn : PersistentCongestion.X86_64.conn s = connection a := h.conn
    rw [conn];exact h.linked e z
  · rw [pc_return];exact h.ret e d

theorem PCRun.raw {es} (h : PCRun a l s es t) : pcRaw l s t := h.2.2.2.2.2.2

end Quic.DetectLoss.Machine.X86_64
