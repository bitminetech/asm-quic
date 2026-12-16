import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCAdmission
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

theorem PCStart.execute (h : PCStart a s) (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (lookup : RecordEnv a d) (z : PCEnv a d) :
    ∃ es t, PCRun a (d.load .persistent) s es t ∧ es.length ≤ 39 ∧
      ∃ c, PCBinding a (d.load .persistent) s c ∧ PersistentCongestion.RISCV64.NormalReturn c t ∧
      t.mem = PersistentCongestion.RISCV64.referenceMemory c := by
  obtain ⟨c,b⟩ := h.core e lookup z
  obtain ⟨t,run,mem,ret,bound⟩ := PersistentCongestion.RISCV64.observes c
  rw [b.base,b.initial] at run
  have raw : pcRaw (d.load .persistent) s t :=
    ⟨pc_fetched_path run (pc_away e z (PersistentCongestion.RISCV64.addresses c) b.base _),
      ret.1.trans (congrArg some b.ret)⟩
  refine ⟨_,t,⟨c,b.initial,b.base,b.conn,b.span,b.map,b.phys,?_,?_,
    h.summary e b valid ne,rfl,run,raw⟩,bound,c,b,ret,mem⟩
  · rw [b.map,b.conn];exact h.linked e
  · rw [pc_return];exact b.ret

theorem PCRun.raw {es} (h : PCRun a l s es t) : pcRaw l s t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,raw⟩ := h
  exact raw

end Quic.DetectLoss.Machine.RISCV64
