import Proofs.QuicPersistentCongestionRISCV64Equal
import Expected.QuicDetectLossRISCV64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64PCLaunch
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

open Quic.StreamAcked.Registered (Path)

theorem pcRaw_unique {u : RAMMachine} (first : pcRaw l s t) (second : pcRaw l s u) : t = u := by
  refine Path.unique ?_ first.1 second.1 (fun _ h => h.1 first.2) (fun _ h => h.1 second.2)
  rintro _ _ _ ⟨_,one⟩ ⟨_,two⟩
  rw [one] at two
  cases two
  rfl

private theorem pc_observed {s : RAMMachine} {base : Address} {ev}
    (h : PersistentCongestion.RISCV64.observeAt base s = some ev) :
    s.regs.get? .PC = some ev.1 := by
  unfold PersistentCongestion.RISCV64.observeAt at h
  cases pc : s.regs.get? .PC with
  | none => simp [pc] at h
  | some a =>
    simp only [pc,Option.bind_some,Option.pure_def,Bind.bind,Option.bind] at h
    split at h <;> repeat' first | split at h | cases h
    all_goals rfl

theorem pc_fetched_path {es : List CCLost.TraceEvent}
    (run : PersistentCongestion.RISCV64.Fetched l.actualEntry s es t)
    (away : ∀ ev ∈ es, ev.1 ≠ continuation l) : Path (pcOne l) s t := by
  induction run with
  | done => exact .refl _
  | next obs step _ ih =>
    refine .next ⟨?_,step⟩ (ih (fun ev m => away ev (List.mem_cons_of_mem _ m)))
    rw [pc_observed obs]
    exact fun eq => away _ List.mem_cons_self (Option.some.inj eq)

open Quic.PersistentCongestion.Baseline (footprint)
open Quic.PersistentCongestion (Addresses controls trace)
theorem pc_away (e : Loaded l a) (code : PCEnv a d) (ad : Addresses)
    (base : ad.base = (d.load .persistent).actualEntry) (c : PersistentCongestion.PublicControls) :
    ∀ ev ∈ trace .rv ad c, ev.1 ≠ continuation (d.load .persistent) := by
  intro ev member eq
  obtain ⟨off,_,insideCode⟩ := (footprint _ _ _ ev member).1
  have width : 0 < PersistentCongestion.Baseline.fetchWidth .rv off := by
    unfold PersistentCongestion.Baseline.fetchWidth
    split <;> decide
  obtain ⟨i,hi,pos⟩ := insideCode 0 width
  change CCLost.relativeAddress ev.1 0 = _ at pos
  simp only [CCLost.relativeAddress,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,base,eq] at pos
  have hit := offset_in code.installed.valid
    (show inside (pcCode (d.load .persistent)) (d.load .persistent).actualEntry 132
      from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rw [← pos] at hit

  exact code.installed.caller _ ((bound_calls e d).within .persistent) hit

end Quic.DetectLoss.Machine.RISCV64
