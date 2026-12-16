import Proofs.QuicCCLostRISCV64Baseline
import Expected.QuicDetectLossRISCV64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64CCLaunch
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

theorem ccRaw_unique {u : RAMMachine} (first : ccRaw l s t) (second : ccRaw l s u) : t = u := by
  refine Path.unique ?_ first.1 second.1 (fun _ h => h.1 first.2) (fun _ h => h.1 second.2)
  rintro _ _ _ ⟨_,one⟩ ⟨_,two⟩
  rw [one] at two
  cases two
  rfl

private theorem cc_observed {s : RAMMachine} {base : Address} {ev}
    (h : CCLost.RISCV64.observeAt base s = some ev) :
    s.regs.get? .PC = some ev.1 := by
  unfold CCLost.RISCV64.observeAt at h
  cases pc : s.regs.get? .PC with
  | none => simp [pc] at h
  | some a =>
    simp only [pc,Option.bind_some,Option.pure_def,Bind.bind,Option.bind] at h
    split at h <;> repeat' first | split at h | cases h
    all_goals rfl

theorem cc_fetched_path {es : List CCLost.TraceEvent}
    (run : CCLost.RISCV64.Fetched l.actualEntry s es t)
    (away : ∀ ev ∈ es, ev.1 ≠ continuation l) : Path (ccOne l) s t := by
  induction run with
  | done => exact .refl _
  | next obs step _ ih =>
    refine .next ⟨?_,step⟩ (ih (fun ev m => away ev (List.mem_cons_of_mem _ m)))
    rw [cc_observed obs]
    exact fun eq => away _ List.mem_cons_self (Option.some.inj eq)

theorem cc_away (e : Loaded l a) (code : CCEnv a d) {c : CCLost.RISCV64.Context} (base : c.p.base = (d.load .congestion).actualEntry) :
    ∀ ev ∈ CCLost.RISCV64.expectedTrace c,
      ev.1 ≠ continuation (d.load .congestion) := by
  have apart (j : Nat) (fit : j < 52) :
      CCLost.relativeAddress (d.load .congestion).actualEntry j ≠ continuation (d.load .congestion) := by
    intro eq
    have hit := offset_in code.installed.valid
      (show inside (ccCode (d.load .congestion)) (d.load .congestion).actualEntry 52
        from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit
    unfold CCLost.relativeAddress at eq
    rw [eq] at hit
    exact code.installed.caller _ ((bound_calls e d).within .congestion) hit
  intro ev m
  unfold CCLost.RISCV64.expectedTrace at m
  rw [base] at m
  dsimp only at m
  repeat' split at m
  all_goals
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or] at m
    repeat' (rcases m with m | m)
    all_goals exact apart _ (by decide)

end Quic.DetectLoss.Machine.RISCV64
