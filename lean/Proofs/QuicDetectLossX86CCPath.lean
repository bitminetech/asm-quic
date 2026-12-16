import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86CCLaunch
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

open Quic.StreamAcked.Registered (Path)

theorem ccRaw_unique {u : Cpu} (first : ccRaw l s t) (second : ccRaw l s u) : t = u := by
  refine Path.unique ?_ first.1 second.1 (fun _ h => h.1 first.2) (fun _ h => h.1 second.2)
  rintro _ _ _ ⟨_,_,i,one,rfl⟩ ⟨_,_,j,two,rfl⟩
  cases Option.some.inj (one.symm.trans two)
  rfl

theorem cc_fetched_path {es : List CCLost.TraceEvent}
    (run : CCLost.X86_64.Fetched l.actualEntry s es t)
    (away : ∀ ev ∈ es, ev.1 ≠ continuation l) : Path (ccOne l) s t := by
  induction run with
  | done => exact .refl _
  | next live fetch _ ih =>
    exact .next ⟨away _ List.mem_cons_self,live,_,fetch,rfl⟩
      (ih (fun ev m => away ev (List.mem_cons_of_mem _ m)))

theorem cc_away (e : Loaded l a) (code : CCEnv a d) :
    ∀ ev ∈ CCLost.X86_64.expectedTrace (d.load .congestion).actualEntry s,
      ev.1 ≠ continuation (d.load .congestion) := by
  have apart (j : Nat) (fit : j < 62) :
      CCLost.relativeAddress (d.load .congestion).actualEntry j ≠ continuation (d.load .congestion) := by
    intro eq
    have hit := offset_in code.installed.valid
      (show inside (ccCode (d.load .congestion)) (d.load .congestion).actualEntry 62
        from ⟨Nat.le_refl _,Nat.le_refl _⟩) fit
    unfold CCLost.relativeAddress at eq
    rw [eq] at hit
    exact code.installed.caller _ ((bound_calls e d).within .congestion) hit
  intro ev m
  unfold CCLost.X86_64.expectedTrace at m
  dsimp only at m
  repeat' split at m
  all_goals
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,false_or] at m
    repeat' (rcases m with m | m)
    all_goals exact apart _ (by decide)

end Quic.DetectLoss.Machine.X86_64
