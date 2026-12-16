import Proofs.QuicPersistentCongestionARM64Equal
import Expected.QuicDetectLossARM64PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostARM64Baseline
import Expected.QuicDetectLossARM64CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossARM64PCLaunch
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

open Quic.StreamAcked.Registered (Path)

theorem pcRaw_unique {u : State} (first : pcRaw l s t) (second : pcRaw l s u) : t = u := by
  refine Path.unique ?_ first.1 second.1 (fun _ h => h.1 first.2) (fun _ h => h.1 second.2)
  rintro _ _ _ ⟨_,_,i,one,rfl⟩ ⟨_,_,j,two,rfl⟩
  cases Option.some.inj (one.symm.trans two)
  rfl

theorem pc_fetched_path {es : List CCLost.TraceEvent}
    (run : PersistentCongestion.ARM64.Fetched (PersistentCongestion.ARM64.program l.actualEntry) s es t)
    (away : ∀ ev ∈ es, ev.1 ≠ continuation l) : Path (pcOne l) s t := by
  induction run with
  | done => exact .refl _
  | next live fetch _ ih =>
    exact .next ⟨away _ List.mem_cons_self,live,_,fetch,rfl⟩
      (ih (fun ev m => away ev (List.mem_cons_of_mem _ m)))

open Quic.PersistentCongestion.Baseline (footprint)
open Quic.PersistentCongestion (Addresses controls trace)
theorem pc_away (e : Loaded l a) (code : PCEnv a d) (ad : Addresses)
    (base : ad.base = (d.load .persistent).actualEntry) (c : PersistentCongestion.PublicControls) :
    ∀ ev ∈ trace .arm ad c, ev.1 ≠ continuation (d.load .persistent) := by
  intro ev member eq
  obtain ⟨off,_,insideCode⟩ := (footprint _ _ _ ev member).1
  have width : 0 < PersistentCongestion.Baseline.fetchWidth .arm off := by
    unfold PersistentCongestion.Baseline.fetchWidth
    split <;> decide
  obtain ⟨i,hi,pos⟩ := insideCode 0 width
  change CCLost.relativeAddress ev.1 0 = _ at pos
  simp only [CCLost.relativeAddress,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,base,eq] at pos
  have hit := offset_in code.installed.valid
    (show inside (pcCode (d.load .persistent)) (d.load .persistent).actualEntry 108
      from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi
  rw [← pos] at hit

  exact code.installed.caller _ ((bound_calls e d).within .persistent) hit

end Quic.DetectLoss.Machine.ARM64
