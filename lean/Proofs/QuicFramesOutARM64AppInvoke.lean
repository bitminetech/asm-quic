import Proofs.QuicFramesOutARM64AppSetup
import Proofs.QuicFramesOutARM64AppMove
import Proofs.QuicFramesOutARM64AppPhase
import Proofs.QuicFramesOutARM64ThroughPing

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}


noncomputable def appBody (α : Type) (a : Invocation os) (es : AppLog) :
    List (Observation (Sum AppLog α)) :=
  (appSetupLog os.profile a.b).map Observation.step ++
    ([.step (callEvent a.b .application)] ++
    ([.nested .application (.inl es)] ++ (appMoveLog os.profile a.b).map Observation.step))

theorem invokeApp (e : Loaded l a) (z : AppImage a d) (rest : Children Arm64.State)
    (h : Live a s 972 q) (fixed : FixedGate a.b q.app.gate)
    (unseen : ∀ i, q.app.changed i = none) (go : a.b.space = 2 ∧ a.b.phase = 2) :
    ∃ es t, Route engine os.profile a.b (appChildren a d rest) (appBody rest.Log a es) s t ∧
      AppObserved a d q es ∧ Live a t 1028 (afterApp a.b (bytes a.initial.mem) q) ∧
      FixedGate a.b (afterApp a.b (bytes a.initial.mem) q).app.gate := by
  obtain ⟨active,m,bank,data⟩ := h
  obtain ⟨u,prep,act,staged,ar,req,pkt,out,rep⟩ := appSetup e active bank data
  obtain ⟨path,arrived⟩ := launch .application e act staged
  let v := invoke a.b .application u
  have ready : AtApp a m q v := ⟨arrived,ar,req,pkt,out,rep,data,fixed,unseen⟩
  obtain ⟨es,w,run,seen,done⟩ := ready.run e z rest
  have back := appBack act e ready done
  obtain ⟨saved,after,stable⟩ := ready.result e go done
  obtain ⟨t,move,same,fin⟩ := appMove e back done.reply.report
  refine ⟨es,t,.append (.block prep (appSetupScope e)) (.append (.block path (callScope e .application))
    (.append run (.block move (appMoveScope e)))),seen,⟨?_,(bytes w.mem),?_,after⟩,stable⟩
  · simpa only [afterApp,List.length_append] using fin
  · rw [same]
    exact saved

end Quic.FramesOut.ARM64
