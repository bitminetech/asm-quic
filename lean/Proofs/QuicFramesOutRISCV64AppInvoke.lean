import Proofs.QuicFramesOutRISCV64AppSetup
import Proofs.QuicFramesOutRISCV64AppMove
import Proofs.QuicFramesOutRISCV64AppPhase
import Proofs.QuicFramesOutRISCV64ThroughPing

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}


noncomputable def appBody (α : Type) (a : Invocation) (es : AppLog) :
    List (Observation (Sum AppLog α)) :=
  (appSetupLog a.b).map Observation.step ++
    ([.step (callEvent a.b .application)] ++
    ([.nested .application (.inl es)] ++ (appMoveLog a.b).map Observation.step))

theorem invokeApp (e : Loaded l a) (z : AppImage a d) (rest : Children RAMMachine)
    (h : Live l a s 810 q) (fixed : FixedGate a.b q.app.gate)
    (unseen : ∀ i, q.app.changed i = none) (go : a.b.space = 2 ∧ a.b.phase = 2) :
    ∃ es t, Route engine .linuxRV a.b (appChildren a d rest) (appBody rest.Log a es) s t ∧
      AppObserved a d q es ∧ Live l a t 854 (afterApp a.b (bytes a a.initial) q) ∧
      FixedGate a.b (afterApp a.b (bytes a a.initial) q).app.gate := by
  obtain ⟨active,m,bank,data⟩ := h
  obtain ⟨u,prep,act,staged,ar,req,pkt,out,rep⟩ := appSetup e active bank data
  obtain ⟨path,arrived⟩ := launch .application e act staged z.aligned
  let v := callStep l.actualEntry (callOffset .application) (a.b.child .application) u
  have ready : AtApp a m q v := ⟨arrived,ar.callKeep (by decide),req.callKeep (by decide),pkt.callKeep (by decide),out.callKeep (by decide),rep.callKeep (by decide),data,fixed,unseen⟩
  obtain ⟨es,w,run,seen,done⟩ := ready.run e z rest
  have back := appBack act e ready done
  obtain ⟨saved,after,stable⟩ := ready.result e go done
  obtain ⟨t,move,same,fin⟩ := appMove e back done.reply.report
  refine ⟨es,t,.append (.block prep (appSetupScope e)) (.append (.block path (callScope e .application))
    (.append run (.block move (appMoveScope e)))),seen,⟨?_,(bytes a w),?_,after⟩,stable⟩
  · simpa only [afterApp,List.length_append] using fin
  · rw [bytes_mem_congr same]
    exact saved

end Quic.FramesOut.RISCV64
