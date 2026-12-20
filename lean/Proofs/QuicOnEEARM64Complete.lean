import Expected.QuicOnEEARM64Admitted
import Proofs.QuicOnEEARM64Handler

namespace Quic.OnEE.ARM64
open Quic.Baseline Quic.OnEE.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire PublicWire PublicContext)
open Quic.TPRead.Registered (context state prefix_state priorMax)

variable {r : ReaderPlan os.profile} {lo : Address} {xs ys : Wire}
  {t u : Arm64.State} {d : Invocation os} {log : ReaderLog} {n : Nat}

theorem pairedRuns {k : Load os.profile} (e : Admitted l a r) (f : Admitted k d r)
    (layout : a.b = d.b)
    (ctx : PublicContext (context (priorRecord a)) (context (priorRecord d)))
    (pub : PublicMessage (context (priorRecord a)) (context (priorRecord d)) (message a) (message d))
    (tx : (state (priorRecord a)).txMax = (state (priorRecord d)).txMax) :
    ∃ (es : List (Observation HandlerTrace)) (code : Nat) (v w : Arm64.State),
      Complete a r es code v ∧ Complete d r es code w ∧
      cost steps es ≤ 340 * (message a).length + 1050 := by
  obtain ⟨s,run,left⟩ := parseRun e.loaded e.decoder e.protocol (readerChildren a r)
  obtain ⟨t,run',right⟩ := parseRun f.loaded f.decoder f.protocol (readerChildren d r)
  change scanned a s (pointer a.b.start (selection a.b.start (message a))) (parameters (message a)) at left
  change scanned d t (pointer d.b.start (selection d.b.start (message d))) (parameters (message d)) at right
  have pointerEq : pointer d.b.start (selection d.b.start (message d)) = pointer a.b.start (selection a.b.start (message a)) := by
    rw [layout,public_selection pub]
  rw [pointerEq] at right
  have logs : partLog os.profile d.b (message d) = partLog os.profile a.b (message a) := by
    rw [partLog,partLog,layout,public_selection pub]
  have pair := public_parameters pub
  generalize ha : parameters (message a) = x at left pair
  generalize hd : parameters (message d) = y at right pair
  cases pair with
  | rejected code =>
    have rhs := closeRejected (r := r) f.loaded run' right hd
    rw [logs] at rhs
    refine ⟨_,code,s,t,closeRejected e.loaded run left ha,rhs,?_⟩
    have := partBound os.profile a.b (message a)
    omega
  | @accepted xs ys wire =>
    change ScanAt a s 468 ⟨true,some xs⟩ _ at left
    obtain ⟨tail,span⟩ := left.deferred xs rfl
    have len : xs.length ≤ (message a).length := span.bounded (bytes a.initial.mem)
    obtain ⟨u,go,call⟩ := launch e.loaded e.reader left
    obtain ⟨u',go',call'⟩ := launch (xs := ys) f.loaded f.reader right
    obtain ⟨es,n,v,w,ok,ok',bound⟩ := Calling.paired e.loaded f.loaded call call' layout ctx wire tx
    obtain ⟨v',lhs⟩ := closeReader e.loaded (run.append go) call ok ha
    obtain ⟨w',rhs⟩ := closeReader f.loaded (run'.append go') call' ok' hd
    have eq : wholeLog os.profile d.b (message d) es = wholeLog os.profile a.b (message a) es := by
      rw [wholeLog,wholeLog,logs,layout]
    rw [eq] at rhs
    refine ⟨_,n,v',w',lhs,rhs,wholeBound _ _ _ ?_⟩
    exact Nat.le_trans bound (by omega)

theorem singleRun (e : Admitted l a r) :
    ∃ (es : List (Observation HandlerTrace)) (code : Nat) (t : Arm64.State),
      Complete a r es code t ∧ cost steps es ≤ 340 * (message a).length + 1050 := by
  obtain ⟨es,n,t,_,ok,_,bound⟩ := pairedRuns e e rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ (.refl _ _) rfl
  exact ⟨es,n,t,ok,bound⟩

end Quic.OnEE.ARM64
