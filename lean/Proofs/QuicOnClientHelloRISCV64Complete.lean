import Expected.QuicOnClientHelloRISCV64Admitted
import Proofs.QuicOnClientHelloRISCV64Handler

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire PublicWire PublicContext)
open Quic.TPRead.Registered (context state prefix_state priorMax)

variable {r : ReaderPlan .linuxRV} {lo : Address} {xs ys : Wire}
  {t u : RAMMachine} {d : Invocation} {log : ReaderLog} {n : Nat}

theorem pairedRuns {k : Load .linuxRV} (e : Admitted l a r) (f : Admitted k d r)
    (layout : a.b = d.b) (sent : retry a = retry d)
    (ctx : PublicContext (context (priorRecord a)) (context (priorRecord d)))
    (pub : PublicMessage (context (priorRecord a)) (context (priorRecord d)) (message a) (message d))
    (tx : (state (priorRecord a)).txMax = (state (priorRecord d)).txMax) :
    ∃ (es : List (Observation HandlerTrace)) (code : Nat) (v w : RAMMachine),
      Complete a r es code v ∧ Complete d r es code w ∧
      cost steps es ≤ 376 * (message a).length + 1412 := by
  obtain ⟨path,head,other,plan,plan',pair⟩ := pairedFront pub
  obtain ⟨s,run,left⟩ := prepareRun e.loaded e.room e.decoder e.octet e.protocol e.signature
    (readerChildren a r) plan
  obtain ⟨t,run',right⟩ := prepareRun f.loaded f.room f.decoder f.octet f.protocol f.signature
    (readerChildren d r) plan'
  let first := preparationLog .linuxRV a.b ReaderLog (retry a) (message a) path head
  change Route engine .linuxRV a.b (children a r) first a.initial s at run
  have logs : preparationLog .linuxRV d.b ReaderLog (retry d) (message d) path other = first := by
    unfold first
    rw [layout,sent,preparePublic pub pair]
  change Route engine .linuxRV d.b (children d r)
    (preparationLog .linuxRV d.b ReaderLog (retry d) (message d) path other) d.initial t at run'
  rw [logs] at run'
  have front : cost steps first ≤ 136 * (message a).length + 874 := by
    rw [charge_eq]
    exact prepareCost plan .linuxRV a.b (retry a) readerCost
  have pointerEq : HeaderDecision.position d.b other = HeaderDecision.position a.b head := by
    rw [layout,pair.position]
  rw [pointerEq] at right
  have both := public_prepare pub (retry a)
  have eq : prepare (retry a) (message d) = prepare (retry d) (message d) := by rw [sent]
  rw [eq] at both
  generalize ha : prepare (retry a) (message a) = x at left both
  generalize hd : prepare (retry d) (message d) = y at right both
  cases both with
  | rejected code =>
    exact ⟨first,code,s,t,closeRejected e.loaded run left ha,closeRejected f.loaded run' right hd,by omega⟩
  | @accepted x y related =>
    obtain ⟨sel,xs⟩ := x
    obtain ⟨sel',ys⟩ := y
    change Selected l a s (HeaderDecision.position a.b head) xs sel at left
    change Selected k d t (HeaderDecision.position a.b head) ys sel' at right
    obtain ⟨tail,span⟩ := left.data
    have len : xs.length ≤ (message a).length := span.bounded (bytes a a.initial)
    obtain ⟨u,go,call,held⟩ := launch e.loaded e.reader left
    obtain ⟨u',go',call',held'⟩ := launch f.loaded f.reader right
    obtain ⟨es,n,v,w,ok,ok',bound⟩ := Calling.paired e.loaded f.loaded call call' layout ctx related.2 tx
    obtain ⟨v',lhs⟩ := closeReader e.loaded (run.append go) call held ok ha
    obtain ⟨w',rhs⟩ := closeReader f.loaded (run'.append go') call' held' ok' hd
    have same : wholeLog d.b first es n = wholeLog a.b first es n := by rw [layout]
    rw [same] at rhs
    refine ⟨_,n,v',w',lhs,rhs,wholeBound a.b _ front ?_⟩
    exact Nat.le_trans bound (by omega)

theorem singleRun (e : Admitted l a r) :
    ∃ (es : List (Observation HandlerTrace)) (code : Nat) (t : RAMMachine),
      Complete a r es code t ∧ cost steps es ≤ 376 * (message a).length + 1412 := by
  obtain ⟨es,n,t,_,ok,_,bound⟩ := pairedRuns e e rfl rfl ⟨rfl,rfl,rfl,rfl,rfl⟩ (.same rfl rfl) rfl
  exact ⟨es,n,t,ok,bound⟩

end Quic.OnClientHello.RISCV64
