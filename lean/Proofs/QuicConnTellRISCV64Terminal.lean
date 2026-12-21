import Proofs.QuicConnTellRISCV64Traversal
import Proofs.QuicConnTellReport

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


variable {z : VisitLinks .linuxRV} {j : NoticeSite} {m t : Bytes}
    {slots : List (Nat × Address)} {q : Request} {c : Cursor}
    {xs : List Stream} {tx : Nat → List Nat} {top : StreamFree.Shape}
    {v : RAMMachine}


def Body (a : Invocation) (z : VisitLinks .linuxRV) (s : RAMMachine) (slots : List (Nat × Address))
    (m : Bytes) (q : Request) (c : Cursor) (xs : List Stream) (tx : Nat → List Nat)
    (α : Script) (n : Nat) (choice : Plan) : Prop :=
  ∃ u dst, Segment a z α n s u ∧ Active l a u 504 ∧ Installed .linuxRV a.b dst (bytes a u) slots ∧
    Reported .linuxRV a.b a.calls z m dst q c xs tx choice

theorem Body.prepend {α β : Script} {n d k : Nat} {choice : Plan}
    (after : Body (l := l) a z v slots m q c xs tx β d choice) (before : Segment a z α n s v)
    (bound : n+d ≤ k) : Body (l := l) a z s slots m q c xs tx (.seq α β) k choice := by
  obtain ⟨u,dst,run,post⟩ := after
  exact ⟨u,dst,(before.append run).weaken bound,post⟩

def terminalScript (b : Buffers) (q : Request) (c : Cursor) : Script :=
  let start := Script.steps (endingLog b q c)
  match ending q c with
  | .skip => start
  | .clear => .seq start (.steps (goneLog b))
  | .emit known =>
    let j := if known then NoticeSite.closed else .failed
    .seq start (if 48 ≤ room q c then .seq (.query j) (.notify j c.count q.key.length) else .query j)

def terminalPlan (q : Request) (c : Cursor) : Plan :=
  match ending q c with
  | .skip => .idle
  | .clear => .silent
  | .emit k => if 48 ≤ room q c then .finish k else .idle

theorem terminal (e : Loaded l a) (image : Images a z) (act : Active l a s 312)
    (input : Inputs a.b m xs tx) (rq : readRequest a.b m = q) (cur : readCursor a.b m = c)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (space : Space .linuxRV slots) :
    Body (l := l) a z s slots m q c xs tx (terminalScript a.b q.mask c) 1352 (terminalPlan q c) := by
  obtain ⟨u,gate,au,mem⟩ := endingPath e act (bank.gates e.geometry rq cur)
  have gateRun := Segment.steps (z := z) gate (endingScope e q c) (endingLength _ _ _)
  rw [← mem] at bank
  have same : terminalScript a.b q.mask c = terminalScript a.b q c := by
    have key : q.mask.key.length = q.key.length := by simp [Request.mask]
    unfold terminalScript
    rw [show ending q.mask c = ending q c from rfl,show endingLog a.b q.mask c = endingLog a.b q c from rfl,
      show room q.mask c = room q c from rfl,key]
  rw [same]
  unfold terminalScript terminalPlan
  dsimp only
  unfold endingPC at au
  cases eq : ending q c with
  | skip =>
    rw [eq] at au
    exact ⟨u,m,gateRun.weaken (by decide),au,bank,Reported.idle cur⟩
  | clear =>
    rw [eq] at au
    obtain ⟨v,clear,av,bv⟩ := goneStep e au bank (bank.gates e.geometry rq cur).flags
    have len : (goneLog a.b).length ≤ 3 := by change 3 ≤ 3;decide
    have clearRun := Segment.steps (z := z) clear (goneScope e) len
    subst q c
    exact ⟨v,_,(gateRun.append clearRun).weaken (by decide),av,bv,Reported.silent input.initial e.geometry⟩
  | emit known =>
    rw [eq] at au
    cases known
    · obtain ⟨v,query,av,bv⟩ := ask (j := .failed) e image au input rq cur bank space
      change Active l a v (if 48 ≤ room q c then roomFitsPC .failed else 504) at av
      by_cases fit : 48 ≤ room q c
      · rw [if_pos fit] at av
        simp only [if_pos fit]
        obtain ⟨w,write,aw,bw⟩ := issue (j := .failed) e image av input rq cur bv space fit
        exact ⟨w,_,gateRun.append (query.append write),aw,bw,
          Reported.finish cur e.geometry (input.ready e.geometry .failed rq cur fit) false⟩
      · rw [if_neg fit] at av
        simp only [if_neg fit]
        exact ⟨v,m,(gateRun.append query).weaken (by decide),av,bv,Reported.idle cur⟩
    · obtain ⟨v,query,av,bv⟩ := ask (j := .closed) e image au input rq cur bank space
      change Active l a v (if 48 ≤ room q c then roomFitsPC .closed else 504) at av
      by_cases fit : 48 ≤ room q c
      · rw [if_pos fit] at av
        simp only [if_pos fit]
        obtain ⟨w,write,aw,bw⟩ := issue (j := .closed) e image av input rq cur bv space fit
        exact ⟨w,_,gateRun.append (query.append write),aw,bw,
          Reported.finish cur e.geometry (input.ready e.geometry .closed rq cur fit) true⟩
      · rw [if_neg fit] at av
        simp only [if_neg fit]
        exact ⟨v,m,(gateRun.append query).weaken (by decide),av,bv,Reported.idle cur⟩

end Quic.ConnTell.RISCV64
