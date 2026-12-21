import Proofs.QuicConnTellRISCV64Terminal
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


def bodyScript (b : Buffers) (q : Request) (c : Cursor) (xs : List Stream)
    (tx : Nat → List Nat) (top : StreamFree.Shape) : Script :=
  .seq (.steps (connectingLog b q c))
    (if connecting q c then
      if 216 ≤ room q c then
        .seq (.query .opened) (.seq (.notify .opened c.count q.key.length)
          (traversal b q (announce c) xs tx top))
      else .query .opened
    else if walking q c then traversal b q c xs tx top
    else .seq (.steps (walkingLog b q c)) (terminalScript b q c))

theorem body (e : Loaded l a) (image : Images a z) (act : Active l a s 38)
    (input : Inputs a.b m xs tx) (rq : readRequest a.b m = q) (cur : readCursor a.b m = c)
    (bank : Installed .linuxRV a.b m (bytes a s) slots) (space : Space .linuxRV slots) :
    Body (l := l) a z s slots m q c xs tx
      (bodyScript a.b q.mask c (xs.map Stream.mask) tx (StreamFree.shape input.heap))
      (1400+walkBudget tx 0 xs) (plan q c) := by
  have g := e.geometry
  let src : Walking a.b m q c [] xs tx :=
    ⟨input.heap,input.pending,rq,cur,by rw [← rq];exact input.key,
      by rw [← rq,← cur];exact input.valid,input.capacity,input.offset⟩
  obtain ⟨u,gate,au,mem⟩ := connectingPath e act (bank.gates g rq cur)
  have first := Segment.steps (z := z) gate (connectingScope e q c) (connectingLength _ _ _)
  rw [← mem] at bank
  have key : q.mask.key.length = q.key.length := by simp [Request.mask]
  rw [← dispatch,selectPlan,bodyScript,show connecting q.mask c = connecting q c from rfl,
    show walking q.mask c = walking q c from rfl,show room q.mask c = room q c from rfl,key]
  unfold connectingPC at au
  by_cases go : connecting q c = true
  · rw [if_pos go] at au
    rw [if_pos go,if_pos go]
    obtain ⟨v,query,av,bv⟩ := ask (j := .opened) e image au input rq cur bank space
    change Active l a v (if 216 ≤ room q c then roomFitsPC .opened else 504) at av
    by_cases fit : 216 ≤ room q c
    · rw [if_pos fit] at av
      rw [if_pos fit,if_pos fit]
      obtain ⟨w,write,aw,bw⟩ := issue (j := .opened) e image av input rq cur bv space fit
      have data := input.ready g .opened rq cur fit
      obtain ⟨y,dst,run,ay,by',result⟩ := takeWalk e image aw (src.opened g data fit) bw space (announcedWalk go)
      exact ⟨y,dst,(first.append (query.append (write.append run))).weaken (by omega),
        ay,by',Reported.connect src g data fit result⟩
    · rw [if_neg fit] at av
      rw [if_neg fit,if_neg fit]
      exact ⟨v,m,(first.append query).weaken (by omega),av,bv,Reported.idle cur⟩
  · rw [if_neg go] at au
    rw [if_neg go,if_neg go]
    by_cases walk : walking q c = true
    · rw [if_pos walk,if_pos walk]
      obtain ⟨y,dst,run,ay,by',result⟩ := takeWalk e image au src bank space walk
      exact ⟨y,dst,(first.append run).weaken (by omega),ay,by',Reported.streams result⟩
    · rw [if_neg walk,if_neg walk]
      obtain ⟨v,test,av,mv⟩ := walkingPath e au (bank.gates g rq cur)
      rw [walkingPC,if_neg walk] at av
      rw [← mv] at bank
      have second := Segment.steps (z := z) test (walkingScope e q c) (walkingLength _ _ _)
      have last := terminal e image av input rq cur bank space
      exact (last.prepend second (k := 1364) (by decide)).prepend first (by omega)

end Quic.ConnTell.RISCV64
