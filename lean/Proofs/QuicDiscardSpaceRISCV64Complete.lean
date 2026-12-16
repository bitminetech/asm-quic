import Expected.QuicDiscardSpaceCost
import Proofs.QuicDiscardSpaceRISCV64Within
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



variable {z : Deployment l a}

structure Completed (a : Invocation) (z : Deployment l a) (log : History) (t : RAMMachine) : Prop where
  path : Checked a z log t
  abi : Returned a t
  result : Outcome a.input (requestBytes (bytes a a.initial) (buffers a)) (arena a t)
  partition : Partition a.input (arena a t)
  shown : Shown a z log
  limit : count log ≤ budget .linuxRV (arena a a.initial) (requestBytes (bytes a a.initial) (buffers a))

theorem fresh_total (r : Ready l a z) (live : repeated a = false) :
    ∃ log t, Completed a z log t := by
  obtain ⟨t,b,c,i,j,tx,rx,start,es,y,boot,entry,lookup,test,hand,records,limit,next,
    step,send,recv,stable,stores,h,v,result,tail,ret,out⟩ := first_discard r live
  have e := r.loaded
  have lead := (Within.localBlock z boot (check_beforeSpace e)).cat (lookup_scope e entry lookup)
  have before := Within.localBlock z test ((check_afterSpace e).cat (check_mark e))
  have drop : Within a z i [.records (recordTrace a z.calls)] j
      (DropSpaceRecords.stepLimit .linuxRV (recordData a z.calls).r) := by
    refine ⟨.records (hand.toLaunched.location e) records,?_⟩
    simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
      using limit
  obtain ⟨ev1,showTx,first⟩ := send.within r
  obtain ⟨ev2,showRx,second⟩ := recv.within r
  have stage := Within.localBlock z stores (check_beforeTimer e)
  have timer : Within a z start [.timer es] y 390 := by
    refine ⟨.timer (h.location e) result.run,?_⟩
    simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
      using result.bound
  have exitPath := Within.localBlock z tail (check_epilogue e)
  have walk := (((lead.cat (before.cat drop)).cat first).cat second).cat (stage.cat (timer.cat exitPath))
  have bound (n : Nat) :
      21+7+(5+5+n)+2405+2405+
        (14+(390+15)) ≤ 5400+n := by omega
  exact ⟨fullLog a z ev1 ev2 es,t,walk.walk,ret,out.outcome,out.2,
    .fresh live step showTx showRx ⟨start,y,h,r.loaded,arena a rx,stable,v,result⟩,
    Nat.le_trans walk.limit (bound (DropSpaceRecords.stepLimit .linuxRV (recordData a z.calls).r))⟩

theorem repeated_total (r : Ready l a z) (was : repeated a = true) :
    ∃ log t, Completed a z log t := by
  have e := r.loaded
  obtain ⟨b,c,t,boot,entry,lookup,tail,ret,_,unchanged⟩ := already_run e r.present z.space was
  have lead := (Within.localBlock z boot (check_beforeSpace e)).cat (lookup_scope e entry lookup)
  have last := Within.localBlock z tail ((check_afterSpace e).cat (check_epilogue e))
  have walk := lead.cat last
  refine ⟨_,t,walk.walk,ret,outcome_already a.input was unchanged,
    partition_already a.input was unchanged,.already was,?_⟩
  exact Nat.le_trans walk.limit (Nat.le_trans (by decide) (Nat.le_add_right 5400 _))

theorem total (r : Ready l a z) : ∃ log t, Completed a z log t := by
  cases live : repeated a with
  | true => exact repeated_total r live
  | false => exact fresh_total r live

theorem arbitrary (r : Ready l a z) (run : rawReturn a z t) :
    ∃ log, Completed a z log t := by
  obtain ⟨log,u,done⟩ := total r
  cases done.path.unique r.loaded done.abi run
  exact ⟨log,done⟩

end Quic.DiscardSpace.Machine.RISCV64
