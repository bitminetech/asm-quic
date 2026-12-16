import Proofs.QuicRefAckedRISCV64Back
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l} {links : StreamAcked.Registered.Children (d.load .stream)}

def streamTrace (p : Buffers) (ref : Address) :=
  selectTrace p ++ liveTrace p ref ++ offsetTrace p ref ++ paramTrace p ref ++ fillTrace p ++
    (streamSetup p ++ [callEvent p .stream])

theorem stream_run (e : Loaded l a) (z : FindEnv a d) (env : StreamEnv a d links) (scratch : Scratch a.initial)
    (kind : tag a = 2) (live : answer a ≠ 0) :
    let p := buffers a
    ∃ s u w y t log, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun a (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint .linuxRV (lookupKey a) p.extent ∧
      Steps p.entry (streamTrace p (frameRef a)) u w ∧
      Launched a .stream w ∧ StreamRun a d links w log y ∧
      log.count ≤ 2048 + 2448 * a.input.offsets.length ∧
      StreamAcked.RISCV64.Visible (streamKey a.input (streamBuffers d p) (packet a)) log ∧
      Steps p.entry (backTrace p ++ returnTrace p) y t ∧ Returned a t ∧
      Outcome a.input (arena a t) := by
  obtain ⟨s,path,start⟩ := prefix_run e scratch (Or.inl kind)
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,pc⟩ := select_run e (ev.found e start)
  rw [if_neg live] at pc
  obtain ⟨b,test,selected,landing⟩ := live_run e h pc
  have ne : tag a ≠ 7 := by rw [kind];decide
  rw [if_neg ne] at landing
  obtain ⟨c,rd,off⟩ := offset_run e selected landing
  obtain ⟨j,fields,args⟩ := param_run e off
  obtain ⟨k,stores,packed⟩ := fill_run e args
  obtain ⟨w,call,child⟩ := stream_start e packed
  obtain ⟨log,y,i,done,out,result,short,trace⟩ := child.total e env kind live
  obtain ⟨control,back⟩ := child.after e out
  obtain ⟨t,tail,abi,mem⟩ := back_run e control back out.temps
  refine ⟨s,u,w,y,t,log,path,start.toLaunched,run,len,safe,
    ((((branch.append test).append rd).append fields).append stores).append call,
    child.toLaunched,done,short,trace,tail,abi,?_⟩
  rw [mem]
  exact result

end Quic.RefAcked.RISCV64
