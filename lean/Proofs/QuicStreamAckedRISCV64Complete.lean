import Proofs.QuicStreamLostRISCV64Equal
import Proofs.QuicStreamAckedRISCV64Lead
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 450000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {z : Deployment l a}

theorem plain_finish (h : Ready l a z) (live : skipped a = false)
    (choice : (phase (bytes a a.initial) (buffers a)).2 = none)
    (path : Route a z.children (leadLog (publicKey a.input) false) a.initial s)
    (args : Moving a false s (input a).incoming)
    (view : View (buffers a) (arena a s) (phase (bytes a a.initial) (buffers a)).1) :
    ∃ log t, Completed a z log t := by
  obtain ⟨i,es,u,run,seen,result,back⟩ := args.invoke h.loaded h.insert h.advance view
  obtain ⟨t,steps,abi,mem⟩ := return_run h.loaded back.toControl back.pc back.aux.temps
  let p := buffers a
  have final : Registered.Outcome a.input (arena a t) := by
    apply result.outcome live choice
    unfold arena
    rw [mem]
    exact fun _ _ => rfl
  let k := publicKey a.input
  refine ⟨⟨leadLog k false,es,[],[],localLog (returnTrace p)⟩,t,
    .plain i path run (.straight steps (return_safe h.loaded)),abi,final,?_,?_⟩
  · rw [Visible,skip_public,live,if_neg (by decide),omitted_public,choice]
    exact ⟨es,seen,rfl⟩
  · have left := lead_bound k false
    have right := return_bound p
    have bound := run.timeBound
    simp only [History.count,List.length_nil]
    omega

theorem omitted_finish (h : Ready l a z) (live : skipped a = false)
    (choice : (phase (bytes a a.initial) (buffers a)).2 = some r)
    (path : Route a z.children (leadLog (publicKey a.input) true) a.initial s)
    (args : Moving a true s r)
    (view : View (buffers a) (arena a s) (phase (bytes a a.initial) (buffers a)).1) :
    ∃ log t, Completed a z log t := by
  have e := h.loaded
  obtain ⟨i,es,u,run,seen,result,back⟩ := args.invoke e h.insert h.advance view
  obtain ⟨v,next,prepared,same⟩ := retry_run e z.children back
  have moved := result.transport same
  obtain ⟨call,fs,w,loss,observed,info,out⟩ :=
    prepared.invoke e z.recovery h.loss moved choice
  obtain ⟨control,loc⟩ := prepared.back e loss info
  have keep := StreamLoss.RVBody.present_after (c := call) (t := w) loss.execution
  rw [loss.entry] at keep
  have temps : StreamAdvance.RISCV64.Scratch w :=
    fun q hq => keep q (prepared.aux.temps q hq)
  obtain ⟨t,steps,abi,final⟩ := retry_exit e control temps loc z.children (moved.outcome live choice out)
  let p := buffers a
  let k := publicKey a.input
  refine ⟨⟨leadLog k true,es,retryLog p,fs,exitLog p⟩,t,
    .omitted i call path run next loss steps,abi,final,?_,?_⟩
  · rw [Visible,skip_public,live,if_neg (by decide),omitted_public,choice]
    exact ⟨es,fs,seen,observed,rfl⟩
  · have left := lead_bound k true
    have right := exit_bound p
    have bound := run.timeBound
    have retryBound : fs.length ≤ 312 := loss.execution.bound
    simp only [History.count]
    omega

theorem total (h : Ready l a z) : ∃ log t, Completed a z log t := by
  obtain ⟨s,first,test⟩ := start_run h.loaded h.temporaries
  cases live : skipped a with
  | true => exact reset_complete h live first test
  | false =>
    cases choice : (phase (bytes a a.initial) (buffers a)).2 with
    | none =>
      obtain ⟨u,path,args,view⟩ := lead_run h live first test choice
      exact plain_finish h live choice path args view
    | some r =>
      obtain ⟨u,path,args,view⟩ := lead_run h live first test choice
      exact omitted_finish h live choice path args view

end Quic.StreamAcked.RISCV64
