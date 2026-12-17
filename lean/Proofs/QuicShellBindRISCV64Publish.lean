import Proofs.QuicShellBindRISCV64DecoderCall
import Proofs.QuicShellBindFlow

noncomputable section
namespace Quic.ShellUDP.Bind.RISCV64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {env : ShellBind.Replies}
variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}


open Quic.ShellBind (Input Replies)
variable {w : Input} {i off : Nat} {fd : Word}

open Quic.ShellBind (Report Outcome)
variable {rpt : Report} {o : Outcome}

theorem publish_linux (e : Loaded c l p s)
    (input : Inputs .linux ((model c).reader s) p w)
    (room : w.sockets.length < 4)
    (h : Positioned c p s u 248 rpt (some fd))
    (data : Named c p w env u) :
    let q := Query.decode w.address.family (some w.sockets.length)
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (fun t => CopyStart c p s t w env fd 278) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_publish_linux e input room h data
  obtain ⟨a,run,entry,row,ctx,out⟩ := call_publish_linux e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  exact ⟨t,.nil _,reply.toAt,reply.ctx.trans ctx,reply.output.trans out,
    reply.data,row.record reply.change reply.bytes⟩

theorem copy_linux (e : Loaded c l p s)
    (h : CopyStart c p s u w env fd 278) :
    let q := Query.decode w.address.family none
    Block (model c) p u env q (one .linuxRV p w.sockets.length w.address.family o q)
      (terminal_linux c p s w env (.bound fd)) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_copy_linux e h
  obtain ⟨a,run,entry,ready⟩ := call_copy_linux e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  have committed := ready.keep reply.change (reply.head rfl)
  exact ⟨t,.nil _,reply.toAt,committed.finish reply.bytes .linux⟩

end Quic.ShellUDP.Bind.RISCV64.BindProof
