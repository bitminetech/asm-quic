import Proofs.QuicShellBindARM64DecoderCall

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report Outcome)
variable {rpt : Report} {o : Outcome}

theorem publish_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w)
    (room : w.sockets.length < 4)
    (h : Positioned .linux p s u 328 rpt (some fd))
    (data : Named .linux p w env u.mem) :
    let q := Query.decode w.address.family (some w.sockets.length)
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (fun t => CopyStart .linux p s t w env fd 360) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_publish_linux e input room h data
  obtain ⟨a,run,entry,row,ctx,out⟩ := call_publish_linux e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  exact ⟨t,.nil _,reply.toStable,reply.pc,reply.ctx.trans ctx,reply.output.trans out,
    reply.data,row.record reply.change reply.bytes⟩

theorem copy_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (h : CopyStart .linux p s u w env fd 360) :
    let q := Query.decode w.address.family none
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (terminal_linux p s w env (.bound fd)) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_copy_linux e h
  obtain ⟨a,run,entry,ready⟩ := call_copy_linux e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  have committed := ready.keep reply.change (reply.head rfl)
  exact ⟨t,.nil _,reply.toStable,reply.pc,committed.finish reply.bytes .linux⟩

theorem publish_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w)
    (room : w.sockets.length < 4)
    (h : Positioned .macos p s u 376 rpt (some fd))
    (data : Named .macos p w env u.mem) :
    let q := Query.decode w.address.family (some w.sockets.length)
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (fun t => CopyStart .macos p s t w env fd 408) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_publish_macos e input room h data
  obtain ⟨a,run,entry,row,ctx,out⟩ := call_publish_macos e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  exact ⟨t,.nil _,reply.toStable,reply.pc,reply.ctx.trans ctx,reply.output.trans out,
    reply.data,row.record reply.change reply.bytes⟩

theorem copy_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (h : CopyStart .macos p s u w env fd 408) :
    let q := Query.decode w.address.family none
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (terminal_macos p s w env (.bound fd)) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_copy_macos e h
  obtain ⟨a,run,entry,ready⟩ := call_copy_macos e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  have committed := ready.keep reply.change (reply.head rfl)
  exact ⟨t,.nil _,reply.toStable,reply.pc,committed.finish reply.bytes .macos⟩

theorem publish_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w)
    (room : w.sockets.length < 4)
    (h : Positioned .windows p s u 356 rpt (some fd))
    (data : Named .windows p w env u.mem) :
    let q := Query.decode w.address.family (some w.sockets.length)
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (fun t => CopyStart .windows p s t w env fd 388) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_publish_windows e input room h data
  obtain ⟨a,run,entry,row,ctx,out⟩ := call_publish_windows e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  exact ⟨t,.nil _,reply.toStable,reply.pc,reply.ctx.trans ctx,reply.output.trans out,
    reply.data,row.record reply.change reply.bytes⟩

theorem copy_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (h : CopyStart .windows p s u w env fd 388) :
    let q := Query.decode w.address.family none
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (terminal_windows p s w env (.bound fd)) := by
  intro q
  obtain ⟨v,write,stage⟩ := stage_copy_windows e h
  obtain ⟨a,run,entry,ready⟩ := call_copy_windows e stage
  refine Block.chain (zs := []) (write.append run) (decodeCall e entry) rfl ?_
  intro t reply
  have committed := ready.keep reply.change (reply.head rfl)
  exact ⟨t,.nil _,reply.toStable,reply.pc,committed.finish reply.bytes .windows⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
