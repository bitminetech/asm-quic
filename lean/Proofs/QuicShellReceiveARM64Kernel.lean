import Proofs.QuicShellReceiveARM64Reply
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.ARM64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}


theorem grants (e : Loaded .receive os l p s) (fr : Frame os p s.mem u.mem)
    {port : Port} {req : ShellReceive.Request}
    (args : Arguments (profile os) p port (args u) (u.mem.readSized .W32 false) (.recvfrom k off req)) :
    u.mem.canWrite (ARM64.args u).source 32 = true ∧
    u.mem.canWrite (ARM64.args u).addrlen 4 = true ∧
    u.mem.canRead (ARM64.args u).addrlen 4 = true ∧
    u.mem.canWrite (ARM64.args u).data 2048 = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,payload,source,count⟩ := args
  simp only [fr.writeable]
  exact ⟨e.stackWrite _ _ source,e.stackWrite _ _ count,fr.readable _ _ (e.stackRead _ _ count),
    e.listWrite _ _ payload⟩

theorem provider_linux {l : Load .linuxArm} (e : Loaded .receive .linux l p s)
    (h : Prepared .linux p s w past i off fd 136 .kernel (.recvfrom k off (ShellReceive.request .linux fd)) u) :
    let q := Query.recvfrom k off (ShellReceive.request .linux fd)
    Block (model .linux) p u env q (providerPlan p q .linuxArm) (Responded .linux p s w past i off fd (env k)) := by
  intro q cs ys post tail
  obtain ⟨hit,read⟩ := fetched (t := u) e h.broad e.program (fun _ => Or.inl) e.geometry.code
    ⟨34,by decide⟩ (.system false 0) (by rfl) h.pc
  obtain ⟨first,child,back⟩ := Loaded.gates e hit
  have ready : Ready .linux p u .kernel q := by
    have gr := grants e (u := u) h.broad h.params
    refine ⟨h.live,h.sp,alignedFrame (os := .linux) e.geometry,?_,gr.1,gr.2.1,gr.2.2.1,gr.2.2.2,h.params⟩
    change u.pc+4 = plus p.entry 140
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have call : Calling .linux p s w past i off fd .kernel q u :=
    ⟨ready,h.broad,h.stored,h.ctx,h.list,h.index,h.log,h.hit,h.handle,h.ptr,h.room,h.x18,h.vec,h.tp⟩
  refine Executes.invoke (eng := engine .linux p env) (ev := some ⟨plus p.entry 136,4,[]⟩)
    (port := .kernel) (xs := ys) (fun eq => back (Option.some.inj eq)) ?_ ready (possible (os := .linux) e.geometry h.room u k fd) ?_
  · change advance .receive (profile .linux) p u = _
    simp only [advance,h.live,first,child,Bool.false_eq_true,if_false,read,Option.bind_eq_bind,
      Option.bind_some]
    have obs : observe u (.system false 0) = ⟨plus p.entry 136,4,[]⟩ := by simp [observe,h.pc]
    rw [obs]
    rfl
  · exact fun t rep => tail t (Calling.after e.geometry call (by decide) rep)


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
