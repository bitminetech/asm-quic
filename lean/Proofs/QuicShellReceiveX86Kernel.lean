import Proofs.QuicShellReceiveX86Reply
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem provider_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (h : Prepared .linux p s w past i off fd 110 .kernel (.recvfrom k off (ShellReceive.request .linux fd)) u) :
    let q := Query.recvfrom k off (ShellReceive.request .linux fd)
    Block (model .linux) p u env q (providerPlan p q .linuxX86) (Responded .linux p s w past i off fd (env k)) := by
  intro q cs ys post tail
  obtain ⟨hit,read⟩ := bodyFetch (t := u) e h.broad 110 2 (by decide) (by decide) .syscall (by rfl) h.pc h.live
  obtain ⟨first,child,back⟩ := Loaded.gates e (.inl hit)
  have ready : Ready .linux p u .kernel q := by
    have params := h.params
    simp only [preparedArgs,reduceCtorEq,if_false] at params
    refine ⟨h.live,h.df,alignedFrame (os := .linux) e.geometry,⟨?_,h.sp⟩,(fun bad => by cases bad),params⟩
    change u.rip+2 = plus p.entry 112
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have call : Calling .linux p s w past i off fd .kernel q u :=
    ⟨ready,h.broad,h.stored,h.ctx,h.list,h.index,h.log,h.hit,h.handle,h.ptr,h.room,h.df,h.fs,h.gs,h.csr⟩
  have no : ((image .receive (profile .linux)).imports.any (fun b => b.thunk+p.slide == u.rip)) = false := rfl
  have d : (u.rip-p.entry).toNat = 110 := by
    rw [h.pc,plus,BitVec.add_comm,BitVec.add_sub_cancel];rfl
  have widthOk : width .receive (profile .linux) 110 = 2 := by decide
  refine Executes.invoke (eng := engine .linux p env) (ev := some ⟨plus p.entry 110,2,[]⟩)
    (port := .kernel) (xs := ys) (fun eq => back (Option.some.inj eq)) ?_ ready (possible (os := .linux) e.geometry h.room u k fd) ?_
  · change advance .receive (profile .linux) p u = _
    simp only [advance,h.live,Option.isNone_none,first,child,no,Bool.false_eq_true,if_false,d,widthOk,read]
    rw [h.pc]
    rfl
  · exact fun t rep => tail t (Calling.after e.geometry call (by decide) rep)


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
