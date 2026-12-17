import Proofs.QuicShellSendX86Payload
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.X86_64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}


theorem possible (os : OS) (p : Key) (u : Cpu) : ∃ t, Reply os p u t := by
  exact ⟨{u with
    regs := {u.regs with rsp := if os = .linux then u.regs.rsp else u.regs.rsp+8}
    rip := if os = .linux then u.rip+2 else u.mem.readSize .q u.regs.rsp
    ms := none
    flags := {u.flags with df := false}},
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    fun _ => ⟨rfl,rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩

structure Calling (os : OS) (p : Key) (s : Cpu) (w : Input) (next : Nat)
    (port : Port) (q : Query) (t : Cpu) : Prop where
  ready : Ready os p t port q
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  ctx : t.regs.rbx = p.arg
  here : t.regs.rbp = plus p.list next
  limit : t.regs.r12 = plus p.list (Send.stop w)
  aligned : next%8 = 0
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem Calling.after {port : Port} {q : Query} {next : Nat}
    (g : Geometry .send (profile os) p) (h : Calling os p s w next port q t)
    (native : port ≠ .adapter) (r : Reply os p t u) :
    LoopState os p s w next (Send.resume (profile os)) u := by
  have ready := h.ready
  rw [Ready,if_neg native] at ready
  dsimp only at ready
  have fr : MemoryFrame (transient os p) t.mem u.mem := by
    intro x no
    apply r.outside
    intro hit
    apply no
    refine ⟨hit.2.1,?_⟩
    have small := hit.2.2
    cases os <;> simp only [profile,Quic.ShellSockaddr.X86_64.profile,frameSize,image] at small ⊢ <;>
      simp at small ⊢ <;> omega
  have loc := ready.2.2.2.1
  have sp : u.regs.rsp = p.frame .send (profile os) := by
    rw [r.sp]
    split <;> split at loc <;> first | exact loc.2 | contradiction | rw [loc.1,BitVec.sub_add_cancel]
  obtain ⟨rbx,rbp,r12,_,_,_,df,fs,gs,csr⟩ := r.keep
  have stable : Stable os p s u := ⟨MemoryFrame.trans h.broad (MemoryFrame.weaken fr (fun _ hit => hit.1)),
    h.stored.extend g fr,r.live,sp,df,fs.trans h.fs,gs.trans h.gs,csr.trans h.csr⟩
  refine ⟨stable,?_,rbx.trans h.ctx,rbp.trans h.here,r12.trans h.limit,h.aligned⟩
  rw [r.pc]
  split <;> split at loc <;> first | exact loc.1 | contradiction | rw [loc.1,loc.2]

theorem provider_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s) {q : Query} {next : Nat}
    (h : Prepared .linux p s w next 118 .kernel q u) :
    Send.Block (model .linux) p u q (Send.providerPlan p q .linuxX86) (LoopState .linux p s w next 120) := by
  intro cs ys post tail
  obtain ⟨hit,read⟩ := bodyFetch (t := u) e h.broad 118 2 (by decide) (by decide) .syscall (by rfl) h.pc h.live
  obtain ⟨first,child,back⟩ := Loaded.gates e (.inl hit)
  have ready : Ready .linux p u .kernel q := by
    have params := h.params
    simp only [preparedArgs,reduceCtorEq,if_false] at params
    refine ⟨h.live,h.df,alignedFrame e.geometry,⟨?_,h.sp⟩,(fun bad => by cases bad),params⟩
    change u.rip+2 = plus p.entry 120
    rw [h.pc];simp [plus,BitVec.add_assoc]
  have call : Calling .linux p s w next .kernel q u :=
    ⟨ready,h.broad,h.stored,h.ctx,h.here,h.limit,h.aligned,h.df,h.fs,h.gs,h.csr⟩
  have no : ((image .send (profile .linux)).imports.any (fun b => b.thunk+p.slide == u.rip)) = false := rfl
  have d : (u.rip-p.entry).toNat = 118 := by
    rw [h.pc,plus,BitVec.add_comm,BitVec.add_sub_cancel];rfl
  have widthOk : width .send (profile .linux) 118 = 2 := by decide
  refine Executes.invoke (eng := engine .linux p) (ev := some ⟨plus p.entry 118,2,[]⟩)
    (port := .kernel) (xs := ys) (fun eq => back (Option.some.inj eq)) ?_ ready (possible _ _ _) ?_
  · change advance .send (profile .linux) p u = _
    simp only [advance,h.live,Option.isNone_none,first,child,no,Bool.false_eq_true,if_false,d,widthOk,read]
    rw [h.pc]
    rfl
  · exact fun t rep => tail t (Calling.after e.geometry call (by decide) rep)

end Quic.ShellUDP.X86_64.SendProof
