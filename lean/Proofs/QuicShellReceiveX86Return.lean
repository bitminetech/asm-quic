import Proofs.QuicShellReceiveX86Call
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

variable {d : Datagram}

theorem returned (e : Loaded .receive os l p s)
    (h : Entered os p s w past i off fd d u)
    (run : ChildRun os p u (.decode off d.family) t) :
    Decoded os p s w past i off fd d t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := adapterEntry e h bind
  obtain ⟨normal,value⟩ := Quic.ShellAddress.X86_64.completed entry done
  change ShellAddress.ByteResult d.family (Quic.ShellAddress.X86_64.buffers u) u.mem.read t.mem.read at value
  rw [h.pointers] at value
  have g := e.geometry
  obtain ⟨old,stage,pending,first⟩ := h.pending
  have room := pending.room
  have here := outputRoom g room
  have frame : MemoryFrame (ShellSockaddr.Within (buffers (profile os) p off).output 32) u.mem t.mem :=
    value.2
  have part : MemoryFrame p.part.Contains u.mem t.mem :=
    MemoryFrame.weaken frame (fun _ hit => withinRegion g.part here hit)
  have wide : Frame os p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken part (fun _ hit => .inr hit))
  have last : Outside p (off+24) 32 ((model os).reader u) ((model os).reader t) := by
    apply exterior os frame
    intro j hj sep hit
    have inside := withinSelf (Nat.le_trans here.2 g.part) hit
    change (buffers (profile os) p off).output.toNat ≤ (plus p.list j).toNat ∧
      (plus p.list j).toNat < (buffers (profile os) p off).output.toNat + 32 at inside
    rw [outputNat g room,cursorNat g (by omega)] at inside
    omega
  have same : Outside p (off+24) 32 stage ((model os).reader t) :=
    ⟨fun j al fit sep => (last.words j al fit sep).trans (first.words j al fit sep),
     fun j fit sep => (last.bytes j fit sep).trans (first.bytes j fit sep)⟩
  have log := pending.finish (fd := fd) same (fun j =>
    (value.1 j).trans (peerByte h.data.source j.val))
  change Quic.ShellAddress.X86_64.NormalReturn u t at normal
  obtain ⟨pc,regs,live,ambient⟩ := normal
  simp only [Quic.ShellAddress.X86_64.ambient,Prod.mk.injEq] at ambient
  obtain ⟨fs,gs,_,csr,_,df⟩ := ambient
  have sp : t.regs.rsp = p.frame .receive (profile os) := by
    rw [regs];change u.regs.rsp+8 = _
    rw [h.sp,BitVec.sub_add_cancel]
  have stable : Stable os p s t := ⟨wide,Stored.event g h.stored part,live,sp,
    df.trans h.df,fs.trans h.fs,gs.trans h.gs,by rw [csr];exact h.csr⟩
  refine ⟨⟨stable,pc.trans h.ret,?_,?_,?_,log⟩,h.hit,?_⟩
  · rw [regs];exact h.ctx
  · rw [regs];exact h.list
  · rw [regs];exact h.index
  · rw [regs];exact h.handle

theorem adapter (e : Loaded .receive os l p s)
    (h : Entered os p s w past i off fd d u) :
    Block (model os) p u env (.decode off d.family)
      [.native none .adapter (.decode off d.family)] (Decoded os p s w past i off fd d) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.child.load
  have entry := adapterEntry e h bind
  have neq : u.rip ≠ p.ret := by rw [h.pc];exact e.geometry.adapter.2.1
  have away : (platform (profile os) != .linux && u.rip == p.api 0) = false := by
    rw [h.pc]
    by_cases linux : platform (profile os) = .linux
    · simp [linux]
    · simp [linux,e.geometry.adapter.2.2 linux]
  refine Executes.invoke (eng := engine os p env) (port := .adapter) (ev := none)
    (xs := ys) (by exact fun same => neq (Option.some.inj same)) ?_ ?_ ?_ ?_
  · change advance .receive (profile os) p u = _
    simp only [advance,h.live,away]
    simp [h.pc,guard]
  · exact ⟨h.pointers,cl,bind,entry⟩
  · have total : (Quic.ShellAddress.X86_64.registered os).Bounded := (Quic.ShellAddress.X86_64.equal os).terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨u,d.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (returned e h run)


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
