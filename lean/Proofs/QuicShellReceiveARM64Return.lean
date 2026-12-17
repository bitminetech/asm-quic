import Proofs.QuicShellReceiveARM64Call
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

variable {d : Datagram}

theorem returned (e : Loaded .receive os l p s)
    (h : Entered os p s w past i off fd d u)
    (run : ChildRun os p u (.decode off d.family) t) :
    Decoded os p s w past i off fd d t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := adapterEntry e h bind
  obtain ⟨normal,value,extra,can⟩ := Quic.ShellAddress.ARM64.completed entry done
  change ShellAddress.ByteResult d.family (Quic.ShellAddress.ARM64.buffers u) u.mem.read8 t.mem.read8 at value
  rw [h.pointers] at value
  have g := e.geometry
  obtain ⟨old,stage,pending,first⟩ := h.pending
  have room := pending.room
  have here := outputRoom g room
  have frame : MemoryFrame (ShellSockaddr.Within (buffers (profile os) p off).output 32) u.mem t.mem :=
    ⟨value.2,extra.perms,can⟩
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
  change Quic.ShellAddress.ARM64.NormalReturn u t at normal
  obtain ⟨pc,sp,live,_,keep,ambient⟩ := normal
  have eq (i : BitVec 5) (hi : 18 ≤ i.toNat) : reg t i = reg u i := by
    apply keep <;> intro e <;> subst i <;> contradiction
  have v : t.vregs = u.vregs := by have he := congrArg State.vregs ambient;exact he
  have tp : t.tpidrEl0 = u.tpidrEl0 := by have he := congrArg State.tpidrEl0 ambient;exact he
  have stable : Stable os p s t := ⟨wide,Stored.event g h.stored part,live,sp.trans h.sp,
    (eq _ (by decide)).trans h.x18,by rw [v];exact h.vec,tp.trans h.tp⟩
  exact ⟨⟨stable,pc.trans h.ret,(eq _ (by decide)).trans h.ctx,
    (eq _ (by decide)).trans h.list,(eq _ (by decide)).trans h.index,log⟩,
    h.hit,(eq _ (by decide)).trans h.handle⟩

theorem adapter (e : Loaded .receive os l p s)
    (h : Entered os p s w past i off fd d u) :
    Block (model os) p u env (.decode off d.family)
      [.native none .adapter (.decode off d.family)] (Decoded os p s w past i off fd d) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.child.load
  have entry := adapterEntry e h bind
  have neq : u.pc ≠ p.ret := by rw [h.pc];exact e.geometry.adapter.2.1
  have away : (platform (profile os) != .linux && u.pc == p.api 0) = false := by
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
  · have total : (Quic.ShellAddress.ARM64.registered os).Bounded := (Quic.ShellAddress.ARM64.equal os).terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨u,d.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (returned e h run)


end Quic.ShellUDP.Receive.ARM64.ReceiveProof
