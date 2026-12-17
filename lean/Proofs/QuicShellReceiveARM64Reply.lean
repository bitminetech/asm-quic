import Proofs.QuicShellReceiveARM64Possible
import Proofs.QuicShellReceiveRegions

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

open Quic.ShellSockaddr (Within)

def tailArea (os : OS) (p : Key) (off : Nat) (x : Address) :=
  transient os p x ∨ p.part.Contains x ∧ p.list.toNat+off ≤ x.toNat

theorem tailBroad (fr : MemoryFrame (tailArea os p off) m z) : Frame os p m z :=
  MemoryFrame.weaken fr (fun _ hit => hit.elim (fun a => .inl a.1) (fun a => .inr a.1))

theorem tailSafe (g : Geometry .receive (profile os) p) (room : off+2112 ≤ p.extent)
    (x : Address) (hit : area os p x ∨ osWrites (profile os) p off x) :
    tailArea os p off x := by
  rcases hit with h | data | src | len
  · exact .inl ⟨h.2.1,.inl h.2.2⟩

  · have bound := dataRoom g room
    have lo : (plus p.list off+64).toNat ≤ x.toNat :=
      (withinSelf (Nat.le_trans bound.2 g.part) data).1
    rw [dataNat g room] at lo
    exact .inr ⟨withinRegion g.part bound data,by omega⟩
  · have bound := sourceRoom g off
    have range := withinSelf (Nat.le_trans bound.2 g.stackValid) src
    refine .inl ⟨withinRegion g.stackValid bound src,?_⟩
    have lo : (buffers (profile os) p off).input.toNat ≤ x.toNat := range.1
    rw [sourceNat g] at lo
    right;cases os <;> exact lo
  · exact .inl (lenSafe g x len)

theorem tailOutside (g : Geometry .receive (profile os) p) (fit : off ≤ p.extent)
    {j : Nat} (lt : j < off) : ¬ tailArea os p off (plus p.list j) := by
  intro hit
  have here : p.part.Contains (plus p.list j) :=
    withinRegion g.part (inside_offset g.part (d := j) (w := 1)
      (by change j+1 ≤ p.extent;omega) (by decide)) (by exact ⟨0,by decide,by simp [Key.part,plus]⟩)
  rcases hit with stack | ⟨_,lo⟩
  · exact (g.listApart _ here).1 (.inl stack.1)
  · rw [cursorNat g (by omega)] at lo;omega

theorem tailWord (g : Geometry .receive (profile os) p) (fit : off ≤ p.extent)
    (fr : MemoryFrame (tailArea os p off) m z) {j : Nat} (hi : j+8 ≤ off) :
    z.read64 (plus p.list j) = m.read64 (plus p.list j) := by
  apply MemoryFrame.read64 fr
  intro k hk
  rw [plus_add]
  exact tailOutside g fit (by omega)

theorem tailJournal (g : Geometry .receive (profile os) p)
    (h : Journal p w past off ((model os).reader s) ((model os).reader t))
    (fr : MemoryFrame (tailArea os p off) t.mem u.mem) :
    Journal p w past off ((model os).reader s) ((model os).reader u) := by
  have lo := h.minimum
  refine h.keep ⟨fun j _ hi _ => congrArg some (tailWord g h.high fr hi),?_⟩
    (congrArg some (tailWord g h.high fr (j := 16) (by omega)))
  intro j _ hi
  exact fr.outside _ (tailOutside g h.high hi)

theorem Stored.tail (g : Geometry .receive (profile os) p) (h : Stored os p s m)
    (f : MemoryFrame (tailArea os p off) m z) : Stored os p s z := by
  intro j hj
  refine (MemoryFrame.read64 f _ ?_).trans (h j hj)
  intro a ha hit
  rcases hit with ⟨_,bad⟩ | hit
  · rw [cellNat g hj ha] at bad
    cases os <;> simp only [spillOffset,profile,Quic.ShellAddress.ARM64.profile,frameSize,image] at bad <;> omega
  · exact (g.listApart _ hit.1).1 (.inl (offset_in g.stackValid (cellRoom g hj) ha))

structure Calling (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix) (i off : Nat) (fd : Word)
    (port : Port) (q : Query) (t : State) : Prop where
  ready : Ready os p t port q
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  ctx : reg t 19 = p.arg
  list : reg t 20 = p.list
  index : reg t 21 = BitVec.ofNat 64 i
  log : Journal p w past off ((model os).reader s) ((model os).reader t)
  hit : w.sockets[i]? = some fd
  handle : reg t 22 = fd
  ptr : reg t 23 = plus p.list off
  room : off+2112 ≤ p.extent
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem Calling.after {port : Port}
    (g : Geometry .receive (profile os) p)
    (h : Calling os p s w past i off fd port (.recvfrom k off (ShellReceive.request os fd)) t)
    (native : port ≠ .adapter)
    (r : Reply os p env (.recvfrom k off (ShellReceive.request os fd)) t u) :
    Responded os p s w past i off fd (env k) u := by
  have ready := h.ready
  rw [Ready,if_neg native] at ready
  dsimp only at ready
  have fr : MemoryFrame (tailArea os p off) t.mem u.mem := by
    exact ⟨fun x no => r.outside x (fun hit => no (tailSafe g h.room x hit)),congrFun r.perm,r.readable⟩
  have stable : Stable os p s u := ⟨MemoryFrame.trans h.broad (tailBroad fr),
    h.stored.tail g fr,r.live,r.sp.trans ready.2.1,(r.keep.1 _ (by decide) (by decide)).trans h.x18,
    fun j lo hi => (r.keep.2.1 j lo hi).trans (h.vec j lo hi),r.keep.2.2.trans h.tp⟩
  refine ⟨⟨stable,?_,(r.keep.1 _ (by decide) (by decide)).trans h.ctx,
    (r.keep.1 _ (by decide) (by decide)).trans h.list,
    (r.keep.1 _ (by decide) (by decide)).trans h.index,tailJournal g h.log fr⟩,
    h.hit,(r.keep.1 _ (by decide) (by decide)).trans h.handle,
    (r.keep.1 _ (by decide) (by decide)).trans h.ptr,h.room,r.returned⟩
  rw [r.pc]
  have pc := ready.2.2.2.1
  split <;> split at pc <;> first | exact pc | contradiction

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
