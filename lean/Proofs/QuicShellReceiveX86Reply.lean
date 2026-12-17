import Proofs.QuicShellReceiveX86Possible
import Proofs.QuicShellReceiveRegions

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

open Quic.ShellSockaddr (Within)

def tailArea (os : OS) (p : Key) (off : Nat) (x : Address) :=
  transient os p x ∨ p.part.Contains x ∧ p.list.toNat+off ≤ x.toNat

theorem tailBroad (fr : MemoryFrame (tailArea os p off) m z) : Frame os p m z :=
  MemoryFrame.weaken fr (fun _ hit => hit.elim (fun a => .inl a.1) (fun a => .inr a.1))

theorem tailSafe (g : Geometry .receive (profile os) p) (room : off+2112 ≤ p.extent)
    (x : Address) (hit : area os p x ∨ osWrites (profile os) p off x) :
    tailArea os p off x := by
  rcases hit with h | data | src | len
  · refine .inl ⟨h.2.1,?_⟩
    have small := h.2.2
    cases os <;> simp only [profile,Quic.ShellAddress.X86_64.profile,frameSize,image] at small ⊢ <;>
      simp at small ⊢ <;> omega

  · have bound := dataRoom g room
    have lo : (plus p.list off+64).toNat ≤ x.toNat :=
      (withinSelf (Nat.le_trans bound.2 g.part) data).1
    rw [dataNat g room] at lo
    exact .inr ⟨withinRegion g.part bound data,by omega⟩
  · have bound := sourceRoom g off
    have range := withinSelf (Nat.le_trans bound.2 g.stackValid) src
    refine .inl ⟨withinRegion g.stackValid bound src,?_⟩
    have hi : x.toNat < (buffers (profile os) p off).input.toNat+32 := range.2
    rw [sourceNat g] at hi
    cases os <;> simp only [profile,Quic.ShellAddress.X86_64.profile,frameSize,image,addrOffset] at hi ⊢ <;> omega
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
    z.readSize .q (plus p.list j) = m.readSize .q (plus p.list j) := by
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
  exact fr _ (tailOutside g h.high hi)

theorem Stored.tail (g : Geometry .receive (profile os) p) (h : Stored os p s m)
    (f : MemoryFrame (tailArea os p off) m z) : Stored os p s z := by
  intro j hj
  refine (MemoryFrame.read64 f _ ?_).trans (h j hj)
  intro a ha hit
  rcases hit with ⟨_,bad⟩ | hit
  · rw [cellNat g hj ha] at bad
    cases os <;> simp only [spillOffset,profile,Quic.ShellAddress.X86_64.profile,frameSize,image] at bad <;> omega
  · exact (g.listApart _ hit.1).1 (.inl (offset_in g.stackValid (cellRoom g hj) ha))

structure Calling (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix) (i off : Nat) (fd : Word)
    (port : Port) (q : Query) (t : Cpu) : Prop where
  ready : Ready os p t port q
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  ctx : t.regs.rbx = p.arg
  list : t.regs.rbp = p.list
  index : t.regs.r12 = BitVec.ofNat 64 i
  log : Journal p w past off ((model os).reader s) ((model os).reader t)
  hit : w.sockets[i]? = some fd
  handle : t.regs.r13 = fd
  ptr : t.regs.r14 = plus p.list off
  room : off+2112 ≤ p.extent
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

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
    exact fun x no => r.outside x (fun hit => no (tailSafe g h.room x hit))
  have loc := ready.2.2.2.1
  have sp : u.regs.rsp = p.frame .receive (profile os) := by
    rw [r.sp]
    split <;> split at loc <;> first | exact loc.2 | contradiction | rw [loc.1,BitVec.sub_add_cancel]
  obtain ⟨rbx,rbp,r12,r13,r14,_,df,fs,gs,csr⟩ := r.keep
  have stable : Stable os p s u := ⟨MemoryFrame.trans h.broad (tailBroad fr),
    h.stored.tail g fr,r.live,sp,df,fs.trans h.fs,gs.trans h.gs,csr.trans h.csr⟩
  refine ⟨⟨stable,?_,rbx.trans h.ctx,rbp.trans h.list,r12.trans h.index,tailJournal g h.log fr⟩,
    h.hit,r13.trans h.handle,r14.trans h.ptr,h.room,r.returned⟩
  rw [r.pc]
  split <;> split at loc <;> first | exact loc.1 | contradiction | rw [loc.1,loc.2]

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
