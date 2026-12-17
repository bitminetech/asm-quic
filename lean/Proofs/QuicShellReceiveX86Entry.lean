import Proofs.QuicShellAddressX86_64Equal
import Proofs.QuicShellReceiveX86Publish
import Proofs.QuicShellReceiveHeader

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

structure Entered (os : OS) (p : Key) (s : Cpu) (w : Input) (past : Prefix) (i off : Nat) (fd : Word) (d : Datagram) (t : Cpu) : Prop where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.ms = none
  sp : t.regs.rsp = p.frame .receive (profile os)-8
  pc : t.rip = (image .receive (profile os)).adapter+p.slide
  ret : t.mem.readSize .q t.regs.rsp = plus p.entry (Receive.adapterRet (profile os))
  pointers : Quic.ShellAddress.X86_64.buffers t = Receive.buffers (profile os) p off
  ctx : t.regs.rbx = p.arg
  list : t.regs.rbp = p.list
  index : t.regs.r12 = BitVec.ofNat 64 i
  handle : t.regs.r13 = fd
  hit : w.sockets[i]? = some fd
  data : Source os p off d t.mem
  pending : ∃ old stage, Pending p w past i off d ((model os).reader s) old stage ∧
    Outside p (off+24) 32 stage ((model os).reader t)
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem adapterEntry {cl : Load (profile os)} (e : Loaded .receive os l p s)
    (h : Entered os p s w past i off fd d t) (bind : Receive.Binding cl p) :
    Quic.ShellAddress.X86_64.Admitted os cl ⟨t,d.family⟩ := by
  have g := e.geometry
  obtain ⟨_,_,pending,_⟩ := h.pending
  have room := pending.room
  have align := alignedFrame g
  have ext := Receive.regions g e.child (by omega) room pending.log.align d.family
  have inp := sourceRoom g off
  have out := outputRoom g room
  have pin := h.data.header
  have osEq : platform (profile os) = os := by cases os <;> rfl
  rw [osEq] at pin
  have protect (x : Address) (hit : (childText (profile os) p (Quic.ShellAddress.X86_64.bytes os).length).Contains x) :
      ¬ ((p.stack .receive (profile os)).Contains x ∨ p.part.Contains x) := by
    intro changed
    apply (e.child.apart x hit).1
    exact changed.elim (fun stack => .inl (.inl stack)) (fun part => .inr ⟨rfl,part⟩)
  have slot := g.callSlot (by cases os <;> rfl)
  have top := callSlotNat g
  have stop : t.regs.rsp.toNat+8 = (p.frame .receive (profile os)).toNat := by rw [h.sp];exact top
  have fits := Nat.lt_of_le_of_lt (Nat.le_of_eq stop) (p.frame .receive (profile os)).isLt
  have fromCall : t.regs.rsp+8 = p.frame .receive (profile os) := by rw [h.sp,BitVec.sub_add_cancel]
  refine ⟨Receive.placement g e.child bind _ rfl h.ret,?_,fits,?_⟩
  · change Quic.ShellAddress.X86_64.Entry os cl.actualEntry d.family t
    rw [bind.target]
    refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin,by omega,⟨by omega,Nat.le_of_lt fits⟩,?_,?_,?_,?_,?_,?_,h.df⟩
    · refine Eq.trans ?_ e.adapter
      unfold Quic.ShellAddress.X86_64.image
      apply List.map_congr_left
      intro i hi
      have inside := offset_in e.child.code
        (show Quic.HeapFree.Registered.inside (Receive.childText (profile os) p (Quic.ShellAddress.X86_64.bytes os).length)
          ((image .receive (profile os)).adapter+p.slide) (Quic.ShellAddress.X86_64.bytes os).length from
          ⟨Nat.le_refl _,Nat.le_refl _⟩) (List.mem_range.mp hi)
      exact congrArg UInt8.ofBitVec (h.broad _ (protect _ inside))
    · rw [h.pointers,h.sp]
      intro x hx hy
      exact (g.listApart x (withinRegion g.part out hx)).1 (.inl (withinRegion g.stackValid slot hy))
    · exact fun x hx => e.adapterCanonical x (withinSelf e.child.code hx)
    · rw [h.pointers]
      intro x hx
      obtain ⟨j,hj,rfl⟩ := hx
      exact e.canonicalData _ (.inl (offset_in g.stackValid inp
        (Nat.lt_of_lt_of_le hj (shortSource _))))
    · rw [h.pointers]
      exact fun x hx => e.listCanonical x (withinRegion g.part out hx)
    · rw [h.sp]
      exact fun x hx => e.canonicalData x (.inl (Receive.withinRegion g.stackValid slot hx))
    · rw [h.ret];exact e.canonicalCode _ (Receive.adapterRange g)
  · change canonical (t.regs.rsp+8) = true
    rw [fromCall]
    have fit : 0+1 ≤ frameSize .receive (profile os) := by cases os <;> decide
    have hit := offset_in g.stackValid (g.room _ _ fit (by decide)) (show 0 < 1 by decide)
    exact e.canonicalData _ (.inl (by simpa [plus] using hit))


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
