import Proofs.QuicShellSockaddrX86_64Equal
import Proofs.QuicShellSendPeer
import Proofs.QuicShellSendX86Rows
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

open Quic.ShellSend (Peer)
variable {off next : Nat} {d : Packet} {fd : Word}

theorem partByte (g : Geometry .send (profile os) p) (f : Frame os p m z) :
    ∀ x, p.part.Contains x → z.read x = m.read x :=
  fun x hit => f x (fun stack => (g.listApart x hit).1 (.inl stack))

theorem packetRead (g : Geometry .send (profile os) p) (f : Frame os p s.mem t.mem)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d) (room : off+64 ≤ p.extent) :
    t.mem.readSize .q (Send.buffers (profile os) p off).input = BitVec.ofNat 64 d.peer.family.portableCode ∧
    t.mem.readSize .q ((Send.buffers (profile os) p off).input + 8) =
      (ShellSockaddr.portAt t.mem.read (Send.buffers (profile os) p off).input).zeroExtend 64 := by
  have peer := Send.peerBytes g room pk t.mem.read (partByte g f)
  rw [peer.1]
  have family := partWord g f (d := off+24) (by omega)
  have port := partWord g f (d := off+32) (by omega)
  rw [← Send.plus_add] at family port
  refine ⟨family.trans (Option.some.inj pk.family),?_⟩
  change t.mem.readSize .q (plus p.list off+24+8) = _
  rw [BitVec.add_assoc]
  exact port.trans (Option.some.inj pk.port)

structure Entered (os : OS) (p : Key) (s : Cpu) (w : Input) (off next : Nat) (fd : Word) (t : Cpu) : Prop where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.ms = none
  sp : t.regs.rsp = p.frame .send (profile os)-8
  pc : t.rip = (image .send (profile os)).adapter+p.slide
  ret : t.mem.readSize .q t.regs.rsp = plus p.entry (Send.adapterRet (profile os))
  pointers : Quic.ShellSockaddr.X86_64.buffers t = Send.buffers (profile os) p off
  ctx : t.regs.rbx = p.arg
  here : t.regs.rbp = plus p.list next
  limit : t.regs.r12 = plus p.list (Send.stop w)
  row : t.regs.r13 = plus p.list off
  descriptor : t.regs.r14 = fd
  aligned : next % 8 = 0
  startAligned : off % 8 = 0
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem callSlotNat (g : Geometry .send (profile os) p) :
    (p.frame .send (profile os)-8).toNat + 8 = (p.frame .send (profile os)).toNat := by
  have low := g.low
  have fn := g.frame_nat
  have sz : (profile os).stack = 8 := by cases os <;> rfl
  have eq := sub_fit (p.frame .send (profile os)) (d := 8) (by omega)
  change (_ - BitVec.ofNat 64 8).toNat + 8 = _
  rw [eq];omega

theorem adapterEntry {cl : Load (profile os)} (e : Loaded .send os l p s)
    (h : Entered os p s w off next fd t)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent) (bind : Send.Binding cl p) :
    Quic.ShellSockaddr.X86_64.Admitted os cl ⟨t,d.peer.family⟩ := by
  have g := e.geometry
  have align := alignedFrame g
  have ext := Send.regions g e.child (by omega) room h.startAligned
  have pin := packetRead g h.broad pk room
  have inp := Send.inputRoom g room
  have out := Send.outputRoom g off
  have len := Send.lengthRoom g off
  have slot := g.callSlot (by cases os <;> rfl)
  have top := callSlotNat g
  have stop : t.regs.rsp.toNat+8 = (p.frame .send (profile os)).toNat := by rw [h.sp];exact top
  have fits := Nat.lt_of_le_of_lt (Nat.le_of_eq stop) (p.frame .send (profile os)).isLt
  have fromCall : t.regs.rsp+8 = p.frame .send (profile os) := by rw [h.sp,BitVec.sub_add_cancel]
  refine ⟨Send.placement g e.child bind _ rfl h.ret,?_,fits,?_⟩
  · change Quic.ShellSockaddr.X86_64.Entry os cl.actualEntry d.peer.family t
    rw [bind.target]
    refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin.1,
      by rw [h.pointers];exact pin.2,by omega,⟨by omega,Nat.le_of_lt fits⟩,?_,?_,?_,?_,?_,?_,?_,?_,h.df⟩
    · refine Eq.trans ?_ e.adapter
      unfold Quic.ShellSockaddr.X86_64.image
      apply List.map_congr_left
      intro i hi
      have inside := offset_in e.child.code
        (show Quic.HeapFree.Registered.inside (Send.childText (profile os) p (Quic.ShellSockaddr.X86_64.bytes os).length)
          ((image .send (profile os)).adapter+p.slide) (Quic.ShellSockaddr.X86_64.bytes os).length from
          ⟨Nat.le_refl _,Nat.le_refl _⟩) (List.mem_range.mp hi)
      exact congrArg UInt8.ofBitVec (h.broad _ (fun hit => (e.child.apart _ inside).1 (.inl hit)))
    · rw [h.pointers]
      intro x hx hy
      have a := Send.withinSelf ext.outputExtent.2 hx
      have b := Send.withinSelf (Nat.le_of_lt fits) hy
      have left := a.1
      have right := b.2
      change (Send.buffers (profile os) p off).output.toNat ≤ x.toNat at left
      change x.toNat < t.regs.rsp.toNat + 8 at right
      rw [Send.outputNat g] at left;omega
    · rw [h.pointers]
      intro x hx hy
      have a := Send.withinSelf ext.lengthExtent.2 hx
      have b := Send.withinSelf (Nat.le_of_lt fits) hy
      have left := a.1
      have right := b.2
      change (Send.buffers (profile os) p off).length.toNat ≤ x.toNat at left
      change x.toNat < t.regs.rsp.toNat + 8 at right
      rw [Send.lengthNat g] at left;omega
    · exact fun x hx => e.adapterCanonical x (Send.withinSelf e.child.code hx)
    · rw [h.pointers]
      exact fun x hx => e.listCanonical x (Send.withinRegion g.part inp hx)
    · rw [h.pointers]
      exact fun x hx => e.canonicalData x (.inl (Send.withinRegion g.stackValid out hx))
    · rw [h.pointers]
      exact fun x hx => e.canonicalData x (.inl (Send.withinRegion g.stackValid len hx))
    · rw [h.sp]
      exact fun x hx => e.canonicalData x (.inl (Send.withinRegion g.stackValid slot hx))
    · rw [h.ret];exact e.canonicalCode _ (Send.adapterRange g)
  · change canonical (t.regs.rsp+8) = true
    rw [fromCall]
    have fit : 0+1 ≤ frameSize .send (profile os) := by cases os <;> decide
    have hit := offset_in g.stackValid (g.room _ _ fit (by decide)) (show 0 < 1 by decide)
    exact e.canonicalData _ (.inl (by simpa [plus] using hit))

end Quic.ShellUDP.X86_64.SendProof
