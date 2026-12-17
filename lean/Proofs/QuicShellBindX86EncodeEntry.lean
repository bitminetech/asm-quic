import Proofs.QuicShellSockaddrX86_64Equal
import Proofs.QuicShellBindPeer
import Proofs.QuicShellBindX86Only

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report}

theorem requestBytes (g : Geometry .bind (profile os) p) (f : Frame os p m z) :
    ∀ x, p.request.Contains x → z.read x = m.read x :=
  fun x hit => f x (fun bad => (g.requestApart x hit).1 (bad.imp_left Or.inl))

theorem packetRead (g : Geometry .bind (profile os) p) (f : Frame os p s.mem t.mem)
    (pk : Inputs (platform (profile os)) ((model os).reader s) p w) :
    t.mem.readSize .q p.input = BitVec.ofNat 64 w.address.family.portableCode ∧
    t.mem.readSize .q (p.input+8) =
      (ShellSockaddr.portAt t.mem.read p.input).zeroExtend 64 := by
  have peer := Bind.peerBytes g pk _ (requestBytes g f)
  rw [peer.1]
  constructor
  · simpa using familyAt (os := os) (s := s) (u := t) g pk f
  · refine (MemoryFrame.read64 f _ ?_).trans (Option.some.inj pk.port)
    intro j hj hit
    exact (g.requestApart _ (offset_in g.request (Bind.requestSub g (i := 8)
      (w := 8) (by decide) (by decide)) hj)).1 (hit.imp_left Or.inl)

structure EncodedEntry (os : OS) (p : Key) (s : Cpu) (w : Input) (r : Report) (fd : Word) (t : Cpu) : Prop extends Kept os p s t r (some fd) where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.ms = none
  sp : t.regs.rsp = p.frame .bind (profile os)-8
  pc : t.rip = ShellSockaddr.Registered.linkedEntry (profile os)+p.slide
  ret : t.mem.readSize .q t.regs.rsp = resume (profile os) p (.encode w.address)
  pointers : Quic.ShellSockaddr.X86_64.buffers t = encodeBuffers (profile os) p
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem encodeEntry {cl : Load (profile os)} (e : Loaded .bind os l p s)
    (h : EncodedEntry os p s w r fd t)
    (pk : Inputs (platform (profile os)) ((model os).reader s) p w)
    (bind : Binding cl p (.encode w.address) .encode) :
    Quic.ShellSockaddr.X86_64.Admitted os cl ⟨t,w.address.family⟩ := by
  have g := e.geometry
  have align := alignedFrame g
  have ext := Bind.encodeRegions g e.encodeText (by omega)
  have pin := packetRead g h.broad pk
  have inp := Bind.inputRoom p
  have out := Bind.outputRoom g
  have len := Bind.lengthRoom g
  have slot := g.callSlot (by cases os <;> rfl)
  have top := callSlotNat g
  have stop : t.regs.rsp.toNat+8 = (p.frame .bind (profile os)).toNat := by rw [h.sp];exact top
  have fits := Nat.lt_of_le_of_lt (Nat.le_of_eq stop) (p.frame .bind (profile os)).isLt
  have fromCall : t.regs.rsp+8 = p.frame .bind (profile os) := by rw [h.sp,BitVec.sub_add_cancel]
  refine ⟨Bind.encodePlacement g e.encodeText bind _ rfl h.ret,?_,fits,?_⟩
  · change Quic.ShellSockaddr.X86_64.Entry os cl.actualEntry w.address.family t
    rw [Bind.encodeTarget bind]
    refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin.1,
      by rw [h.pointers];exact pin.2,by omega,⟨by omega,Nat.le_of_lt fits⟩,?_,?_,?_,?_,?_,?_,?_,?_,h.df⟩
    · refine Eq.trans ?_ e.encodeImage
      unfold Quic.ShellSockaddr.X86_64.image
      apply List.map_congr_left
      intro i hi
      have inside := offset_in e.encodeText.code
        (show Quic.HeapFree.Registered.inside (Region.mk (ShellSockaddr.Registered.linkedEntry (profile os) + p.slide) (Quic.ShellSockaddr.X86_64.bytes os).length)
          (ShellSockaddr.Registered.linkedEntry (profile os)+p.slide) (Quic.ShellSockaddr.X86_64.bytes os).length from
          ⟨Nat.le_refl _,Nat.le_refl _⟩) (List.mem_range.mp hi)
      exact congrArg UInt8.ofBitVec (h.broad _ (fun hit => (e.encodeText.apart _ inside).1 (hit.imp_left Or.inl)))
    · rw [h.pointers]
      intro x hx hy
      have a := Bind.withinSelf ext.outputExtent.2 hx
      have b := Bind.withinSelf (Nat.le_of_lt fits) hy
      have left := a.1
      have right := b.2
      change (encodeBuffers (profile os) p).output.toNat ≤ x.toNat at left
      change x.toNat < t.regs.rsp.toNat + 8 at right
      rw [Bind.outputNat g] at left;omega
    · rw [h.pointers]
      intro x hx hy
      have a := Bind.withinSelf ext.lengthExtent.2 hx
      have b := Bind.withinSelf (Nat.le_of_lt fits) hy
      have left := a.1
      have right := b.2
      change (encodeBuffers (profile os) p).length.toNat ≤ x.toNat at left
      change x.toNat < t.regs.rsp.toNat + 8 at right
      rw [Bind.lengthNat g] at left;omega
    · exact fun x hx => e.encodeCanonical x (Bind.withinSelf e.encodeText.code hx)
    · rw [h.pointers]
      exact fun x hx => e.inputCanonical x (Bind.withinRegion g.request inp hx)
    · rw [h.pointers]
      exact fun x hx => e.canonicalData x (.inl (Bind.withinRegion g.stackValid out hx))
    · rw [h.pointers]
      exact fun x hx => e.canonicalData x (.inl (Bind.withinRegion g.stackValid len hx))
    · rw [h.sp]
      exact fun x hx => e.canonicalData x (.inl (Bind.withinRegion g.stackValid slot hx))
    · rw [h.ret];exact e.canonicalCode _ (Bind.encodeRange g w.address)
  · change canonical (t.regs.rsp+8) = true
    rw [fromCall]
    have fit : 0+1 ≤ frameSize .bind (profile os) := by cases os <;> decide
    have hit := offset_in g.stackValid (g.room _ _ fit (by decide)) (show 0 < 1 by decide)
    exact e.canonicalData _ (.inl (by simpa [plus] using hit))


end Quic.ShellUDP.Bind.X86_64.BindProof
