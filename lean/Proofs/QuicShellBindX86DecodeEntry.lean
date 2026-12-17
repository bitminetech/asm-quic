import Proofs.QuicShellAddressX86_64Equal
import Proofs.QuicShellBindLocal
import Proofs.QuicShellBindX86Name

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

variable {idx : Option Nat}

structure DecoderEntry (os : OS) (p : Key) (s : Cpu) (w : Input) (env : Replies)
    (idx : Option Nat) (t : Cpu) : Prop where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.ms = none
  sp : t.regs.rsp = p.frame .bind (profile os)-8
  pc : t.rip = ShellAddress.Registered.linkedEntry (profile os)+p.slide
  ret : t.mem.readSize .q t.regs.rsp = plus p.entry ((transfer (profile os) (.decode w.address.family idx)).resume)
  pointers : Quic.ShellAddress.X86_64.buffers t = decodeBuffers (profile os) p idx
  data : Named os p w env t.mem
  fit : fitsSlot idx
  df : t.flags.df = false
  fs : t.fsBase = s.fsBase
  gs : t.gsBase = s.gsBase
  csr : t.mxcsr &&& 0xffc0 = s.mxcsr &&& 0xffc0

theorem decodeEntry {cl : Load (profile os)} (e : Loaded .bind os l p s)
    (h : DecoderEntry os p s w env idx t)
    (bind : Binding cl p (.decode w.address.family idx) .decode) :
    Quic.ShellAddress.X86_64.Admitted os cl ⟨t,w.address.family⟩ := by
  have g := e.geometry
  have align := alignedFrame g
  have ext := Bind.decodeRegions g e.decodeText (by omega) h.fit w.address.family
  have inp := Bind.outputRoom g
  have out := (Bind.destRoom g h.fit).1
  have pin := h.data.header
  rw [platform_profile] at pin
  have protect (x : Address) (hit : (Region.mk (ShellAddress.Registered.linkedEntry (profile os)+p.slide) (Quic.ShellAddress.X86_64.bytes os).length).Contains x) :
      ¬ ((p.stack .bind (profile os)).Contains x ∨ p.part.Contains x ∨ (p.buffer .bind).Contains x) := by
    intro changed
    apply (e.decodeText.apart x hit).1
    exact changed.imp_left Or.inl
  have slot := g.callSlot (by cases os <;> rfl)
  have top := callSlotNat g
  have stop : t.regs.rsp.toNat+8 = (p.frame .bind (profile os)).toNat := by rw [h.sp];exact top
  have fits := Nat.lt_of_le_of_lt (Nat.le_of_eq stop) (p.frame .bind (profile os)).isLt
  have fromCall : t.regs.rsp+8 = p.frame .bind (profile os) := by rw [h.sp,BitVec.sub_add_cancel]
  refine ⟨Bind.decodePlacement g e.decodeText bind _ rfl h.ret,?_,fits,?_⟩
  · change Quic.ShellAddress.X86_64.Entry os cl.actualEntry w.address.family t
    rw [Bind.decodeTarget bind]
    refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin,by omega,⟨by omega,Nat.le_of_lt fits⟩,?_,?_,?_,?_,?_,?_,h.df⟩
    · refine Eq.trans ?_ e.decodeImage
      unfold Quic.ShellAddress.X86_64.image
      apply List.map_congr_left
      intro i hi
      have inside := offset_in e.decodeText.code
        (show Quic.HeapFree.Registered.inside (Region.mk (ShellAddress.Registered.linkedEntry (profile os)+p.slide) (Quic.ShellAddress.X86_64.bytes os).length)
          (ShellAddress.Registered.linkedEntry (profile os)+p.slide) (Quic.ShellAddress.X86_64.bytes os).length from
          ⟨Nat.le_refl _,Nat.le_refl _⟩) (List.mem_range.mp hi)
      exact congrArg UInt8.ofBitVec (h.broad _ (protect _ inside))
    · rw [h.pointers,h.sp]
      intro x hx hy
      exact (Bind.destApart g (withinRegion (Bind.destValid g idx) out hx)).1 (withinRegion g.stackValid slot hy)
    · exact fun x hx => e.decodeCanonical x (withinSelf e.decodeText.code hx)
    · rw [h.pointers]
      intro x hx
      obtain ⟨j,hj,rfl⟩ := hx
      exact e.canonicalData _ (.inl (offset_in g.stackValid inp
        (Nat.lt_of_lt_of_le hj (shortSource _))))
    · rw [h.pointers]
      intro x hx
      have hit := withinRegion (Bind.destValid g idx) out hx
      cases idx
      · exact e.listCanonical x hit
      · exact e.canonicalData _ (.inr (.inr (.inr hit)))
    · rw [h.sp]
      exact fun x hx => e.canonicalData x (.inl (Bind.withinRegion g.stackValid slot hx))
    · rw [h.ret];exact e.canonicalCode _ (Bind.decodeRange g w.address.family idx)
  · change canonical (t.regs.rsp+8) = true
    rw [fromCall]
    have fit : 0+1 ≤ frameSize .bind (profile os) := by cases os <;> decide
    have hit := offset_in g.stackValid (g.room _ _ fit (by decide)) (show 0 < 1 by decide)
    exact e.canonicalData _ (.inl (by simpa [plus] using hit))



end Quic.ShellUDP.Bind.X86_64.BindProof
