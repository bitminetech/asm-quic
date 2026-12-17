import Proofs.QuicShellAddressARM64Equal
import Proofs.QuicShellBindLocal
import Proofs.QuicShellBindARM64Name

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

variable {idx : Option Nat}

structure DecoderEntry (os : OS) (p : Key) (s : State) (w : Input) (env : Replies)
    (idx : Option Nat) (t : State) : Prop where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.status = .Running
  sp : t.sp = p.frame .bind (profile os)
  pc : t.pc = ShellAddress.Registered.linkedEntry (profile os)+p.slide
  ret : t.readReg64 .lr = plus p.entry ((transfer (profile os) (.decode w.address.family idx)).resume)
  pointers : Quic.ShellAddress.ARM64.buffers t = decodeBuffers (profile os) p idx
  data : Named os p w env t.mem
  fit : fitsSlot idx
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem decodeEntry {cl : Load (profile os)} (e : Loaded .bind os l p s)
    (h : DecoderEntry os p s w env idx t)
    (bind : Binding cl p (.decode w.address.family idx) .decode) :
    Quic.ShellAddress.ARM64.Admitted os cl ⟨t,w.address.family⟩ := by
  have g := e.geometry
  have align := alignedFrame g
  have ext := Bind.decodeRegions g e.decodeText (by omega) h.fit w.address.family
  have inp := Bind.outputRoom g
  have out := (Bind.destRoom g h.fit).1
  have pin := h.data.header
  rw [platform_profile] at pin
  have protect (x : Address) (hit : (Region.mk (ShellAddress.Registered.linkedEntry (profile os)+p.slide) (4*(Quic.ShellAddress.ARM64.words os).length)).Contains x) :
      ¬ ((p.stack .bind (profile os)).Contains x ∨ p.part.Contains x ∨ (p.buffer .bind).Contains x) := by
    intro changed
    apply (e.decodeText.apart x hit).1
    exact changed.imp_left Or.inl
  have places := Bind.decodePlacement g e.decodeText bind (Quic.ShellAddress.ARM64.key os cl ⟨t,w.address.family⟩) rfl h.ret
  have size : (Quic.ShellAddress.ARM64.serialized os).length = 4 * (Quic.ShellAddress.ARM64.words os).length := by cases os <;> rfl
  refine ⟨by rw [size];exact places,?_⟩
  change Quic.ShellAddress.ARM64.Entry os cl.actualEntry w.address.family t
  rw [Bind.decodeTarget bind]
  refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin,by rw [h.sp];exact align,?_,e.decodeText.code,?_,?_⟩
  · intro i
    obtain ⟨al,exe,word⟩ := e.decodeImage i
    have fit : 4*i.val+4 ≤ (Region.mk (ShellAddress.Registered.linkedEntry (profile os)+p.slide) (4*(Quic.ShellAddress.ARM64.words os).length)).size := by
      change 4*i.val+4 ≤ 4*(Quic.ShellAddress.ARM64.words os).length
      omega
    have aside := inside_offset e.decodeText.code fit (by decide)
    exact ⟨al,(MemoryFrame.executable h.broad _ _).trans exe,
      (MemoryFrame.read32 h.broad _ (fun _ hj =>
        protect _ (offset_in e.decodeText.code aside hj))).trans word⟩
  · rw [h.ret]
    have pos : (plus p.entry ((transfer (profile os) (.decode w.address.family idx)).resume)).toNat =
        p.entry.toNat + (transfer (profile os) (.decode w.address.family idx)).resume :=
      offset_nat g.code (d := (transfer (profile os) (.decode w.address.family idx)).resume) (w := 1)
        (by change _ ≤ (image .bind (profile os)).code.length;cases idx <;> cases os <;> simp only [transfer,ordinal] <;> decide) (by decide)
    have start : p.entry.toNat%4 = 0 := by
      have nz : 0 < (words (image .bind (profile os)).code).length := by cases os <;> decide
      simpa [plus] using (e.program ⟨0,nz⟩).1
    have mul : (transfer (profile os) (.decode w.address.family idx)).resume%4 = 0 := by cases idx <;> cases os <;> simp only [transfer,ordinal] <;> decide
    rw [pos];omega
  · intro i n fits
    rw [h.pointers]
    apply h.broad.readable
    exact e.stackRead _ _ (subroom inp (Nat.lt_of_le_of_lt inp.2
      (by rw [g.stack_nat];exact p.sp.isLt)) i n (Nat.le_trans fits (shortSource _)))
  · intro i n fits
    rw [h.pointers,h.broad.writeable]
    by_cases pos : 0 < n
    · have part := Bind.outputSub g h.fit fits pos
      cases idx
      · exact e.listWrite _ _ part
      · exact e.contextWrite _ _ part
    · have : n = 0 := by omega
      simp [this,Memory.canWrite,Memory.allPerm]


end Quic.ShellUDP.Bind.ARM64.BindProof
