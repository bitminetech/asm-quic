import Proofs.QuicShellSockaddrARM64Equal
import Proofs.QuicShellBindPeer
import Proofs.QuicShellBindARM64Only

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

open Quic.ShellBind (Report)
variable {r : Report}

theorem requestBytes (g : Geometry .bind (profile os) p) (f : Frame os p m z) :
    ∀ x, p.request.Contains x → z.read8 x = m.read8 x :=
  fun x hit => f.outside x (fun bad => (g.requestApart x hit).1 (bad.imp_left Or.inl))

theorem packetRead (g : Geometry .bind (profile os) p) (f : Frame os p s.mem t.mem)
    (pk : Inputs (platform (profile os)) ((model os).reader s) p w) :
    t.mem.read64 p.input = BitVec.ofNat 64 w.address.family.portableCode ∧
    t.mem.read64 (p.input+8) =
      (ShellSockaddr.portAt t.mem.read8 p.input).zeroExtend 64 := by
  have peer := Bind.peerBytes g pk _ (requestBytes g f)
  rw [peer.1]
  constructor
  · simpa using familyAt (os := os) (s := s) (u := t) g pk f
  · refine (MemoryFrame.read64 f _ ?_).trans (Option.some.inj pk.port)
    intro j hj hit
    exact (g.requestApart _ (offset_in g.request (Bind.requestSub g (i := 8)
      (w := 8) (by decide) (by decide)) hj)).1 (hit.imp_left Or.inl)

structure EncodedEntry (os : OS) (p : Key) (s : State) (w : Input) (r : Report) (fd : Word) (t : State) : Prop extends Kept os p s t r (some fd) where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.status = .Running
  sp : t.sp = p.frame .bind (profile os)
  pc : t.pc = ShellSockaddr.Registered.linkedEntry (profile os)+p.slide
  ret : t.readReg64 .lr = resume (profile os) p (.encode w.address)
  pointers : Quic.ShellSockaddr.ARM64.buffers t = encodeBuffers (profile os) p
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem encodeEntry {cl : Load (profile os)} (e : Loaded .bind os l p s)
    (h : EncodedEntry os p s w r fd t)
    (pk : Inputs (platform (profile os)) ((model os).reader s) p w)
    (bind : Binding cl p (.encode w.address) .encode) :
    Quic.ShellSockaddr.ARM64.Admitted os cl ⟨t,w.address.family⟩ := by
  have g := e.geometry
  have align := alignedFrame g
  have ext := Bind.encodeRegions g e.encodeText (by omega)
  have pin := packetRead g h.broad pk
  have inp := Bind.inputRoom p
  have out := Bind.outputRoom g
  have len := Bind.lengthRoom g
  have places := Bind.encodePlacement g e.encodeText bind (Quic.ShellSockaddr.ARM64.key os cl ⟨t,w.address.family⟩) rfl h.ret
  have size : (Quic.ShellSockaddr.ARM64.serialized os).length = 4 * (Quic.ShellSockaddr.ARM64.words os).length := by cases os <;> rfl
  refine ⟨by rw [size];exact places,?_⟩
  change Quic.ShellSockaddr.ARM64.Entry os cl.actualEntry w.address.family t
  rw [Bind.encodeTarget bind]
  refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin.1,
    by rw [h.pointers];exact pin.2,by rw [h.sp];exact align,?_,e.encodeText.code,?_,?_,?_⟩
  · intro i
    obtain ⟨al,exe,word⟩ := e.encodeImage i
    have fit : 4*i.val+4 ≤ (Region.mk (ShellSockaddr.Registered.linkedEntry (profile os) + p.slide) (4*(Quic.ShellSockaddr.ARM64.words os).length)).size := by
      change 4*i.val+4 ≤ 4*(Quic.ShellSockaddr.ARM64.words os).length
      omega
    have aside := inside_offset e.encodeText.code fit (by decide)
    exact ⟨al,(MemoryFrame.executable h.broad _ _).trans exe,
      (MemoryFrame.read32 h.broad _ (fun _ hj stack =>
        (e.encodeText.apart _ (offset_in e.encodeText.code aside hj)).1 (stack.imp_left Or.inl))).trans word⟩
  · rw [h.ret]
    have pos : (resume (profile os) p (.encode w.address)).toNat =
        p.entry.toNat + (transfer (profile os) (.encode w.address)).resume :=
      offset_nat g.code (d := (transfer (profile os) (.encode w.address)).resume) (w := 1)
        (by change _ ≤ (image .bind (profile os)).code.length;cases os <;> simp only [transfer,ordinal] <;> decide) (by decide)
    have start : p.entry.toNat%4 = 0 := by
      have nz : 0 < (words (image .bind (profile os)).code).length := by cases os <;> decide
      simpa [plus] using (e.program ⟨0,nz⟩).1
    have mul : (transfer (profile os) (.encode w.address)).resume%4 = 0 := by cases os <;> simp only [transfer,ordinal] <;> decide
    rw [pos];omega
  · intro i n fits
    rw [h.pointers]
    apply h.broad.readable
    by_cases pos : 0 < n
    · exact e.inputRead _ _ (Bind.requestSub g fits pos)
    · have : n = 0 := by omega
      simp [this,Memory.canRead,Memory.allPerm,Memory.allNoLazyFree]
  · intro i n fits
    rw [h.pointers,h.broad.writeable]
    exact e.stackWrite _ _ (Bind.subroom out (Nat.lt_of_le_of_lt out.2
      (by rw [g.stack_nat];exact p.sp.isLt)) i n fits)
  · rw [h.pointers,h.broad.writeable]
    exact e.stackWrite _ _ len


end Quic.ShellUDP.Bind.ARM64.BindProof
