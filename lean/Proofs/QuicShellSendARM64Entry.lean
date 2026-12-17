import Proofs.QuicShellSockaddrARM64Equal
import Proofs.QuicShellSendPeer
import Proofs.QuicShellSendARM64Rows
import Proofs.QuicShellSendCursor

namespace Quic.ShellUDP.ARM64.SendProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellSend (Input Row Packet occupied)
variable {w : Input}

open Quic.ShellSend (Peer)
variable {off next : Nat} {d : Packet} {fd : Word}

theorem partByte (g : Geometry .send (profile os) p) (f : Frame os p m z) :
    ∀ x, p.part.Contains x → z.read8 x = m.read8 x :=
  fun x hit => f.outside x (fun stack => (g.listApart x hit).1 (.inl stack))

theorem packetRead (g : Geometry .send (profile os) p) (f : Frame os p s.mem t.mem)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d) (room : off+64 ≤ p.extent) :
    t.mem.read64 (Send.buffers (profile os) p off).input = BitVec.ofNat 64 d.peer.family.portableCode ∧
    t.mem.read64 ((Send.buffers (profile os) p off).input + 8) =
      (ShellSockaddr.portAt t.mem.read8 (Send.buffers (profile os) p off).input).zeroExtend 64 := by
  have peer := Send.peerBytes g room pk t.mem.read8 (partByte g f)
  rw [peer.1]
  have family := partWord g f (d := off+24) (by omega)
  have port := partWord g f (d := off+32) (by omega)
  rw [← Send.plus_add] at family port
  refine ⟨family.trans (Option.some.inj pk.family),?_⟩
  change t.mem.read64 (plus p.list off+24+8) = _
  rw [BitVec.add_assoc]
  exact port.trans (Option.some.inj pk.port)

structure Entered (os : OS) (p : Key) (s : State) (w : Input) (off next : Nat) (fd : Word) (t : State) : Prop where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.status = .Running
  sp : t.sp = p.frame .send (profile os)
  pc : t.pc = (image .send (profile os)).adapter+p.slide
  ret : t.readReg64 .lr = plus p.entry (Send.adapterRet (profile os))
  pointers : Quic.ShellSockaddr.ARM64.buffers t = Send.buffers (profile os) p off
  ctx : reg t 19 = p.arg
  here : reg t 20 = plus p.list next
  limit : reg t 21 = plus p.list (Send.stop w)
  row : reg t 22 = plus p.list off
  descriptor : reg t 24 = fd
  aligned : next % 8 = 0
  startAligned : off % 8 = 0
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem adapterEntry {cl : Load (profile os)} (e : Loaded .send os l p s)
    (h : Entered os p s w off next fd t)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent) (bind : Send.Binding cl p) :
    Quic.ShellSockaddr.ARM64.Admitted os cl ⟨t,d.peer.family⟩ := by
  have g := e.geometry
  have align := alignedFrame g
  have ext := Send.regions g e.child (by omega) room h.startAligned
  have pin := packetRead g h.broad pk room
  have inp := Send.inputRoom g room
  have out := Send.outputRoom g off
  have len := Send.lengthRoom g off
  have places := Send.placement g e.child bind (Quic.ShellSockaddr.ARM64.key os cl ⟨t,d.peer.family⟩) rfl h.ret
  have size : (Quic.ShellSockaddr.ARM64.serialized os).length = 4 * (Quic.ShellSockaddr.ARM64.words os).length := by cases os <;> rfl
  refine ⟨by rw [size];exact places,?_⟩
  change Quic.ShellSockaddr.ARM64.Entry os cl.actualEntry d.peer.family t
  rw [bind.target]
  refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin.1,
    by rw [h.pointers];exact pin.2,by rw [h.sp];exact align,?_,e.child.code,?_,?_,?_⟩
  · intro i
    obtain ⟨al,exe,word⟩ := e.adapter i
    have fit : 4*i.val+4 ≤ (Send.childText (profile os) p (4*(Quic.ShellSockaddr.ARM64.words os).length)).size := by
      change 4*i.val+4 ≤ 4*(Quic.ShellSockaddr.ARM64.words os).length
      omega
    have aside := inside_offset e.child.code fit (by decide)
    exact ⟨al,(MemoryFrame.executable h.broad _ _).trans exe,
      (MemoryFrame.read32 h.broad _ (fun _ hj stack =>
        (e.child.apart _ (offset_in e.child.code aside hj)).1 (.inl stack))).trans word⟩
  · rw [h.ret]
    have pos : (plus p.entry (Send.adapterRet (profile os))).toNat =
        p.entry.toNat + Send.adapterRet (profile os) :=
      offset_nat g.code (d := Send.adapterRet (profile os)) (w := 1)
        (by change _ ≤ (image .send (profile os)).code.length;cases os <;> decide) (by decide)
    have start : p.entry.toNat%4 = 0 := by
      have nz : 0 < (words (image .send (profile os)).code).length := by cases os <;> decide
      simpa [plus] using (e.program ⟨0,nz⟩).1
    have mul : Send.adapterRet (profile os)%4 = 0 := by cases os <;> decide
    rw [pos];omega
  · intro i n fits
    rw [h.pointers]
    apply h.broad.readable
    apply e.listRead
    have top := g.endPtr
    exact Send.subroom inp (Nat.lt_of_le_of_lt inp.2 top) i n fits
  · intro i n fits
    rw [h.pointers,h.broad.writeable]
    exact e.stackWrite _ _ (Send.subroom out (Nat.lt_of_le_of_lt out.2
      (by rw [g.stack_nat];exact p.sp.isLt)) i n fits)
  · rw [h.pointers,h.broad.writeable]
    exact e.stackWrite _ _ len

end Quic.ShellUDP.ARM64.SendProof
