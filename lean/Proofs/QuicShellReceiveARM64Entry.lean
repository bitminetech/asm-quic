import Proofs.QuicShellAddressARM64Equal
import Proofs.QuicShellReceiveARM64Publish
import Proofs.QuicShellReceiveHeader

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

structure Entered (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix) (i off : Nat) (fd : Word) (d : Datagram) (t : State) : Prop where
  broad : Frame os p s.mem t.mem
  stored : Stored os p s t.mem
  live : t.status = .Running
  sp : t.sp = p.frame .receive (profile os)
  pc : t.pc = (image .receive (profile os)).adapter+p.slide
  ret : t.readReg64 .lr = plus p.entry (Receive.adapterRet (profile os))
  pointers : Quic.ShellAddress.ARM64.buffers t = Receive.buffers (profile os) p off
  ctx : reg t 19 = p.arg
  list : reg t 20 = p.list
  index : reg t 21 = BitVec.ofNat 64 i
  handle : reg t 22 = fd
  hit : w.sockets[i]? = some fd
  data : Source os p off d t.mem
  pending : ∃ old stage, Pending p w past i off d ((model os).reader s) old stage ∧
    Outside p (off+24) 32 stage ((model os).reader t)
  x18 : reg t 18 = reg s 18
  vec : ∀ j : BitVec 5, 8 ≤ j.toNat → j.toNat < 16 →
    ((t.vregs.read j).setWidth 64) = ((s.vregs.read j).setWidth 64)
  tp : t.tpidrEl0 = s.tpidrEl0

theorem adapterEntry {cl : Load (profile os)} (e : Loaded .receive os l p s)
    (h : Entered os p s w past i off fd d t) (bind : Receive.Binding cl p) :
    Quic.ShellAddress.ARM64.Admitted os cl ⟨t,d.family⟩ := by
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
  have protect (x : Address) (hit : (childText (profile os) p (4*(Quic.ShellAddress.ARM64.words os).length)).Contains x) :
      ¬ ((p.stack .receive (profile os)).Contains x ∨ p.part.Contains x) := by
    intro changed
    apply (e.child.apart x hit).1
    exact changed.elim (fun stack => .inl (.inl stack)) (fun part => .inr ⟨rfl,part⟩)
  have places := Receive.placement g e.child bind (Quic.ShellAddress.ARM64.key os cl ⟨t,d.family⟩) rfl h.ret
  have size : (Quic.ShellAddress.ARM64.serialized os).length = 4 * (Quic.ShellAddress.ARM64.words os).length := by cases os <;> rfl
  refine ⟨by rw [size];exact places,?_⟩
  change Quic.ShellAddress.ARM64.Entry os cl.actualEntry d.family t
  rw [bind.target]
  refine ⟨by rw [h.pointers];exact ext,?_,h.pc,h.live,by rw [h.pointers];exact pin,by rw [h.sp];exact align,?_,e.child.code,?_,?_⟩
  · intro i
    obtain ⟨al,exe,word⟩ := e.adapter i
    have fit : 4*i.val+4 ≤ (Receive.childText (profile os) p (4*(Quic.ShellAddress.ARM64.words os).length)).size := by
      change 4*i.val+4 ≤ 4*(Quic.ShellAddress.ARM64.words os).length
      omega
    have aside := inside_offset e.child.code fit (by decide)
    exact ⟨al,(MemoryFrame.executable h.broad _ _).trans exe,
      (MemoryFrame.read32 h.broad _ (fun _ hj =>
        protect _ (offset_in e.child.code aside hj))).trans word⟩
  · rw [h.ret]
    have pos : (plus p.entry (Receive.adapterRet (profile os))).toNat =
        p.entry.toNat + Receive.adapterRet (profile os) :=
      offset_nat g.code (d := Receive.adapterRet (profile os)) (w := 1)
        (by change _ ≤ (image .receive (profile os)).code.length;cases os <;> decide) (by decide)
    have start : p.entry.toNat%4 = 0 := by
      have nz : 0 < (words (image .receive (profile os)).code).length := by cases os <;> decide
      simpa [plus] using (e.program ⟨0,nz⟩).1
    have mul : Receive.adapterRet (profile os)%4 = 0 := by cases os <;> decide
    rw [pos];omega
  · intro i n fits
    rw [h.pointers]
    apply h.broad.readable
    exact e.stackRead _ _ (subroom inp (Nat.lt_of_le_of_lt inp.2
      (by rw [g.stack_nat];exact p.sp.isLt)) i n (Nat.le_trans fits (shortSource _)))
  · intro i n fits
    rw [h.pointers,h.broad.writeable]
    exact e.listWrite _ _ (subroom out (Nat.lt_of_le_of_lt out.2 g.endPtr) i n fits)

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
