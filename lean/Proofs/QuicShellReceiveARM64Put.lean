import Proofs.QuicShellReceiveARM64Provider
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

open Quic.ShellSockaddr (Within nativeFamily nativeLength)
variable {d : Datagram}

theorem exterior (os : OS) {start width : Nat} {allow : Address → Prop}
    (fr : MemoryFrame allow t.mem u.mem)
    (safe : ∀ j, j < p.extent → j < start ∨ start+width ≤ j → ¬ allow (plus p.list j)) :
    Outside p start width ((model os).reader t) ((model os).reader u) := by
  refine ⟨?_,fun j fit h => fr.outside _ (safe j fit h)⟩
  intro j _ fit h
  apply congrArg some
  apply MemoryFrame.read64 fr
  intro k hk
  rw [plus_add]
  exact safe _ (by omega) (by omega)

theorem writeEvent (g : Geometry .receive (profile os) p) {j : Nat} {value : Word}
    (fit : j+8 ≤ p.extent) (mem : u.mem = t.mem.write64 (plus p.list j) value) :
    Put p j value ((model os).reader t) ((model os).reader u) ∧
    MemoryFrame p.part.Contains t.mem u.mem := by
  have fr : MemoryFrame (Within (plus p.list j) 8) t.mem u.mem := by
    rw [mem];exact MemoryFrame.word _ _ _ (fun b hb => ⟨b,hb,rfl⟩)
  refine ⟨⟨exterior os fr ?_,?_⟩,MemoryFrame.weaken fr
    (fun _ h => withinRegion g.part (inside_offset g.part (d := j) (w := 8) fit (by decide)) h)⟩
  · intro k hk sep hit
    obtain ⟨b,hb,eq⟩ := hit
    rw [plus_add] at eq
    have bad := congrArg BitVec.toNat eq
    rw [cursorNat g (by omega),cursorNat g (by omega)] at bad
    omega
  · change some (u.mem.read64 (plus p.list j)) = _
    rw [mem,Quic.StreamCredit.ARM64.read64_write64]

theorem Stored.event (g : Geometry .receive (profile os) p) (h : Stored os p s m)
    (fr : MemoryFrame p.part.Contains m z) : Stored os p s z := by
  intro j hj
  refine (MemoryFrame.read64 fr _ ?_).trans (h j hj)
  intro a ha hit
  exact (g.listApart _ hit).1 (.inl (offset_in g.stackValid (cellRoom g hj) ha))

theorem familySame (os : OS) (v : Address)
    (same : ∀ i < 32, z.read8 (plus v i) = m.read8 (plus v i)) :
    familyWord os z v = familyWord os m v := by
  have a : z.read8 v = m.read8 v := by simpa [plus] using same 0 (by decide)
  have b : z.read8 (v+1#64) = m.read8 (v+1#64) := same 1 (by decide)
  cases os <;> simp [familyWord,ShellAddress.familyOffset,Memory.readSized,Memory.read16,a,b]

structure Source (os : OS) (p : Key) (off : Nat) (d : Datagram) (m : Memory) : Prop where
  header : familyWord os m (buffers (profile os) p off).input =
    BitVec.ofNat 64 (nativeFamily (platform (profile os)) d.family)
  source : ∀ j, 2 ≤ j → j < nativeLength d.family →
    m.read8 (plus (buffers (profile os) p off).input j) = d.source j

theorem Source.keep (h : Source os p off d m)
    (same : ∀ j < 32, z.read8 (plus (buffers (profile os) p off).input j) =
      m.read8 (plus (buffers (profile os) p off).input j)) : Source os p off d z := by
  refine ⟨(familySame os _ same).trans h.header,?_⟩
  intro j hj hi
  exact (same j (Nat.lt_of_lt_of_le hi (shortSource _))).trans (h.source j hj hi)

structure PreparedCall (os : OS) (p : Key) (s : State) (w : Input) (past : Prefix)
    (i off : Nat) (fd : Word) (d : Datagram) (t : State) : Prop extends Stable os p s t where
  pc : t.pc = plus p.entry (adapterSite (profile os))
  ctx : reg t 19 = p.arg
  list : reg t 20 = p.list
  index : reg t 21 = BitVec.ofNat 64 i
  handle : reg t 22 = fd
  hit : w.sockets[i]? = some fd
  input : reg t 0 = (buffers (profile os) p off).input
  output : reg t 1 = (buffers (profile os) p off).output
  data : Source os p off d t.mem
  pending : ∃ old, Pending p w past i off d ((model os).reader s) old ((model os).reader t)

theorem prepareCall (g : Geometry .receive (profile os) p) {loc : Nat}
    (h : Payload os p s w past i off fd d loc u)
    (fr : MemoryFrame p.part.Contains u.mem t.mem)
    (same : Stable os p s t)
    (here : t.pc = plus p.entry (adapterSite (profile os)))
    (ctx : reg t 19 = p.arg) (list : reg t 20 = p.list)
    (idx : reg t 21 = BitVec.ofNat 64 i) (handle : reg t 22 = fd)
    (input : reg t 0 = (buffers (profile os) p off).input)
    (output : reg t 1 = (buffers (profile os) p off).output)
    (pending : Pending p w past i off d ((model os).reader s) ((model os).reader u) ((model os).reader t)) :
    PreparedCall os p s w past i off fd d t := by
  have data : Delivered (profile os) p off d u.mem.read8 (familyWord os u.mem) :=
    (show succeeded _ _ _ ∧ Delivered (profile os) p off d u.mem.read8 (familyWord os u.mem)
      from h.result).2
  refine ⟨same,here,ctx,list,idx,handle,h.hit,input,output,?_,_,pending⟩
  apply Source.keep (m := u.mem) ⟨data.header,data.source⟩
  intro j hj
  apply fr.outside
  intro hit
  exact (g.listApart _ hit).1 (.inl (offset_in g.stackValid (sourceRoom g off) hj))

end Quic.ShellUDP.Receive.ARM64.ReceiveProof
