import Proofs.QuicShellSendDestination
import Proofs.QuicShellSendARM64Call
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

open Quic.ShellSend (request)
open Quic.ShellSockaddr (nativeLength lengthOutput Within)
variable {off next : Nat} {d : Packet} {fd : Word}

theorem lengthWord (m : Memory) (v : Address) (f : ShellSockaddr.Family)
    (eq : ∀ i : Fin 8, m.read8 (v + BitVec.ofNat 64 i.val) = (lengthOutput f)[i].toBitVec) :
    m.read64 v = BitVec.ofNat 64 (nativeLength f) := by
  have b0 : m.read8 (v+0#64) = (lengthOutput f)[0].toBitVec := eq ⟨0,by decide⟩
  have b1 : m.read8 (v+1#64) = (lengthOutput f)[1].toBitVec := eq ⟨1,by decide⟩
  have b2 : m.read8 (v+2#64) = (lengthOutput f)[2].toBitVec := eq ⟨2,by decide⟩
  have b3 : m.read8 (v+3#64) = (lengthOutput f)[3].toBitVec := eq ⟨3,by decide⟩
  have b4 : m.read8 (v+4#64) = (lengthOutput f)[4].toBitVec := eq ⟨4,by decide⟩
  have b5 : m.read8 (v+5#64) = (lengthOutput f)[5].toBitVec := eq ⟨5,by decide⟩
  have b6 : m.read8 (v+6#64) = (lengthOutput f)[6].toBitVec := eq ⟨6,by decide⟩
  have b7 : m.read8 (v+7#64) = (lengthOutput f)[7].toBitVec := eq ⟨7,by decide⟩
  simp at b0
  simp only [Memory.read64,BitVec.add_zero,b0,b1,b2,b3,b4,b5,b6,b7]
  cases f <;> rfl

structure Encoded (os : OS) (p : Key) (s : State) (w : Input)
    (off next : Nat) (fd : Word) (d : Packet) (t : State) : Prop
    extends Picked os p s w off next (Send.adapterRet (profile os)) t where
  descriptor : reg t 24 = fd
  size : t.mem.read64 (Send.buffers (profile os) p off).length = BitVec.ofNat 64 (nativeLength d.peer.family)
  dest : reads t.mem.read8 (Send.buffers (profile os) p off).output (request os fd d).destination

theorem outputTransient (g : Geometry .send (profile os) p) (off : Nat) (x : Address)
    (hit : Within (Send.buffers (profile os) p off).output 32 x ∨
      Within (Send.buffers (profile os) p off).length 8 x) : transient os p x := by
  rcases hit with hx|hx
  · have inside := Send.outputRoom g off
    refine ⟨Send.withinRegion g.stackValid inside hx,?_⟩
    have span := Send.withinSelf (Nat.le_trans inside.2 g.stackValid) hx
    have bound := span.1
    change (Send.buffers (profile os) p off).output.toNat ≤ x.toNat at bound
    rw [Send.outputNat g] at bound
    right
    have : 96 ≤ Send.addrOffset (profile os) := by cases os <;> decide
    omega
  · have inside := Send.lengthRoom g off
    refine ⟨Send.withinRegion g.stackValid inside hx,?_⟩
    have span := Send.withinSelf (Nat.le_trans inside.2 g.stackValid) hx
    have bound := span.1
    change (Send.buffers (profile os) p off).length.toNat ≤ x.toNat at bound
    rw [Send.lengthNat g] at bound
    right
    have : 96 ≤ Send.lenOffset (profile os) := by cases os <;> decide
    omega

theorem returned (e : Loaded .send os l p s)
    (h : Entered os p s w off next fd u)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent)
    (run : ChildRun os p u (.encode off d.peer.family) t) :
    Encoded os p s w off next fd d t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := adapterEntry e h pk room bind
  obtain ⟨normal,value,extra⟩ := Quic.ShellSockaddr.ARM64.completed entry done
  change ShellSockaddr.ByteResult os d.peer.family (Quic.ShellSockaddr.ARM64.buffers u) u.mem.read8 t.mem.read8 at value
  rw [h.pointers] at value
  have g := e.geometry
  have touched := outputTransient g off
  have frame : MemoryFrame (transient os p) u.mem t.mem := by
    refine ⟨?_,extra.perms,extra.readable⟩
    intro x away
    exact value.2.2 x (fun hit => away (touched _ (.inl hit))) (fun hit => away (touched _ (.inr hit)))
  have wide : Frame os p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken frame (fun _ hit => hit.1))
  have size := lengthWord t.mem _ d.peer.family value.2.1
  have dest := Send.destination g room pk os fd u.mem.read8 t.mem.read8 _
    (partByte g h.broad) value.1
  change Quic.ShellSockaddr.ARM64.NormalReturn u t at normal
  obtain ⟨pc,sp,live,_,keep,ambient⟩ := normal
  have eq (i : BitVec 5) (hi : 18 ≤ i.toNat) : reg t i = reg u i := by
    apply keep <;> intro e <;> subst i <;> contradiction
  have v : t.vregs = u.vregs := by have he := congrArg State.vregs ambient;exact he
  have tp : t.tpidrEl0 = u.tpidrEl0 := by have he := congrArg State.tpidrEl0 ambient;exact he
  have stable : Stable os p s t := ⟨wide,h.stored.extend g frame,live,sp.trans h.sp,
    (eq _ (by decide)).trans h.x18,by rw [v];exact h.vec,tp.trans h.tp⟩
  exact ⟨⟨⟨stable,pc.trans h.ret,(eq _ (by decide)).trans h.ctx,
    (eq _ (by decide)).trans h.here,(eq _ (by decide)).trans h.limit,h.aligned⟩,
    (eq _ (by decide)).trans h.row,h.startAligned⟩,(eq _ (by decide)).trans h.descriptor,size,dest⟩

theorem adapter (e : Loaded .send os l p s)
    (h : Entered os p s w off next fd u)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent) :
    Send.Block (model os) p u (.encode off d.peer.family)
      [.native none .adapter (.encode off d.peer.family)] (Encoded os p s w off next fd d) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.child.load
  have entry := adapterEntry e h pk room bind
  have neq : u.pc ≠ p.ret := by rw [h.pc];exact e.geometry.adapter.2.1
  have away : (platform (profile os) != .linux && u.pc == p.api 0) = false := by
    rw [h.pc]
    by_cases linux : platform (profile os) = .linux
    · simp [linux]
    · simp [linux,e.geometry.adapter.2.2 linux]
  refine Executes.invoke (eng := engine os p) (port := .adapter) (ev := none)
    (xs := ys) (by exact fun same => neq (Option.some.inj same)) ?_ ?_ ?_ ?_
  · change advance .send (profile os) p u = _
    simp only [advance,h.live,away]
    simp [h.pc,guard]
  · exact ⟨h.pointers,cl,bind,entry⟩
  · have total : (Quic.ShellSockaddr.ARM64.registered os).Bounded := (Quic.ShellSockaddr.ARM64.equal os).terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨u,d.peer.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (returned e h pk room run)

end Quic.ShellUDP.ARM64.SendProof
