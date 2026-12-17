import Proofs.QuicShellSendDestination
import Proofs.QuicShellSendX86Call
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

open Quic.ShellSend (request)
open Quic.ShellSockaddr (nativeLength lengthOutput Within)
variable {off next : Nat} {d : Packet} {fd : Word}

theorem lengthWord (m : Mem) (v : Address) (f : ShellSockaddr.Family)
    (eq : ∀ i : Fin 8, m.read (v + BitVec.ofNat 64 i.val) = (lengthOutput f)[i].toBitVec) :
    m.readSize .q v = BitVec.ofNat 64 (nativeLength f) ∧
      Value.trunc .d (m.readSize .d v) = BitVec.ofNat 64 (nativeLength f) := by
  have b0 : m.read (v+0#64) = (lengthOutput f)[0].toBitVec := eq ⟨0,by decide⟩
  have b1 : m.read (v+1#64) = (lengthOutput f)[1].toBitVec := eq ⟨1,by decide⟩
  have b2 : m.read (v+2#64) = (lengthOutput f)[2].toBitVec := eq ⟨2,by decide⟩
  have b3 : m.read (v+3#64) = (lengthOutput f)[3].toBitVec := eq ⟨3,by decide⟩
  have b4 : m.read (v+4#64) = (lengthOutput f)[4].toBitVec := eq ⟨4,by decide⟩
  have b5 : m.read (v+5#64) = (lengthOutput f)[5].toBitVec := eq ⟨5,by decide⟩
  have b6 : m.read (v+6#64) = (lengthOutput f)[6].toBitVec := eq ⟨6,by decide⟩
  have b7 : m.read (v+7#64) = (lengthOutput f)[7].toBitVec := eq ⟨7,by decide⟩
  simp at b0
  simp [Mem.readSize,Size.bytes,Mem.readN,BitVec.add_assoc,b0,b1,b2,b3,b4,b5,b6,b7]
  cases f <;> constructor <;> rfl

structure Encoded (os : OS) (p : Key) (s : Cpu) (w : Input)
    (off next : Nat) (fd : Word) (d : Packet) (t : Cpu) : Prop
    extends Picked os p s w off next (Send.adapterRet (profile os)) t where
  descriptor : t.regs.r14 = fd
  size : t.mem.readSize .q (Send.buffers (profile os) p off).length = BitVec.ofNat 64 (nativeLength d.peer.family)
  size32 : Value.trunc .d (t.mem.readSize .d (Send.buffers (profile os) p off).length) =
    BitVec.ofNat 64 (nativeLength d.peer.family)
  dest : reads t.mem.read (Send.buffers (profile os) p off).output (request os fd d).destination

theorem outputTransient (g : Geometry .send (profile os) p) (off : Nat) (x : Address)
    (hit : Within (Send.buffers (profile os) p off).output 32 x ∨
      Within (Send.buffers (profile os) p off).length 8 x) : transient os p x := by
  rcases hit with hx|hx
  · have inside := Send.outputRoom g off
    refine ⟨Send.withinRegion g.stackValid inside hx,?_⟩
    have span := Send.withinSelf (Nat.le_trans inside.2 g.stackValid) hx
    have bound := span.2
    change x.toNat < (Send.buffers (profile os) p off).output.toNat + 32 at bound
    rw [Send.outputNat g] at bound
    have : Send.addrOffset (profile os) + 32 ≤ frameSize .send (profile os)-48 := by cases os <;> decide
    omega
  · have inside := Send.lengthRoom g off
    refine ⟨Send.withinRegion g.stackValid inside hx,?_⟩
    have span := Send.withinSelf (Nat.le_trans inside.2 g.stackValid) hx
    have bound := span.2
    change x.toNat < (Send.buffers (profile os) p off).length.toNat + 8 at bound
    rw [Send.lengthNat g] at bound
    have : Send.lenOffset (profile os) + 8 ≤ frameSize .send (profile os)-48 := by cases os <;> decide
    omega

theorem returned (e : Loaded .send os l p s)
    (h : Entered os p s w off next fd u)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent)
    (run : ChildRun os p u (.encode off d.peer.family) t) :
    Encoded os p s w off next fd d t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := adapterEntry e h pk room bind
  obtain ⟨normal,value⟩ := Quic.ShellSockaddr.X86_64.completed entry done
  change ShellSockaddr.ByteResult os d.peer.family (Quic.ShellSockaddr.X86_64.buffers u) u.mem.read t.mem.read at value
  rw [h.pointers] at value
  have g := e.geometry
  have touched := outputTransient g off
  have frame : MemoryFrame (transient os p) u.mem t.mem := by
    intro x away
    exact value.2.2 x (fun hit => away (touched _ (.inl hit))) (fun hit => away (touched _ (.inr hit)))
  have wide : Frame os p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken frame (fun _ hit => hit.1))
  have size := lengthWord t.mem _ d.peer.family value.2.1
  have dest := Send.destination g room pk os fd u.mem.read t.mem.read _
    (partByte g h.broad) value.1
  change Quic.ShellSockaddr.X86_64.NormalReturn u t at normal
  obtain ⟨pc,regs,live,ambient⟩ := normal
  simp only [Quic.ShellSockaddr.X86_64.ambient,Prod.mk.injEq] at ambient
  obtain ⟨fs,gs,_,csr,_,df⟩ := ambient
  have sp : t.regs.rsp = p.frame .send (profile os) := by
    rw [regs];change u.regs.rsp+8 = _
    rw [h.sp,BitVec.sub_add_cancel]
  have stable : Stable os p s t := ⟨wide,h.stored.extend g frame,live,sp,
    df.trans h.df,fs.trans h.fs,gs.trans h.gs,by rw [csr];exact h.csr⟩
  refine ⟨⟨⟨stable,pc.trans h.ret,?_,?_,?_,h.aligned⟩,?_,h.startAligned⟩,?_,size.1,size.2,dest⟩
  · rw [regs];exact h.ctx
  · rw [regs];exact h.here
  · rw [regs];exact h.limit
  · rw [regs];exact h.row
  · rw [regs];exact h.descriptor

theorem adapter (e : Loaded .send os l p s)
    (h : Entered os p s w off next fd u)
    (pk : Send.PacketAt ((model os).reader s) (plus p.list off) d)
    (room : off+64 ≤ p.extent) :
    Send.Block (model os) p u (.encode off d.peer.family)
      [.native none .adapter (.encode off d.peer.family)] (Encoded os p s w off next fd d) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.child.load
  have entry := adapterEntry e h pk room bind
  have neq : u.rip ≠ p.ret := by rw [h.pc];exact e.geometry.adapter.2.1
  have away : (platform (profile os) != .linux && u.rip == p.api 0) = false := by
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
  · have total : (Quic.ShellSockaddr.X86_64.registered os).Bounded := (Quic.ShellSockaddr.X86_64.equal os).terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨u,d.peer.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (returned e h pk room run)

end Quic.ShellUDP.X86_64.SendProof
