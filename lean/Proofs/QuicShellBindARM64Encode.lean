import Proofs.QuicShellBindDestination
import Proofs.QuicShellBindARM64EncodeCall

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

open Quic.ShellBind (Report Outcome)
variable {r : Report} {o : Outcome}
open Quic.ShellSockaddr (nativeLength lengthOutput Within)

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
    (r : Report) (fd : Word) (t : State) : Prop
    extends Positioned os p s t (transfer (profile os) (.encode w.address)).resume r (some fd) where
  size : t.mem.read64 (encodeBuffers (profile os) p).length = BitVec.ofNat 64 (nativeLength w.address.family)
  dest : reads t.mem.read8 (encodeBuffers (profile os) p).output (requestData os w.address)

theorem outputTransient (g : Geometry .bind (profile os) p) (x : Address)
    (hit : Within (encodeBuffers (profile os) p).output 32 x ∨
      Within (encodeBuffers (profile os) p).length 8 x) : transient os p x := by
  rcases hit with hx|hx
  · have inside := Bind.outputRoom g
    refine ⟨Bind.withinRegion g.stackValid inside hx,?_⟩
    have span := Bind.withinSelf (Nat.le_trans inside.2 g.stackValid) hx
    have bound := span.1
    change (encodeBuffers (profile os) p).output.toNat ≤ x.toNat at bound
    rw [Bind.outputNat g] at bound
    right
    have : 96 ≤ Bind.addrOffset (profile os) := by cases os <;> decide
    omega
  · have inside := Bind.lengthRoom g
    refine ⟨Bind.withinRegion g.stackValid inside hx,?_⟩
    have span := Bind.withinSelf (Nat.le_trans inside.2 g.stackValid) hx
    have bound := span.1
    change (encodeBuffers (profile os) p).length.toNat ≤ x.toNat at bound
    rw [Bind.lengthNat g] at bound
    right
    have : 96 ≤ Bind.lenOffset (profile os) := by cases os <;> decide
    omega

theorem encodeReturned (e : Loaded .bind os l p s)
    (h : EncodedEntry os p s w r fd u)
    (pk : Inputs (platform (profile os)) ((model os).reader s) p w)
    (run : ChildRun os p env u .encode (.encode w.address) t) :
    Encoded os p s w r fd t := by
  obtain ⟨cl,xs,bind,done⟩ := run
  have entry := encodeEntry e h pk bind
  obtain ⟨normal,value,extra⟩ := Quic.ShellSockaddr.ARM64.completed entry done
  change ShellSockaddr.ByteResult os w.address.family (Quic.ShellSockaddr.ARM64.buffers u) u.mem.read8 t.mem.read8 at value
  rw [h.pointers] at value
  have g := e.geometry
  have touched := outputTransient g
  have frame : MemoryFrame (transient os p) u.mem t.mem := by
    refine ⟨?_,extra.perms,extra.readable⟩
    intro x away
    exact value.2.2 x (fun hit => away (touched _ (.inl hit))) (fun hit => away (touched _ (.inr hit)))
  have stack : Before os p u.mem t.mem := MemoryFrame.weaken frame (fun _ hit => hit.1)
  have wide : Frame os p s.mem t.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken frame (fun _ hit => .inl hit.1))
  have size := lengthWord t.mem _ w.address.family value.2.1
  have dest := Bind.encodedBytes g pk os u.mem.read8 t.mem.read8 _
    (requestBytes g h.broad) value.1
  change Quic.ShellSockaddr.ARM64.NormalReturn u t at normal
  obtain ⟨pc,sp,live,_,keep,ambient⟩ := normal
  have eq (i : BitVec 5) (hi : 18 ≤ i.toNat) : reg t i = reg u i := by
    apply keep <;> intro e <;> subst i <;> contradiction
  have v : t.vregs = u.vregs := by have he := congrArg State.vregs ambient;exact he
  have tp : t.tpidrEl0 = u.tpidrEl0 := by have he := congrArg State.tpidrEl0 ambient;exact he
  have stable : Stable os p s t := ⟨wide,h.stored.extend g frame,live,sp.trans h.sp,
    (eq _ (by decide)).trans h.x18,by rw [v];exact h.vec,tp.trans h.tp⟩
  exact ⟨⟨stable,⟨(eq _ (by decide)).trans h.ctx,(eq _ (by decide)).trans h.input,
    (eq _ (by decide)).trans h.output,fun x hx => (eq _ (by decide)).trans (h.handle x hx),
    Draft.stack g h.draft stack⟩,pc.trans h.ret⟩,size,dest⟩

theorem childGate (g : Geometry .bind (profile os) p) {fn : Child} {v : Word}
    (member : (fn,v) ∈ (image .bind (profile os)).children)
    (live : u.status = .Running)
    (pc : u.pc = v+p.slide) :
    (engine os p env).pc u ≠ some p.ret ∧
    (engine os p env).step u = some (.native none (.child fn)) := by
  have mem : (v+p.slide,Port.child fn) ∈ gates (profile os) p :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(fn,v),member,rfl⟩)
  obtain ⟨hit,back⟩ := g.gatesBound _ _ mem
  refine ⟨fun eq => back (pc.symm.trans (Option.some.inj eq)),?_⟩
  change advance .bind (profile os) p u = _
  simp only [advance,live,pc,hit]
  all_goals rfl

theorem encodeCall (e : Loaded .bind os l p s)
    (h : EncodedEntry os p s w r fd u)
    (pk : Inputs (platform (profile os)) ((model os).reader s) p w) :
    Block (model os) p u env (.encode w.address) [.native none (.child .encode) (.encode w.address)]
      (Encoded os p s w r fd) := by
  intro cs ys post tail
  obtain ⟨cl,bind⟩ := e.encodeLoad w.address
  have entry := encodeEntry e h pk bind
  obtain ⟨live,step⟩ := childGate (env := env) e.geometry e.encodeText.entry h.live h.pc
  refine Executes.invoke (eng := engine os p env) (port := .child .encode) (ev := none)
    (xs := ys) live step ?_ ?_ ?_
  · exact ⟨h.pointers,cl,bind,entry⟩
  · have total : (Quic.ShellSockaddr.ARM64.registered os).Bounded := (Quic.ShellSockaddr.ARM64.equal os).terminationAndBounds
    obtain ⟨xs,t,run⟩ := total.1 cl ⟨u,w.address.family⟩ entry
    exact ⟨t,cl,xs,bind,run⟩
  · exact fun t run => tail t (encodeReturned (env := env) e h pk run)

theorem encode_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs .linux ((model .linux).reader s) p w)
    (h : Positioned .linux p s u 248 r (some fd)) :
    let q := Query.encode w.address
    Block (model .linux) p u env q (one .linuxArm p w.sockets.length w.address.family o q)
      (Encoded .linux p s w r fd) := by
  intro q
  obtain ⟨a,run,pos⟩ := call_encode_linux (env := env) e w h
  refine Block.chain (zs := []) run (encodeCall e pos input) rfl ?_
  exact fun t reply => ⟨t,.nil _,reply⟩

theorem encode_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs .macos ((model .macos).reader s) p w)
    (h : Positioned .macos p s u 312 r (some fd)) :
    let q := Query.encode w.address
    Block (model .macos) p u env q (one .macosArm p w.sockets.length w.address.family o q)
      (Encoded .macos p s w r fd) := by
  intro q
  obtain ⟨a,run,pos⟩ := call_encode_macos (env := env) e w h
  refine Block.chain (zs := []) run (encodeCall e pos input) rfl ?_
  exact fun t reply => ⟨t,.nil _,reply⟩

theorem encode_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs .windows ((model .windows).reader s) p w)
    (h : Positioned .windows p s u 292 r (some fd)) :
    let q := Query.encode w.address
    Block (model .windows) p u env q (one .windowsArm p w.sockets.length w.address.family o q)
      (Encoded .windows p s w r fd) := by
  intro q
  obtain ⟨a,run,pos⟩ := call_encode_windows (env := env) e w h
  refine Block.chain (zs := []) run (encodeCall e pos input) rfl ?_
  exact fun t reply => ⟨t,.nil _,reply⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
