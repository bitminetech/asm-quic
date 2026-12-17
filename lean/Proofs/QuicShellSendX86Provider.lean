import Proofs.QuicShellSendX86Reply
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


def returnCell (os : OS) (p : Key) (x : Address) :=
  ShellSockaddr.Within (p.frame .send (profile os)-8) 8 x

theorem retBelow (g : Geometry .send (profile os) p) {x : Address} (hx : returnCell os p x) :
    (p.stack .send (profile os)).Contains x ∧ x.toNat < (p.frame .send (profile os)).toNat := by
  have slot := g.callSlot (by cases os <;> rfl)
  have ok := Send.withinSelf (Nat.le_trans slot.2 g.stackValid) hx
  refine ⟨Send.withinRegion g.stackValid slot hx,?_⟩
  rw [← callSlotNat g]
  exact ok.2

theorem returnArgs (g : Geometry .send (profile os) p) {port : Port} {q : Query}
    (fr : MemoryFrame (returnCell os p) m z) (params : Send.Args)
    (h : Send.Arguments (profile os) p port params m.read q) :
    Send.Arguments (profile os) p port params z.read q := by
  cases q with
  | encode => exact h
  | sendto off req =>
    obtain ⟨call,fd,data,n,small,flags,dst,sz,payload,output,read,bytes⟩ := h
    refine ⟨call,fd,data,n,small,flags,dst,sz,payload,output,?_,?_⟩
    · intro i hi
      refine (fr _ ?_).trans (read i hi)
      intro hx
      exact (g.listApart _ (offset_in g.part payload hi)).1 (.inl (retBelow g hx).1)
    · intro i hi
      refine (fr _ ?_).trans (bytes i hi)
      intro hx
      have hiAddr := (retBelow g hx).2
      have low : params.dest.toNat ≤ (plus params.dest i).toNat :=
        (Send.withinSelf (Nat.le_trans output.2 g.stackValid)
          (x := plus params.dest i) ⟨i,hi,rfl⟩).1
      rw [dst,Send.outputNat g] at low
      rw [dst] at hiAddr
      omega

theorem winParam (g : Geometry .send .windowsX86 p) (fr : MemoryFrame (returnCell .windows p) m z)
    (i : Nat) (fit : i+8 ≤ 136) :
    z.readSize .q (plus (p.frame .send .windowsX86) i) =
      m.readSize .q (plus (p.frame .send .windowsX86) i) := by
  apply MemoryFrame.read64 fr
  intro j hj hx
  have bad := (retBelow (os := .windows) g hx).2
  change (plus (p.frame .send .windowsX86) i + BitVec.ofNat 64 j).toNat < (p.frame .send .windowsX86).toNat at bad
  rw [Send.plus_add,Send.frameOffset g (by change i+j < 136;omega)] at bad
  omega

theorem provider_macos {l : Load .macosX86} (e : Loaded .send .macos l p s) {q : Query} {next : Nat}
    (h : Prepared .macos p s w next 112 .first q u) :
    Send.Block (model .macos) p u q (Send.providerPlan p q .macosX86) (LoopState .macos p s w next 117) := by
  intro cs ys post finish
  have g := e.geometry
  have broad := h.broad
  have atPC := h.pc
  let b : Stub := ⟨0x10001eaa8,[0xff,0x25,0xd2,0x75,0x00,0x00],0x100026080⟩
  have mem : b ∈ (image .send (profile .macos)).imports := .head _
  have destEq : plus p.entry 112+5+41747 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014720#64+l.slide)+112+5+41747 = 0x10001eaa8#64+l.slide
    bv_omega
  let t1 := ope813a30000 u
  have pc0 : u.rip = plus p.entry 112 := atPC
  have ev0 : observe u ⟨.call (.rel 41747), 5⟩ = ⟨plus p.entry 112,5,Operand.data .send .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41747 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41747) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .send (profile .macos) := h.sp
  have scratch : MemoryFrame (returnCell .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => (retBelow g hx).1))
  have resume : t1.mem.readSize .q (p.frame .send (profile .macos)-8) = plus p.entry 117 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30162 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001eaa8#64+p.slide+6+30162 = 0x100026080#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30162) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30162)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff25d2750000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30162})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .macos p).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .send .macosX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .macos p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .send (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    have params := returnArgs g scratch _ h.params
    refine ⟨h.live,h.df,alignedFrame g,⟨sp,resume⟩,(fun bad => by cases bad),?_⟩
    have same : args .macos t2 = preparedArgs .macos u := by
      simp only [preparedArgs,args,reduceCtorEq,if_false];rfl
    rw [same];exact params
  have written : MemoryFrame (transient .macos p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have call : Calling .macos p s w next .first q t2 :=
    ⟨ready,bridgeFrame,h.stored.extend g written,h.ctx,h.here,h.limit,h.aligned,h.df,h.fs,h.gs,h.csr⟩
  have path : Segment (engine .macos p) p.ret u
      [cpu .send .macosX86 p 112 5 .pushReturn,bridge p ⟨0x10001eaa8,[0xff,0x25,0xd2,0x75,0x00,0x00],0x100026080⟩ 0 6 true] t2 := by
    refine congrStep (bodyStep (t := u) e broad 112 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel 41747), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [ope813a30000_eq u h.live canCall]
    refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
      ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30162})), 6⟩ decode_ff25d2750000 destPC h.live ?_) veneer
    rw [opff25d2750000_eq t1 h.live canJump]
    exact .nil _
  apply path.thenRun (ys := .native none .first q :: ys)
  refine Executes.invoke early gate ready (possible _ _ _) ?_
  exact fun t rep => finish t (Calling.after g call (by decide) rep)

theorem provider_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s) {q : Query} {next : Nat}
    (h : Prepared .windows p s w next 112 .first q u) :
    Send.Block (model .windows) p u q (Send.providerPlan p q .windowsX86) (LoopState .windows p s w next 117) := by
  intro cs ys post finish
  have g := e.geometry
  have broad := h.broad
  have atPC := h.pc
  let b : Stub := ⟨0x1400206a0,[0xff,0x25,0x2a,0x15,0x00,0x00],0x140021bd0⟩
  have mem : b ∈ (image .send (profile .windows)).imports := .head _
  have destEq : plus p.entry 112+5+3435 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f8c0#64+l.slide)+112+5+3435 = 0x1400206a0#64+l.slide
    bv_omega
  let t1 := ope86b0d0000 u
  have pc0 : u.rip = plus p.entry 112 := atPC
  have ev0 : observe u ⟨.call (.rel 3435), 5⟩ = ⟨plus p.entry 112,5,Operand.data .send .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3435 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3435) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .send (profile .windows) := h.sp
  have scratch : MemoryFrame (returnCell .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => (retBelow g hx).1))
  have resume : t1.mem.readSize .q (p.frame .send (profile .windows)-8) = plus p.entry 117 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5418 = b.slot+p.slide := by
    rw [destPC]
    change 0x1400206a0#64+p.slide+6+5418 = 0x140021bd0#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5418) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5418)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff252a150000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .windows p).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .send .windowsX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .windows p).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .send (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    have params := returnArgs g scratch _ h.params
    refine ⟨h.live,h.df,alignedFrame g,⟨sp,resume⟩,(fun _ => by simpa [plus] using g.room 0 48 (by decide) (by decide)),?_⟩
    have a32 := winParam g scratch 32 (by decide)
    have a40 := winParam g scratch 40 (by decide)
    have same : args .windows t2 = preparedArgs .windows u := by
      simp only [args,preparedArgs,reduceCtorEq,if_true,sp,tos]
      have below (x : Word) : x-8+40 = x+32 := by bv_omega
      have above (x : Word) : x-8+48 = x+40 := by bv_omega
      rw [below,above]
      change Send.Args.mk u.regs.rax u.regs.rcx u.regs.rdx u.regs.r8 u.regs.r9
        (t1.mem.readSize .q (plus (p.frame .send .windowsX86) 32))
        (t1.mem.readSize .q (plus (p.frame .send .windowsX86) 40)) = _
      rw [a32,a40];rfl
    rw [same];exact params
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have call : Calling .windows p s w next .first q t2 :=
    ⟨ready,bridgeFrame,h.stored.extend g written,h.ctx,h.here,h.limit,h.aligned,h.df,h.fs,h.gs,h.csr⟩
  have path : Segment (engine .windows p) p.ret u
      [cpu .send .windowsX86 p 112 5 .pushReturn,bridge p ⟨0x1400206a0,[0xff,0x25,0x2a,0x15,0x00,0x00],0x140021bd0⟩ 0 6 true] t2 := by
    refine congrStep (bodyStep (t := u) e broad 112 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel 3435), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [ope86b0d0000_eq u h.live canCall]
    refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
      ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ decode_ff252a150000 destPC h.live ?_) veneer
    rw [opff252a150000_eq t1 h.live canJump]
    exact .nil _
  apply path.thenRun (ys := .native none .first q :: ys)
  refine Executes.invoke early gate ready (possible _ _ _) ?_
  exact fun t rep => finish t (Calling.after g call (by decide) rep)

end Quic.ShellUDP.X86_64.SendProof
