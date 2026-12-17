import Proofs.QuicShellReceiveX86Kernel
import Proofs.QuicShellReceiveJournal

namespace Quic.ShellUDP.Receive.X86_64.ReceiveProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellReceive.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellReceive (Input Datagram)
variable {w : Input} {past : Prefix} {off : Nat} {fd : Word}

theorem callSlotNat (g : Geometry .receive (profile os) p) :
    (p.frame .receive (profile os)-8).toNat + 8 = (p.frame .receive (profile os)).toNat := by
  have low := g.low
  have fn := g.frame_nat
  have sz : (profile os).stack = 8 := by cases os <;> rfl
  have eq := sub_fit (p.frame .receive (profile os)) (d := 8) (by omega)
  change (_ - BitVec.ofNat 64 8).toNat + 8 = _
  rw [eq];omega


def returnCell (os : OS) (p : Key) (x : Address) :=
  ShellSockaddr.Within (p.frame .receive (profile os)-8) 8 x

theorem retBelow (g : Geometry .receive (profile os) p) {x : Address} (hx : returnCell os p x) :
    (p.stack .receive (profile os)).Contains x ∧ x.toNat < (p.frame .receive (profile os)).toNat := by
  have slot := g.callSlot (by cases os <;> rfl)
  have ok := withinSelf (Nat.le_trans slot.2 g.stackValid) hx
  refine ⟨withinRegion g.stackValid slot hx,?_⟩
  rw [← callSlotNat g]
  exact ok.2

theorem returnArgs (g : Geometry .receive (profile os) p) {port : Port} {q : Query}
    (fr : MemoryFrame (returnCell os p) m z) (params : Receive.Args)
    (h : Arguments (profile os) p port params (m.readSize .d) q) :
    Arguments (profile os) p port params (z.readSize .d) q := by
  cases q with
  | decode => exact h
  | recvfrom k off req =>
    obtain ⟨call,fd,data,n,small,flags,dst,length,value,size,payload,output,read⟩ := h
    refine ⟨call,fd,data,n,small,flags,dst,length,?_,size,payload,output,read⟩
    refine (MemoryFrame.readN fr params.addrlen 4 ?_).trans value
    intro i hi hit
    have upper := (retBelow g hit).2
    have lower : params.addrlen.toNat ≤ (params.addrlen+BitVec.ofNat 64 i).toNat :=
      (withinSelf (Nat.le_trans read.2 g.stackValid)
        (x := plus params.addrlen i) ⟨i,hi,rfl⟩).1
    rw [length,lenNat g] at lower
    rw [length] at upper
    omega

theorem winParam (g : Geometry .receive .windowsX86 p) (fr : MemoryFrame (returnCell .windows p) m z)
    (i : Nat) (fit : i+8 ≤ 136) :
    z.readSize .q (plus (p.frame .receive .windowsX86) i) =
      m.readSize .q (plus (p.frame .receive .windowsX86) i) := by
  apply MemoryFrame.read64 fr
  intro j hj hx
  have bad := (retBelow (os := .windows) g hx).2
  change (plus (p.frame .receive .windowsX86) i + BitVec.ofNat 64 j).toNat < (p.frame .receive .windowsX86).toNat at bad
  rw [plus_add,frameOffset g (by change i+j < 136;omega)] at bad
  omega

theorem provider_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (h : Prepared .macos p s w past i off fd 104 .first (.recvfrom k off (ShellReceive.request .macos fd)) u) :
    let q := Query.recvfrom k off (ShellReceive.request .macos fd)
    Block (model .macos) p u env q (providerPlan p q .macosX86) (Responded .macos p s w past i off fd (env k)) := by
  intro q cs ys post finish
  have g := e.geometry
  have broad := h.broad
  have atPC := h.pc
  let b : Stub := ⟨0x10001eaa2,[0xff,0x25,0xd0,0x75,0x00,0x00],0x100026078⟩
  have mem : b ∈ (image .receive (profile .macos)).imports := .head _
  have destEq : plus p.entry 104+5+41605 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x1000147b0#64+l.slide)+104+5+41605 = 0x10001eaa2#64+l.slide
    bv_omega
  let t1 := ope885a20000 u
  have pc0 : u.rip = plus p.entry 104 := atPC
  have ev0 : observe u ⟨.call (.rel 41605), 5⟩ = ⟨plus p.entry 104,5,Operand.data .receive .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41605 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41605) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .receive (profile .macos) := h.sp
  have scratch : MemoryFrame (returnCell .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl (retBelow g hx).1))
  have resume : t1.mem.readSize .q (p.frame .receive (profile .macos)-8) = plus p.entry 109 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30160 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001eaa2#64+p.slide+6+30160 = 0x100026078#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30160) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30160)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff25d0750000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30160})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .macos p env).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .receive .macosX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .macos p env).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .macos p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .receive (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    have params := returnArgs (os := .macos) g scratch _ h.params
    refine ⟨h.live,h.df,alignedFrame (os := .macos) g,⟨sp,resume⟩,(fun bad => by cases bad),?_⟩
    have same : args .macos t2 = preparedArgs .macos u := by
      simp only [preparedArgs,args,reduceCtorEq,if_false];rfl
    rw [same];exact params
  have written : MemoryFrame (transient .macos p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have call : Calling .macos p s w past i off fd .first q t2 :=
    ⟨ready,bridgeFrame,h.stored.extend g written,h.ctx,h.list,h.index,(tailJournal g h.log (MemoryFrame.weaken written (fun _ hit => .inl hit))),h.hit,h.handle,h.ptr,h.room,h.df,h.fs,h.gs,h.csr⟩
  have path : Segment (engine .macos p env) p.ret u
      [cpu .receive .macosX86 p 104 5 .pushReturn,bridge p ⟨0x10001eaa2,[0xff,0x25,0xd0,0x75,0x00,0x00],0x100026078⟩ 0 6 true] t2 := by
    refine congrStep (bodyStep (t := u) e broad 104 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel 41605), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [ope885a20000_eq u h.live canCall]
    refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
      ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30160})), 6⟩ decode_ff25d0750000 destPC h.live ?_) veneer
    rw [opff25d0750000_eq t1 h.live canJump]
    exact .nil _
  apply path.thenRun (ys := .native none .first q :: ys)
  refine Executes.invoke early gate ready (possible (os := .macos) g h.room t2 k fd) ?_
  exact fun t rep => finish t (Calling.after g call (by decide) rep)

theorem provider_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (h : Prepared .windows p s w past i off fd 114 .first (.recvfrom k off (ShellReceive.request .windows fd)) u) :
    let q := Query.recvfrom k off (ShellReceive.request .windows fd)
    Block (model .windows) p u env q (providerPlan p q .windowsX86) (Responded .windows p s w past i off fd (env k)) := by
  intro q cs ys post finish
  have g := e.geometry
  have broad := h.broad
  have atPC := h.pc
  let b : Stub := ⟨0x1400206b0,[0xff,0x25,0x12,0x15,0x00,0x00],0x140021bc8⟩
  have mem : b ∈ (image .receive (profile .windows)).imports := .head _
  have destEq : plus p.entry 114+5+3305 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f950#64+l.slide)+114+5+3305 = 0x1400206b0#64+l.slide
    bv_omega
  let t1 := ope8e90c0000 u
  have pc0 : u.rip = plus p.entry 114 := atPC
  have ev0 : observe u ⟨.call (.rel 3305), 5⟩ = ⟨plus p.entry 114,5,Operand.data .receive .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3305 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3305) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .receive (profile .windows) := h.sp
  have scratch : MemoryFrame (returnCell .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl (retBelow g hx).1))
  have resume : t1.mem.readSize .q (p.frame .receive (profile .windows)-8) = plus p.entry 119 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5394 = b.slot+p.slide := by
    rw [destPC]
    change 0x1400206b0#64+p.slide+6+5394 = 0x140021bc8#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5394) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5394)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff2512150000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5394})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have gate : (engine .windows p env).step t2 = some (.native none .first) := by
    have live : t2.ms = none := h.live
    change advance .receive .windowsX86 p t2 = _
    simp [advance,live,api,platform] <;> rfl
  have early : (engine .windows p env).pc t2 ≠ some p.ret :=
    fun eq => (g.external (by decide)).2 (api.symm.trans (Option.some.inj eq))
  have ready : Ready .windows p t2 .first q := by
    have sp : t2.regs.rsp = p.frame .receive (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    have params := returnArgs (os := .windows) g scratch _ h.params
    refine ⟨h.live,h.df,alignedFrame (os := .windows) g,⟨sp,resume⟩,(fun _ => by simpa [plus] using g.room 0 48 (by decide) (by decide)),?_⟩
    have a32 := winParam g scratch 32 (by decide)
    have a40 := winParam g scratch 40 (by decide)
    have same : args .windows t2 = preparedArgs .windows u := by
      simp only [args,preparedArgs,reduceCtorEq,if_true,sp,tos]
      have below (x : Word) : x-8+40 = x+32 := by bv_omega
      have above (x : Word) : x-8+48 = x+40 := by bv_omega
      rw [below,above]
      change Receive.Args.mk u.regs.rax u.regs.rcx u.regs.rdx u.regs.r8 u.regs.r9
        (t1.mem.readSize .q (plus (p.frame .receive .windowsX86) 32))
        (t1.mem.readSize .q (plus (p.frame .receive .windowsX86) 40)) = _
      rw [a32,a40];rfl
    rw [same];exact params
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have call : Calling .windows p s w past i off fd .first q t2 :=
    ⟨ready,bridgeFrame,h.stored.extend g written,h.ctx,h.list,h.index,(tailJournal g h.log (MemoryFrame.weaken written (fun _ hit => .inl hit))),h.hit,h.handle,h.ptr,h.room,h.df,h.fs,h.gs,h.csr⟩
  have path : Segment (engine .windows p env) p.ret u
      [cpu .receive .windowsX86 p 114 5 .pushReturn,bridge p ⟨0x1400206b0,[0xff,0x25,0x12,0x15,0x00,0x00],0x140021bc8⟩ 0 6 true] t2 := by
    refine congrStep (bodyStep (t := u) e broad 114 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel 3305), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [ope8e90c0000_eq u h.live canCall]
    refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
      ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5394})), 6⟩ decode_ff2512150000 destPC h.live ?_) veneer
    rw [opff2512150000_eq t1 h.live canJump]
    exact .nil _
  apply path.thenRun (ys := .native none .first q :: ys)
  refine Executes.invoke early gate ready (possible (os := .windows) g h.room t2 k fd) ?_
  exact fun t rep => finish t (Calling.after g call (by decide) rep)

end Quic.ShellUDP.Receive.X86_64.ReceiveProof
