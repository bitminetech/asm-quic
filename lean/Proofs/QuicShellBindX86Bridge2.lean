import Proofs.QuicShellBindX86Bridge

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {q : Query}


theorem bridge_recv_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 308 r d) (dest : (transfer .macosX86 q).dest = (.api 1))
    (link : (transfer .macosX86 q).resume = 313)
    (params : preArgs .macos p u (.api 1) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 308 5 .pushReturn,bridge p ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩ 0 6 true] t ∧ Arrival .macos p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 308+5+42081 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+308+5+42081 = 0x10001eaba#64+l.slide
    bv_omega
  let t1 := ope861a40000 u
  have pc0 : u.rip = plus p.entry 308 := atPC
  have ev0 : observe u ⟨.call (.rel 42081), 5⟩ = ⟨plus p.entry 308,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+42081 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+42081) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .bind (profile .macos) := h.sp
  have scratch : MemoryFrame (returnCell .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl (retBelow g hx).1))
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .macos)-8) = plus p.entry 313 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30168 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001eaba#64+p.slide+6+30168 = 0x100026098#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30168) = p.api 1 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 1 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30168)) = true := by
    rw [value];exact (e.slots 1 (by decide)).2
  let t2 := opff25d8750000 t1
  have api : t2.rip = p.api 1 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30168})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 1) (by decide) h.live api
  have resumeEq : plus p.entry 313 = resume .macosX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .macos)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .macos p t2 (.api 1) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .macos) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun bad => by cases bad),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .macos p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .macos p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 308 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 42081), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope861a40000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30168})), 6⟩ decode_ff25d8750000 destPC h.live ?_) veneer
  rw [opff25d8750000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_name_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 399 r d) (dest : (transfer .macosX86 q).dest = (.api 3))
    (link : (transfer .macosX86 q).resume = 404)
    (params : preArgs .macos p u (.api 3) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 399 5 .pushReturn,bridge p ⟨0x10001eaae,[0xff,0x25,0xd4,0x75,0x00,0x00],0x100026088⟩ 0 6 true] t ∧ Arrival .macos p s t r d env 3 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001eaae,[0xff,0x25,0xd4,0x75,0x00,0x00],0x100026088⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.tail _ (.tail _ (.head _)))
  have destEq : plus p.entry 399+5+41978 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+399+5+41978 = 0x10001eaae#64+l.slide
    bv_omega
  let t1 := ope8faa30000 u
  have pc0 : u.rip = plus p.entry 399 := atPC
  have ev0 : observe u ⟨.call (.rel 41978), 5⟩ = ⟨plus p.entry 399,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41978 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41978) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .bind (profile .macos) := h.sp
  have scratch : MemoryFrame (returnCell .macos p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl (retBelow g hx).1))
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .macos)-8) = plus p.entry 404 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30164 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001eaae#64+p.slide+6+30164 = 0x100026088#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30164) = p.api 3 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 3 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30164)) = true := by
    rw [value];exact (e.slots 3 (by decide)).2
  let t2 := opff25d4750000 t1
  have api : t2.rip = p.api 3 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30164})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 3) (by decide) h.live api
  have resumeEq : plus p.entry 404 = resume .macosX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .macos)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .macos p t2 (.api 3) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .macos) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun bad => by cases bad),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .macos p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .macos p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 399 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41978), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8faa30000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30164})), 6⟩ decode_ff25d4750000 destPC h.live ?_) veneer
  rw [opff25d4750000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_only_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 239 r d) (dest : (transfer .windowsX86 q).dest = (.api 1))
    (link : (transfer .windowsX86 q).resume = 244)
    (params : preArgs .windows p u (.api 1) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 239 5 .pushReturn,bridge p ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 239+5+3740 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+239+5+3740 = 0x140020650#64+l.slide
    bv_omega
  let t1 := ope89c0e0000 u
  have pc0 : u.rip = plus p.entry 239 := atPC
  have ev0 : observe u ⟨.call (.rel 3740), 5⟩ = ⟨plus p.entry 239,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3740 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3740) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .bind (profile .windows) := h.sp
  have scratch : MemoryFrame (returnCell .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl (retBelow g hx).1))
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 244 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5506 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020650#64+p.slide+6+5506 = 0x140021bd8#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5506) = p.api 1 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 1 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5506)) = true := by
    rw [value];exact (e.slots 1 (by decide)).2
  let t2 := opff2582150000 t1
  have api : t2.rip = p.api 1 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5506})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 1) (by decide) h.live api
  have resumeEq : plus p.entry 244 = resume .windowsX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .windows)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .windows p t2 (.api 1) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .windows) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun _ => by simpa [plus] using g.room 0 40 (by decide) (by decide)),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .windows p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 239 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3740), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope89c0e0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5506})), 6⟩ decode_ff2582150000 destPC h.live ?_) veneer
  rw [opff2582150000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_attach_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 357 r d) (dest : (transfer .windowsX86 q).dest = (.api 2))
    (link : (transfer .windowsX86 q).resume = 362)
    (params : preArgs .windows p u (.api 2) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 357 5 .pushReturn,bridge p ⟨0x140020660,[0xff,0x25,0x42,0x15,0x00,0x00],0x140021ba8⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 2 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020660,[0xff,0x25,0x42,0x15,0x00,0x00],0x140021ba8⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.head _))
  have destEq : plus p.entry 357+5+3638 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+357+5+3638 = 0x140020660#64+l.slide
    bv_omega
  let t1 := ope8360e0000 u
  have pc0 : u.rip = plus p.entry 357 := atPC
  have ev0 : observe u ⟨.call (.rel 3638), 5⟩ = ⟨plus p.entry 357,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3638 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3638) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .bind (profile .windows) := h.sp
  have scratch : MemoryFrame (returnCell .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl (retBelow g hx).1))
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 362 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5442 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020660#64+p.slide+6+5442 = 0x140021ba8#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5442) = p.api 2 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 2 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5442)) = true := by
    rw [value];exact (e.slots 2 (by decide)).2
  let t2 := opff2542150000 t1
  have api : t2.rip = p.api 2 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5442})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 2) (by decide) h.live api
  have resumeEq : plus p.entry 362 = resume .windowsX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .windows)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .windows p t2 (.api 2) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .windows) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun _ => by simpa [plus] using g.room 0 40 (by decide) (by decide)),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .windows p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 357 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3638), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8360e0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5442})), 6⟩ decode_ff2542150000 destPC h.live ?_) veneer
  rw [opff2542150000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_cleanup_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 481 r d) (dest : (transfer .windowsX86 q).dest = (.api 5))
    (link : (transfer .windowsX86 q).resume = 486)
    (params : preArgs .windows p u (.api 5) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 481 5 .pushReturn,bridge p ⟨0x140020690,[0xff,0x25,0xf2,0x14,0x00,0x00],0x140021b88⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 5 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020690,[0xff,0x25,0xf2,0x14,0x00,0x00],0x140021b88⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  have destEq : plus p.entry 481+5+3562 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+481+5+3562 = 0x140020690#64+l.slide
    bv_omega
  let t1 := ope8ea0d0000 u
  have pc0 : u.rip = plus p.entry 481 := atPC
  have ev0 : observe u ⟨.call (.rel 3562), 5⟩ = ⟨plus p.entry 481,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3562 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3562) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame .bind (profile .windows) := h.sp
  have scratch : MemoryFrame (returnCell .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl (retBelow g hx).1))
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 486 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5362 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020690#64+p.slide+6+5362 = 0x140021b88#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5362) = p.api 5 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 5 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5362)) = true := by
    rw [value];exact (e.slots 5 (by decide)).2
  let t2 := opff25f2140000 t1
  have api : t2.rip = p.api 5 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 5) (by decide) h.live api
  have resumeEq : plus p.entry 486 = resume .windowsX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .windows)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .windows p t2 (.api 5) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .windows) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun _ => by simpa [plus] using g.room 0 40 (by decide) (by decide)),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .windows p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 481 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3562), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8ea0d0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩ decode_ff25f2140000 destPC h.live ?_) veneer
  rw [opff25f2140000_eq t1 h.live canJump]
  exact .nil _

end Quic.ShellUDP.Bind.X86_64.BindProof
