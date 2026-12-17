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


theorem bridge_socket_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 98 r d) (dest : (transfer .macosX86 q).dest = (.api 0))
    (link : (transfer .macosX86 q).resume = 103)
    (params : preArgs .macos p u (.api 0) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 98 5 .pushReturn,bridge p ⟨0x10001eac0,[0xff,0x25,0xda,0x75,0x00,0x00],0x1000260a0⟩ 0 6 true] t ∧ Arrival .macos p s t r d env 0 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001eac0,[0xff,0x25,0xda,0x75,0x00,0x00],0x1000260a0⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .head _
  have destEq : plus p.entry 98+5+42297 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+98+5+42297 = 0x10001eac0#64+l.slide
    bv_omega
  let t1 := ope839a50000 u
  have pc0 : u.rip = plus p.entry 98 := atPC
  have ev0 : observe u ⟨.call (.rel 42297), 5⟩ = ⟨plus p.entry 98,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+42297 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+42297) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .macos)-8) = plus p.entry 103 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30170 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001eac0#64+p.slide+6+30170 = 0x1000260a0#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30170) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30170)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff25da750000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30170})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 0) (by decide) h.live api
  have resumeEq : plus p.entry 103 = resume .macosX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .macos)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .macos p t2 (.api 0) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .macos) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun bad => by cases bad),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .macos p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .macos p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 98 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 42297), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope839a50000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30170})), 6⟩ decode_ff25da750000 destPC h.live ?_) veneer
  rw [opff25da750000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_send_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 337 r d) (dest : (transfer .macosX86 q).dest = (.api 1))
    (link : (transfer .macosX86 q).resume = 342)
    (params : preArgs .macos p u (.api 1) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 337 5 .pushReturn,bridge p ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩ 0 6 true] t ∧ Arrival .macos p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 337+5+42052 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+337+5+42052 = 0x10001eaba#64+l.slide
    bv_omega
  let t1 := ope844a40000 u
  have pc0 : u.rip = plus p.entry 337 := atPC
  have ev0 : observe u ⟨.call (.rel 42052), 5⟩ = ⟨plus p.entry 337,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+42052 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+42052) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .macos)-8) = plus p.entry 342 := by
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
  have resumeEq : plus p.entry 342 = resume .macosX86 p q := by rw [resume,link]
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
  refine congrStep (bodyStep (t := u) e broad 337 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 42052), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope844a40000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30168})), 6⟩ decode_ff25d8750000 destPC h.live ?_) veneer
  rw [opff25d8750000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_close_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 481 r d) (dest : (transfer .macosX86 q).dest = (.api 4))
    (link : (transfer .macosX86 q).resume = 486)
    (params : preArgs .macos p u (.api 4) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 481 5 .pushReturn,bridge p ⟨0x10001ea8a,[0xff,0x25,0xc8,0x75,0x00,0x00],0x100026058⟩ 0 6 true] t ∧ Arrival .macos p s t r d env 4 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001ea8a,[0xff,0x25,0xc8,0x75,0x00,0x00],0x100026058⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have destEq : plus p.entry 481+5+41860 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+481+5+41860 = 0x10001ea8a#64+l.slide
    bv_omega
  let t1 := ope884a30000 u
  have pc0 : u.rip = plus p.entry 481 := atPC
  have ev0 : observe u ⟨.call (.rel 41860), 5⟩ = ⟨plus p.entry 481,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+41860 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+41860) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .macos)-8) = plus p.entry 486 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30152 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001ea8a#64+p.slide+6+30152 = 0x100026058#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30152) = p.api 4 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 4 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30152)) = true := by
    rw [value];exact (e.slots 4 (by decide)).2
  let t2 := opff25c8750000 t1
  have api : t2.rip = p.api 4 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30152})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 4) (by decide) h.live api
  have resumeEq : plus p.entry 486 = resume .macosX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .macos)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .macos p t2 (.api 4) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .macos) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun bad => by cases bad),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .macos p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .macos p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 481 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41860), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope884a30000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30152})), 6⟩ decode_ff25c8750000 destPC h.live ?_) veneer
  rw [opff25c8750000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_socket_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 124 r d) (dest : (transfer .windowsX86 q).dest = (.api 0))
    (link : (transfer .windowsX86 q).resume = 129)
    (params : preArgs .windows p u (.api 0) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 124 5 .pushReturn,bridge p ⟨0x140020630,[0xff,0x25,0xaa,0x15,0x00,0x00],0x140021be0⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 0 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020630,[0xff,0x25,0xaa,0x15,0x00,0x00],0x140021be0⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .head _
  have destEq : plus p.entry 124+5+3823 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+124+5+3823 = 0x140020630#64+l.slide
    bv_omega
  let t1 := ope8ef0e0000 u
  have pc0 : u.rip = plus p.entry 124 := atPC
  have ev0 : observe u ⟨.call (.rel 3823), 5⟩ = ⟨plus p.entry 124,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3823 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3823) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 129 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5546 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020630#64+p.slide+6+5546 = 0x140021be0#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5546) = p.api 0 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 0 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5546)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t2 := opff25aa150000 t1
  have api : t2.rip = p.api 0 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5546})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 0) (by decide) h.live api
  have resumeEq : plus p.entry 129 = resume .windowsX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .windows)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .windows p t2 (.api 0) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .windows) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun _ => by simpa [plus] using g.room 0 40 (by decide) (by decide)),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .windows p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 124 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3823), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8ef0e0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5546})), 6⟩ decode_ff25aa150000 destPC h.live ?_) veneer
  rw [opff25aa150000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_recv_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 288 r d) (dest : (transfer .windowsX86 q).dest = (.api 1))
    (link : (transfer .windowsX86 q).resume = 293)
    (params : preArgs .windows p u (.api 1) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 288 5 .pushReturn,bridge p ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 288+5+3691 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+288+5+3691 = 0x140020650#64+l.slide
    bv_omega
  let t1 := ope86b0e0000 u
  have pc0 : u.rip = plus p.entry 288 := atPC
  have ev0 : observe u ⟨.call (.rel 3691), 5⟩ = ⟨plus p.entry 288,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3691 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3691) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 293 := by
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
  have resumeEq : plus p.entry 293 = resume .windowsX86 p q := by rw [resume,link]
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
  refine congrStep (bodyStep (t := u) e broad 288 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3691), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope86b0e0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5506})), 6⟩ decode_ff2582150000 destPC h.live ?_) veneer
  rw [opff2582150000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_name_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 387 r d) (dest : (transfer .windowsX86 q).dest = (.api 3))
    (link : (transfer .windowsX86 q).resume = 392)
    (params : preArgs .windows p u (.api 3) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 387 5 .pushReturn,bridge p ⟨0x140020670,[0xff,0x25,0x42,0x15,0x00,0x00],0x140021bb8⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 3 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020670,[0xff,0x25,0x42,0x15,0x00,0x00],0x140021bb8⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.head _)))
  have destEq : plus p.entry 387+5+3624 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+387+5+3624 = 0x140020670#64+l.slide
    bv_omega
  let t1 := ope8280e0000 u
  have pc0 : u.rip = plus p.entry 387 := atPC
  have ev0 : observe u ⟨.call (.rel 3624), 5⟩ = ⟨plus p.entry 387,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3624 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3624) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 392 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5442 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020670#64+p.slide+6+5442 = 0x140021bb8#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5442) = p.api 3 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 3 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5442)) = true := by
    rw [value];exact (e.slots 3 (by decide)).2
  let t2 := opff2542150000 t1
  have api : t2.rip = p.api 3 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5442})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 3) (by decide) h.live api
  have resumeEq : plus p.entry 392 = resume .windowsX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .windows)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .windows p t2 (.api 3) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .windows) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun _ => by simpa [plus] using g.room 0 40 (by decide) (by decide)),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .windows p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 387 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3624), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8280e0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5442})), 6⟩ decode_ff2542150000 destPC h.live ?_) veneer
  rw [opff2542150000_eq t1 h.live canJump]
  exact .nil _

end Quic.ShellUDP.Bind.X86_64.BindProof
