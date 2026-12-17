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


theorem bridge_only_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 263 r d) (dest : (transfer .macosX86 q).dest = (.api 1))
    (link : (transfer .macosX86 q).resume = 268)
    (params : preArgs .macos p u (.api 1) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 263 5 .pushReturn,bridge p ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩ 0 6 true] t ∧ Arrival .macos p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001eaba,[0xff,0x25,0xd8,0x75,0x00,0x00],0x100026098⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.head _)
  have destEq : plus p.entry 263+5+42126 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+263+5+42126 = 0x10001eaba#64+l.slide
    bv_omega
  let t1 := ope88ea40000 u
  have pc0 : u.rip = plus p.entry 263 := atPC
  have ev0 : observe u ⟨.call (.rel 42126), 5⟩ = ⟨plus p.entry 263,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+42126 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+42126) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .macos)-8) = plus p.entry 268 := by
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
  have resumeEq : plus p.entry 268 = resume .macosX86 p q := by rw [resume,link]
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
  refine congrStep (bodyStep (t := u) e broad 263 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 42126), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope88ea40000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30168})), 6⟩ decode_ff25d8750000 destPC h.live ?_) veneer
  rw [opff25d8750000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_attach_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 370 r d) (dest : (transfer .macosX86 q).dest = (.api 2))
    (link : (transfer .macosX86 q).resume = 375)
    (params : preArgs .macos p u (.api 2) q) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 370 5 .pushReturn,bridge p ⟨0x10001eab4,[0xff,0x25,0xd6,0x75,0x00,0x00],0x100026090⟩ 0 6 true] t ∧ Arrival .macos p s t r d env 2 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x10001eab4,[0xff,0x25,0xd6,0x75,0x00,0x00],0x100026090⟩
  have mem : b ∈ (image .bind (profile .macos)).imports := .tail _ (.tail _ (.head _))
  have destEq : plus p.entry 370+5+42013 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+370+5+42013 = 0x10001eab4#64+l.slide
    bv_omega
  let t1 := ope81da40000 u
  have pc0 : u.rip = plus p.entry 370 := atPC
  have ev0 : observe u ⟨.call (.rel 42013), 5⟩ = ⟨plus p.entry 370,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+42013 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+42013) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .macos)-8) = plus p.entry 375 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+30166 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001eab4#64+p.slide+6+30166 = 0x100026090#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+30166) = p.api 2 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 2 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+30166)) = true := by
    rw [value];exact (e.slots 2 (by decide)).2
  let t2 := opff25d6750000 t1
  have api : t2.rip = p.api 2 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30166})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 2) (by decide) h.live api
  have resumeEq : plus p.entry 375 = resume .macosX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .macos)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .macos p t2 (.api 2) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .macos) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun bad => by cases bad),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .macos p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .macos p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 370 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 42013), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope81da40000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30166})), 6⟩ decode_ff25d6750000 destPC h.live ?_) veneer
  rw [opff25d6750000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_ioctl_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 163 r d) (dest : (transfer .windowsX86 q).dest = (.api 6))
    (link : (transfer .windowsX86 q).resume = 168)
    (params : preArgs .windows p u (.api 6) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 163 5 .pushReturn,bridge p ⟨0x140020640,[0xff,0x25,0x7a,0x15,0x00,0x00],0x140021bc0⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 6 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020640,[0xff,0x25,0x7a,0x15,0x00,0x00],0x140021bc0⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  have destEq : plus p.entry 163+5+3800 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+163+5+3800 = 0x140020640#64+l.slide
    bv_omega
  let t1 := ope8d80e0000 u
  have pc0 : u.rip = plus p.entry 163 := atPC
  have ev0 : observe u ⟨.call (.rel 3800), 5⟩ = ⟨plus p.entry 163,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3800 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3800) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 168 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5498 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020640#64+p.slide+6+5498 = 0x140021bc0#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5498) = p.api 6 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 6 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5498)) = true := by
    rw [value];exact (e.slots 6 (by decide)).2
  let t2 := opff257a150000 t1
  have api : t2.rip = p.api 6 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 6) (by decide) h.live api
  have resumeEq : plus p.entry 168 = resume .windowsX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .windows)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .windows p t2 (.api 6) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .windows) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun _ => by simpa [plus] using g.room 0 40 (by decide) (by decide)),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .windows p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 163 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3800), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8d80e0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩ decode_ff257a150000 destPC h.live ?_) veneer
  rw [opff257a150000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_send_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 321 r d) (dest : (transfer .windowsX86 q).dest = (.api 1))
    (link : (transfer .windowsX86 q).resume = 326)
    (params : preArgs .windows p u (.api 1) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 321 5 .pushReturn,bridge p ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 1 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020650,[0xff,0x25,0x82,0x15,0x00,0x00],0x140021bd8⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 321+5+3658 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+321+5+3658 = 0x140020650#64+l.slide
    bv_omega
  let t1 := ope84a0e0000 u
  have pc0 : u.rip = plus p.entry 321 := atPC
  have ev0 : observe u ⟨.call (.rel 3658), 5⟩ = ⟨plus p.entry 321,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3658 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3658) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 326 := by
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
  have resumeEq : plus p.entry 326 = resume .windowsX86 p q := by rw [resume,link]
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
  refine congrStep (bodyStep (t := u) e broad 321 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3658), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope84a0e0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5506})), 6⟩ decode_ff2582150000 destPC h.live ?_) veneer
  rw [opff2582150000_eq t1 h.live canJump]
  exact .nil _

theorem bridge_close_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 471 r d) (dest : (transfer .windowsX86 q).dest = (.api 4))
    (link : (transfer .windowsX86 q).resume = 476)
    (params : preArgs .windows p u (.api 4) q) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 471 5 .pushReturn,bridge p ⟨0x140020680,[0xff,0x25,0x2a,0x15,0x00,0x00],0x140021bb0⟩ 0 6 true] t ∧ Arrival .windows p s t r d env 4 q := by
  have g := e.geometry
  have broad := h.broad
  have atPC := h.here
  let b : Stub := ⟨0x140020680,[0xff,0x25,0x2a,0x15,0x00,0x00],0x140021bb0⟩
  have mem : b ∈ (image .bind (profile .windows)).imports := .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
  have destEq : plus p.entry 471+5+3556 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+471+5+3556 = 0x140020680#64+l.slide
    bv_omega
  let t1 := ope8e40d0000 u
  have pc0 : u.rip = plus p.entry 471 := atPC
  have ev0 : observe u ⟨.call (.rel 3556), 5⟩ = ⟨plus p.entry 471,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data,h.sp];rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+3556 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+3556) = true := by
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
  have resumeAt : t1.mem.readSize .q (p.frame .bind (profile .windows)-8) = plus p.entry 476 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5418 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020680#64+p.slide+6+5418 = 0x140021bb0#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5418) = p.api 4 := by
    rw [slotAddr]
    exact Loaded.slotValue e (t := t1) bridgeFrame 4 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5418)) = true := by
    rw [value];exact (e.slots 4 (by decide)).2
  let t2 := opff252a150000 t1
  have api : t2.rip = p.api 4 := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  obtain ⟨back,step⟩ := gateAPI (env := env) (t := t2) g (j := 4) (by decide) h.live api
  have resumeEq : plus p.entry 476 = resume .windowsX86 p q := by rw [resume,link]
  have sp : t2.regs.rsp = p.frame .bind (profile .windows)-8 :=
    congrArg (fun x : Word => x-8) tos
  have ready : Ready .windows p t2 (.api 4) q := by
    refine ⟨dest,h.live,h.df,alignedFrame (os := .windows) g,
      ⟨sp,resumeAt.trans resumeEq⟩,(fun _ => by simpa [plus] using g.room 0 40 (by decide) (by decide)),?_⟩
    exact params t1.mem scratch
  have written : MemoryFrame (transient .windows p) u.mem t2.mem :=
    MemoryFrame.weaken scratch (fun _ hx => ⟨(retBelow g hx).1,by have := (retBelow g hx).2;omega⟩)
  have parked : Parked .windows p s t2 r d q :=
    ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft (MemoryFrame.weaken written (fun _ a => a.1))⟩,
      bridgeFrame,h.stored.extend g written,⟨sp,resumeAt.trans resumeEq⟩,h.fs,h.gs,h.csr⟩
  refine ⟨t2,?_,parked,back,step,ready⟩
  refine congrStep (bodyStep (t := u) e broad 471 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3556), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8e40d0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ decode_ff252a150000 destPC h.live ?_) veneer
  rw [opff252a150000_eq t1 h.live canJump]
  exact .nil _

end Quic.ShellUDP.Bind.X86_64.BindProof
