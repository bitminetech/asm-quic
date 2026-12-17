import Proofs.QuicShellBindX86HelperInvoke
import Proofs.QuicShellBindX86HelperArgs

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

open Quic.ShellBind (Report Outcome)
variable {r : Report} {d : Option Word} {o : Outcome} {target back : Word}

theorem jump_mode {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 145 r (some fd))
    (valid : ShellBind.validHandle .macos fd)
    (inputs : u.regs.rdi = addr .macosX86 p ∧ u.regs.rsi = addr .macosX86 p+24)
    (data0 : u.mem.readSize .q (addr .macosX86 p) = fd)
    (data1 : u.mem.readSize .q (addr .macosX86 p+8) = 4)
    (data2 : u.mem.readSize .q (addr .macosX86 p+16) = 4) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 145 5 .pushReturn] t ∧
      Nested .macos p s t r (some fd) (fcntlKey .x86 p .nonblock).entry (fcntlKey .x86 p .nonblock).ret ∧
      FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,4,4⟩ := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 150 = (fcntlKey .x86 p .nonblock).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change 0x100014520#64+l.slide+150 = 0x1000145b1#64+l.slide+5
    bv_omega
  have atChild : u.rip+5+(-406) = (fcntlKey .x86 p .nonblock).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change (0x100014520#64+l.slide)+145+5+(-406) = 0x100014420#64+l.slide
    bv_omega
  have cont : u.rip+5 = plus p.entry 150 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope86afeffff u
  have sp : u.regs.rsp = p.frame .bind .macosX86 := h.sp
  have canon : canonical (u.rip+5+(-406)) = true := by
    rw [atChild]
    obtain ⟨_,_,_,_,code,_⟩ := e.mac rfl .nonblock _ (staticOf h.broad)
    apply code
    left
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < (ShellFcntl.image .x86).code.length by decide)⟩
  have written : MemoryFrame (returnCell .macos p) u.mem v.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .macos p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : u.rip = plus p.entry 145 := loc
  have callEvent : observe u ⟨.call (.rel (-406)), 5⟩ = ⟨plus p.entry 145,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 145 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := u) e h.broad 145 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-406)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope86afeffff_eq u h.live canon]
    exact .nil _
  have stack := MemoryFrame.weaken written (fun _ hx => (retBelow g hx).1)
  have nested : Nested .macos p s v r (some fd) (fcntlKey .x86 p .nonblock).entry (fcntlKey .x86 p .nonblock).ret := by
    refine ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft stack⟩,
      wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
      h.live,congrArg (fun x => x-8) sp,atChild,?_,h.df,h.fs,h.gs,h.csr⟩
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q (p.frame .bind .macosX86-8) = _
    rw [← sp,Quic.DerIntGet.X86_64.readWordWrite]
    exact cont.trans back
  refine ⟨v,edge,nested,modeEntry e nested inputs ?_ ?_ ?_ valid⟩
  · refine (MemoryFrame.read64 written _ ?_).trans data0
    intro a ha hit
    obtain ⟨j,hj,eq⟩ := hit
    change p.frame .bind .macosX86+0+BitVec.ofNat 64 a =
      p.frame .bind .macosX86-8+BitVec.ofNat 64 j at eq
    bv_omega
  · refine (MemoryFrame.read64 written _ ?_).trans data1
    intro a ha hit
    obtain ⟨j,hj,eq⟩ := hit
    change p.frame .bind .macosX86+0+8+BitVec.ofNat 64 a =
      p.frame .bind .macosX86-8+BitVec.ofNat 64 j at eq
    bv_omega
  · refine (MemoryFrame.read64 written _ ?_).trans data2
    intro a ha hit
    obtain ⟨j,hj,eq⟩ := hit
    change p.frame .bind .macosX86+0+16+BitVec.ofNat 64 a =
      p.frame .bind .macosX86-8+BitVec.ofNat 64 j at eq
    bv_omega

theorem jump_flag {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Positioned .macos p s u 198 r (some fd))
    (valid : ShellBind.validHandle .macos fd)
    (inputs : u.regs.rdi = addr .macosX86 p ∧ u.regs.rsi = addr .macosX86 p+24)
    (data0 : u.mem.readSize .q (addr .macosX86 p) = fd)
    (data1 : u.mem.readSize .q (addr .macosX86 p+8) = 2)
    (data2 : u.mem.readSize .q (addr .macosX86 p+16) = 1) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 198 5 .pushReturn] t ∧
      Nested .macos p s t r (some fd) (fcntlKey .x86 p .cloexec).entry (fcntlKey .x86 p .cloexec).ret ∧
      FcntlEntry ShellFcntl.X86_64.model p t ⟨fd,2,1⟩ := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 203 = (fcntlKey .x86 p .cloexec).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change 0x100014520#64+l.slide+203 = 0x1000145e6#64+l.slide+5
    bv_omega
  have atChild : u.rip+5+(-459) = (fcntlKey .x86 p .cloexec).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold fcntlKey;rw [e.linked.slide]
    change (0x100014520#64+l.slide)+198+5+(-459) = 0x100014420#64+l.slide
    bv_omega
  have cont : u.rip+5 = plus p.entry 203 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope835feffff u
  have sp : u.regs.rsp = p.frame .bind .macosX86 := h.sp
  have canon : canonical (u.rip+5+(-459)) = true := by
    rw [atChild]
    obtain ⟨_,_,_,_,code,_⟩ := e.mac rfl .cloexec _ (staticOf h.broad)
    apply code
    left
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < (ShellFcntl.image .x86).code.length by decide)⟩
  have written : MemoryFrame (returnCell .macos p) u.mem v.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .macos p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : u.rip = plus p.entry 198 := loc
  have callEvent : observe u ⟨.call (.rel (-459)), 5⟩ = ⟨plus p.entry 198,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 198 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := u) e h.broad 198 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-459)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope835feffff_eq u h.live canon]
    exact .nil _
  have stack := MemoryFrame.weaken written (fun _ hx => (retBelow g hx).1)
  have nested : Nested .macos p s v r (some fd) (fcntlKey .x86 p .cloexec).entry (fcntlKey .x86 p .cloexec).ret := by
    refine ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft stack⟩,
      wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
      h.live,congrArg (fun x => x-8) sp,atChild,?_,h.df,h.fs,h.gs,h.csr⟩
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q (p.frame .bind .macosX86-8) = _
    rw [← sp,Quic.DerIntGet.X86_64.readWordWrite]
    exact cont.trans back
  refine ⟨v,edge,nested,flagEntry e nested inputs ?_ ?_ ?_ valid⟩
  · refine (MemoryFrame.read64 written _ ?_).trans data0
    intro a ha hit
    obtain ⟨j,hj,eq⟩ := hit
    change p.frame .bind .macosX86+0+BitVec.ofNat 64 a =
      p.frame .bind .macosX86-8+BitVec.ofNat 64 j at eq
    bv_omega
  · refine (MemoryFrame.read64 written _ ?_).trans data1
    intro a ha hit
    obtain ⟨j,hj,eq⟩ := hit
    change p.frame .bind .macosX86+0+8+BitVec.ofNat 64 a =
      p.frame .bind .macosX86-8+BitVec.ofNat 64 j at eq
    bv_omega
  · refine (MemoryFrame.read64 written _ ?_).trans data2
    intro a ha hit
    obtain ⟨j,hj,eq⟩ := hit
    change p.frame .bind .macosX86+0+16+BitVec.ofNat 64 a =
      p.frame .bind .macosX86-8+BitVec.ofNat 64 j at eq
    bv_omega

theorem jump_startup {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 73 r none) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 73 5 .pushReturn] t ∧
      Nested .windows p s t r none (winsockKey .x86 .startup p).entry (winsockKey .x86 .startup p).ret ∧
      WinEntry (Winsock.X86_64.model .startup) p t 0 := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 78 = (winsockKey .x86 .startup p).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change 0x14001f6c0#64+l.slide+78 = 0x14001f709#64+l.slide+5
    bv_omega
  have atChild : u.rip+5+(-494) = (winsockKey .x86 .startup p).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change (0x14001f6c0#64+l.slide)+73+5+(-494) = 0x14001f520#64+l.slide
    bv_omega
  have cont : u.rip+5 = plus p.entry 78 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope812feffff u
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have canon : canonical (u.rip+5+(-494)) = true := by
    rw [atChild]
    obtain ⟨_,_,_,_,code,_⟩ := e.win rfl .startup _ (staticOf h.broad)
    apply code
    left
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < (Winsock.image .x86 .startup).code.length by decide)⟩
  have written : MemoryFrame (returnCell .windows p) u.mem v.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .windows p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : u.rip = plus p.entry 73 := loc
  have callEvent : observe u ⟨.call (.rel (-494)), 5⟩ = ⟨plus p.entry 73,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 73 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := u) e h.broad 73 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-494)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope812feffff_eq u h.live canon]
    exact .nil _
  have stack := MemoryFrame.weaken written (fun _ hx => (retBelow g hx).1)
  have nested : Nested .windows p s v r none (winsockKey .x86 .startup p).entry (winsockKey .x86 .startup p).ret := by
    refine ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft stack⟩,
      wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
      h.live,congrArg (fun x => x-8) sp,atChild,?_,h.df,h.fs,h.gs,h.csr⟩
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q (p.frame .bind .windowsX86-8) = _
    rw [← sp,Quic.DerIntGet.X86_64.readWordWrite]
    exact cont.trans back
  exact ⟨v,edge,nested,startupEntry e nested⟩

theorem jump_reset {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Positioned .windows p s u 191 r (some fd))
    (valid : ShellBind.validHandle .windows fd)
    (inputs : u.regs.rdi = addr .windowsX86 p ∧ u.regs.rsi = addr .windowsX86 p+8)
    (data0 : u.mem.readSize .q (addr .windowsX86 p) = fd) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 191 5 .pushReturn] t ∧
      Nested .windows p s t r (some fd) (winsockKey .x86 .reset p).entry (winsockKey .x86 .reset p).ret ∧
      WinEntry (Winsock.X86_64.model .reset) p t fd := by
  have g := e.geometry
  have loc := h.here
  have back : plus p.entry 196 = (winsockKey .x86 .reset p).ret := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change 0x14001f6c0#64+l.slide+196 = 0x14001f77f#64+l.slide+5
    bv_omega
  have atChild : u.rip+5+(-580) = (winsockKey .x86 .reset p).entry := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry]
    unfold winsockKey;rw [e.linked.slide]
    change (0x14001f6c0#64+l.slide)+191+5+(-580) = 0x14001f540#64+l.slide
    bv_omega
  have cont : u.rip+5 = plus p.entry 196 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope8bcfdffff u
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have canon : canonical (u.rip+5+(-580)) = true := by
    rw [atChild]
    obtain ⟨_,_,_,_,code,_⟩ := e.win rfl .reset _ (staticOf h.broad)
    apply code
    left
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < (Winsock.image .x86 .reset).code.length by decide)⟩
  have written : MemoryFrame (returnCell .windows p) u.mem v.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .windows p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : u.rip = plus p.entry 191 := loc
  have callEvent : observe u ⟨.call (.rel (-580)), 5⟩ = ⟨plus p.entry 191,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 191 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := u) e h.broad 191 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-580)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope8bcfdffff_eq u h.live canon]
    exact .nil _
  have stack := MemoryFrame.weaken written (fun _ hx => (retBelow g hx).1)
  have nested : Nested .windows p s v r (some fd) (winsockKey .x86 .reset p).entry (winsockKey .x86 .reset p).ret := by
    refine ⟨⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft stack⟩,
      wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
      h.live,congrArg (fun x => x-8) sp,atChild,?_,h.df,h.fs,h.gs,h.csr⟩
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q (p.frame .bind .windowsX86-8) = _
    rw [← sp,Quic.DerIntGet.X86_64.readWordWrite]
    exact cont.trans back
  refine ⟨v,edge,nested,resetEntry e nested inputs ?_ valid⟩
  · refine (MemoryFrame.read64 written _ ?_).trans data0
    intro a ha hit
    obtain ⟨j,hj,eq⟩ := hit
    change p.frame .bind .windowsX86+48+BitVec.ofNat 64 a =
      p.frame .bind .windowsX86-8+BitVec.ofNat 64 j at eq
    bv_omega

end Quic.ShellUDP.Bind.X86_64.BindProof
