import Proofs.QuicShellBindX86Stage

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

theorem call_publish_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : RowReady .linux p s u w env fd 339) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 339 4 .none,cpu .bind .linuxX86 p 343 4 .none,cpu .bind .linuxX86 p 347 5 .pushReturn] t ∧
      DecoderEntry .linux p s w env (some w.sockets.length) t ∧
      Row p ((model .linux).reader s) ((model .linux).reader t) w fd ∧
      t.regs.rbx = p.arg ∧ t.regs.r12 = p.list := by
  have ok : fitsSlot (some w.sockets.length) := by
    intro i hi;cases hi;exact h.row.room
  have g := e.geometry
  let t1 := op498d7608 u
  have pc0 : u.rip = plus p.entry 339 := h.here
  have ev0 : observe u ⟨.lea .q .rsi {base := some .r14, disp := 8}, 4⟩ = ⟨plus p.entry 339,4,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3c24 t1
  have pc1 : t1.rip = plus p.entry 343 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 343,4,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 347 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 339 4 .none,cpu .bind .linuxX86 p 343 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 339 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 8}, 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498d7608_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 343 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3c24_eq t1 h.live]
    exact .nil _
  have atChild : t2.rip+5+(-464) = ShellAddress.Registered.linkedEntry .linuxX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x243990#64+l.slide)+347+5+(-464) = 0x243920#64+l.slide
    bv_omega
  have cont : t2.rip+5 = plus p.entry 352 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope830feffff t2
  have sp : t2.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have canon : canonical (t2.rip+5+(-464)) = true := by
    rw [atChild]
    apply e.decodeCanonical
    exact withinSelf e.decodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .linux p) t2.mem v.mem := by
    change MemoryFrame _ _ (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .linux p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t2.rip = plus p.entry 347 := loc
  have callEvent : observe t2 ⟨.call (.rel (-464)), 5⟩ = ⟨plus p.entry 347,5,Operand.data .bind .linuxX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .linux p env) p.ret t2 [cpu .bind .linuxX86 p 347 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t2) e h.broad 347 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-464)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope830feffff_eq t2 h.live canon]
    exact .nil _
  have pointers : ShellAddress.X86_64.buffers v = decodeBuffers .linuxX86 p (some w.sockets.length) := by
    change (⟨u.regs.rsp,u.regs.r14+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.slot]
    simp [decodeBuffers,addr,addrOffset,plus,rowBase];rfl
  obtain ⟨named,change,head⟩ := keepReturn g written h.data
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,pointers,named,ok,h.df,h.fs,h.gs,h.csr⟩,
    h.row.keep change,h.ctx,h.output⟩
  exact (Quic.DerIntGet.X86_64.readWordWrite t2.mem (t2.regs.rsp-8) (t2.rip+5)).trans cont

theorem call_copy_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : IndexReady .linux p s u w env fd 367) :
    ∃ t, Segment (engine .linux p env) p.ret u
      [cpu .bind .linuxX86 p 367 5 .none,cpu .bind .linuxX86 p 372 4 .none,cpu .bind .linuxX86 p 376 5 .pushReturn] t ∧
      DecoderEntry .linux p s w env none t ∧
      Committed p ((model .linux).reader s) ((model .linux).reader t) w env fd := by
  have ok : fitsSlot none := by
    intro i hi;cases hi
  have g := e.geometry
  let t1 := op498d742408 u
  have pc0 : u.rip = plus p.entry 367 := h.here
  have ev0 : observe u ⟨.lea .q .rsi {base := some .r12, disp := 8}, 5⟩ = ⟨plus p.entry 367,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3c24 t1
  have pc1 : t1.rip = plus p.entry 372 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 372,4,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 376 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 367 5 .none,cpu .bind .linuxX86 p 372 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 367 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r12, disp := 8}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498d742408_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 372 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3c24_eq t1 h.live]
    exact .nil _
  have atChild : t2.rip+5+(-493) = ShellAddress.Registered.linkedEntry .linuxX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x243990#64+l.slide)+376+5+(-493) = 0x243920#64+l.slide
    bv_omega
  have cont : t2.rip+5 = plus p.entry 381 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope813feffff t2
  have sp : t2.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have canon : canonical (t2.rip+5+(-493)) = true := by
    rw [atChild]
    apply e.decodeCanonical
    exact withinSelf e.decodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .linux p) t2.mem v.mem := by
    change MemoryFrame _ _ (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .linux p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t2.rip = plus p.entry 376 := loc
  have callEvent : observe t2 ⟨.call (.rel (-493)), 5⟩ = ⟨plus p.entry 376,5,Operand.data .bind .linuxX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .linux p env) p.ret t2 [cpu .bind .linuxX86 p 376 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t2) e h.broad 376 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-493)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope813feffff_eq t2 h.live canon]
    exact .nil _
  have pointers : ShellAddress.X86_64.buffers v = decodeBuffers .linuxX86 p none := by
    change (⟨u.regs.rsp,u.regs.r12+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.output]
    simp [decodeBuffers,addr,addrOffset,plus];rfl
  obtain ⟨named,change,head⟩ := keepReturn g written h.data
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,pointers,named,ok,h.df,h.fs,h.gs,h.csr⟩,
    h.row.keep change head⟩
  exact (Quic.DerIntGet.X86_64.readWordWrite t2.mem (t2.regs.rsp-8) (t2.rip+5)).trans cont


theorem call_publish_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : RowReady .macos p s u w env fd 424) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 424 4 .none,cpu .bind .macosX86 p 428 4 .none,cpu .bind .macosX86 p 432 5 .pushReturn] t ∧
      DecoderEntry .macos p s w env (some w.sockets.length) t ∧
      Row p ((model .macos).reader s) ((model .macos).reader t) w fd ∧
      t.regs.rbx = p.arg ∧ t.regs.r12 = p.list := by
  have ok : fitsSlot (some w.sockets.length) := by
    intro i hi;cases hi;exact h.row.room
  have g := e.geometry
  let t1 := op498d7608 u
  have pc0 : u.rip = plus p.entry 424 := h.here
  have ev0 : observe u ⟨.lea .q .rsi {base := some .r14, disp := 8}, 4⟩ = ⟨plus p.entry 424,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3c24 t1
  have pc1 : t1.rip = plus p.entry 428 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 428,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 432 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 424 4 .none,cpu .bind .macosX86 p 428 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 424 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 8}, 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498d7608_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 428 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3c24_eq t1 h.live]
    exact .nil _
  have atChild : t2.rip+5+(-549) = ShellAddress.Registered.linkedEntry .macosX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+432+5+(-549) = 0x1000144b0#64+l.slide
    bv_omega
  have cont : t2.rip+5 = plus p.entry 437 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope8dbfdffff t2
  have sp : t2.regs.rsp = p.frame .bind .macosX86 := h.sp
  have canon : canonical (t2.rip+5+(-549)) = true := by
    rw [atChild]
    apply e.decodeCanonical
    exact withinSelf e.decodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .macos p) t2.mem v.mem := by
    change MemoryFrame _ _ (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .macos p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t2.rip = plus p.entry 432 := loc
  have callEvent : observe t2 ⟨.call (.rel (-549)), 5⟩ = ⟨plus p.entry 432,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .macos p env) p.ret t2 [cpu .bind .macosX86 p 432 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t2) e h.broad 432 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-549)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope8dbfdffff_eq t2 h.live canon]
    exact .nil _
  have pointers : ShellAddress.X86_64.buffers v = decodeBuffers .macosX86 p (some w.sockets.length) := by
    change (⟨u.regs.rsp,u.regs.r14+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.slot]
    simp [decodeBuffers,addr,addrOffset,plus,rowBase];rfl
  obtain ⟨named,change,head⟩ := keepReturn g written h.data
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,pointers,named,ok,h.df,h.fs,h.gs,h.csr⟩,
    h.row.keep change,h.ctx,h.output⟩
  exact (Quic.DerIntGet.X86_64.readWordWrite t2.mem (t2.regs.rsp-8) (t2.rip+5)).trans cont

theorem call_copy_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : IndexReady .macos p s u w env fd 452) :
    ∃ t, Segment (engine .macos p env) p.ret u
      [cpu .bind .macosX86 p 452 5 .none,cpu .bind .macosX86 p 457 4 .none,cpu .bind .macosX86 p 461 5 .pushReturn] t ∧
      DecoderEntry .macos p s w env none t ∧
      Committed p ((model .macos).reader s) ((model .macos).reader t) w env fd := by
  have ok : fitsSlot none := by
    intro i hi;cases hi
  have g := e.geometry
  let t1 := op498d742408 u
  have pc0 : u.rip = plus p.entry 452 := h.here
  have ev0 : observe u ⟨.lea .q .rsi {base := some .r12, disp := 8}, 5⟩ = ⟨plus p.entry 452,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3c24 t1
  have pc1 : t1.rip = plus p.entry 457 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 457,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 461 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 452 5 .none,cpu .bind .macosX86 p 457 4 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 452 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r12, disp := 8}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498d742408_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 457 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3c24_eq t1 h.live]
    exact .nil _
  have atChild : t2.rip+5+(-578) = ShellAddress.Registered.linkedEntry .macosX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+461+5+(-578) = 0x1000144b0#64+l.slide
    bv_omega
  have cont : t2.rip+5 = plus p.entry 466 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope8befdffff t2
  have sp : t2.regs.rsp = p.frame .bind .macosX86 := h.sp
  have canon : canonical (t2.rip+5+(-578)) = true := by
    rw [atChild]
    apply e.decodeCanonical
    exact withinSelf e.decodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .macos p) t2.mem v.mem := by
    change MemoryFrame _ _ (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .macos p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t2.rip = plus p.entry 461 := loc
  have callEvent : observe t2 ⟨.call (.rel (-578)), 5⟩ = ⟨plus p.entry 461,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .macos p env) p.ret t2 [cpu .bind .macosX86 p 461 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t2) e h.broad 461 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-578)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope8befdffff_eq t2 h.live canon]
    exact .nil _
  have pointers : ShellAddress.X86_64.buffers v = decodeBuffers .macosX86 p none := by
    change (⟨u.regs.rsp,u.regs.r12+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.output]
    simp [decodeBuffers,addr,addrOffset,plus];rfl
  obtain ⟨named,change,head⟩ := keepReturn g written h.data
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,pointers,named,ok,h.df,h.fs,h.gs,h.csr⟩,
    h.row.keep change head⟩
  exact (Quic.DerIntGet.X86_64.readWordWrite t2.mem (t2.regs.rsp-8) (t2.rip+5)).trans cont


theorem call_publish_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : RowReady .windows p s u w env fd 412) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 412 4 .none,cpu .bind .windowsX86 p 416 5 .none,cpu .bind .windowsX86 p 421 5 .pushReturn] t ∧
      DecoderEntry .windows p s w env (some w.sockets.length) t ∧
      Row p ((model .windows).reader s) ((model .windows).reader t) w fd ∧
      t.regs.rbx = p.arg ∧ t.regs.r12 = p.list := by
  have ok : fitsSlot (some w.sockets.length) := by
    intro i hi;cases hi;exact h.row.room
  have g := e.geometry
  let t1 := op498d7608 u
  have pc0 : u.rip = plus p.entry 412 := h.here
  have ev0 : observe u ⟨.lea .q .rsi {base := some .r14, disp := 8}, 4⟩ = ⟨plus p.entry 412,4,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d7c2430 t1
  have pc1 : t1.rip = plus p.entry 416 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 416,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 421 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 412 4 .none,cpu .bind .windowsX86 p 416 5 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 412 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 8}, 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498d7608_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 416 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d7c2430_eq t1 h.live]
    exact .nil _
  have atChild : t2.rip+5+(-618) = ShellAddress.Registered.linkedEntry .windowsX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+421+5+(-618) = 0x14001f600#64+l.slide
    bv_omega
  have cont : t2.rip+5 = plus p.entry 426 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope896fdffff t2
  have sp : t2.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have canon : canonical (t2.rip+5+(-618)) = true := by
    rw [atChild]
    apply e.decodeCanonical
    exact withinSelf e.decodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .windows p) t2.mem v.mem := by
    change MemoryFrame _ _ (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .windows p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t2.rip = plus p.entry 421 := loc
  have callEvent : observe t2 ⟨.call (.rel (-618)), 5⟩ = ⟨plus p.entry 421,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .windows p env) p.ret t2 [cpu .bind .windowsX86 p 421 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t2) e h.broad 421 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-618)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope896fdffff_eq t2 h.live canon]
    exact .nil _
  have pointers : ShellAddress.X86_64.buffers v = decodeBuffers .windowsX86 p (some w.sockets.length) := by
    change (⟨u.regs.rsp+48,u.regs.r14+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.slot]
    rfl
  obtain ⟨named,change,head⟩ := keepReturn g written h.data
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,pointers,named,ok,h.df,h.fs,h.gs,h.csr⟩,
    h.row.keep change,h.ctx,h.output⟩
  exact (Quic.DerIntGet.X86_64.readWordWrite t2.mem (t2.regs.rsp-8) (t2.rip+5)).trans cont

theorem call_copy_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : IndexReady .windows p s u w env fd 441) :
    ∃ t, Segment (engine .windows p env) p.ret u
      [cpu .bind .windowsX86 p 441 5 .none,cpu .bind .windowsX86 p 446 5 .none,cpu .bind .windowsX86 p 451 5 .pushReturn] t ∧
      DecoderEntry .windows p s w env none t ∧
      Committed p ((model .windows).reader s) ((model .windows).reader t) w env fd := by
  have ok : fitsSlot none := by
    intro i hi;cases hi
  have g := e.geometry
  let t1 := op498d742408 u
  have pc0 : u.rip = plus p.entry 441 := h.here
  have ev0 : observe u ⟨.lea .q .rsi {base := some .r12, disp := 8}, 5⟩ = ⟨plus p.entry 441,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d7c2430 t1
  have pc1 : t1.rip = plus p.entry 446 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 446,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 451 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 441 5 .none,cpu .bind .windowsX86 p 446 5 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 441 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r12, disp := 8}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op498d742408_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 446 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d7c2430_eq t1 h.live]
    exact .nil _
  have atChild : t2.rip+5+(-648) = ShellAddress.Registered.linkedEntry .windowsX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+451+5+(-648) = 0x14001f600#64+l.slide
    bv_omega
  have cont : t2.rip+5 = plus p.entry 456 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope878fdffff t2
  have sp : t2.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have canon : canonical (t2.rip+5+(-648)) = true := by
    rw [atChild]
    apply e.decodeCanonical
    exact withinSelf e.decodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .windows p) t2.mem v.mem := by
    change MemoryFrame _ _ (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .windows p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t2.rip = plus p.entry 451 := loc
  have callEvent : observe t2 ⟨.call (.rel (-648)), 5⟩ = ⟨plus p.entry 451,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .windows p env) p.ret t2 [cpu .bind .windowsX86 p 451 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t2) e h.broad 451 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-648)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope878fdffff_eq t2 h.live canon]
    exact .nil _
  have pointers : ShellAddress.X86_64.buffers v = decodeBuffers .windowsX86 p none := by
    change (⟨u.regs.rsp+48,u.regs.r12+8⟩ : ShellAddress.Buffers) = _
    rw [h.sp,h.output]
    rfl
  obtain ⟨named,change,head⟩ := keepReturn g written h.data
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,pointers,named,ok,h.df,h.fs,h.gs,h.csr⟩,
    h.row.keep change head⟩
  exact (Quic.DerIntGet.X86_64.readWordWrite t2.mem (t2.regs.rsp-8) (t2.rip+5)).trans cont


end Quic.ShellUDP.Bind.X86_64.BindProof
