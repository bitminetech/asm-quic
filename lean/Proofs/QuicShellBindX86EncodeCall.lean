import Proofs.QuicShellBindX86EncodeEntry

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
variable {r : Report}

theorem slotSafe (g : Geometry .bind (profile os) p) (x : Word) (hit : returnCell os p x) :
    transient os p x := by
  obtain ⟨inside,lo⟩ := retBelow g hit
  exact ⟨inside,by omega⟩

theorem call_encode_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s) (w : Input)
    (h : Positioned .linux p s u 244 r (some fd)) :
    ∃ t, Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 244 3 .none,cpu .bind .linuxX86 p 247 4 .none,cpu .bind .linuxX86 p 251 5 .none,cpu .bind .linuxX86 p 256 5 .pushReturn] t ∧
      EncodedEntry .linux p s w r fd t := by
  have g := e.geometry
  let t1 := op4889ef u
  have pc0 : u.rip = plus p.entry 244 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ = ⟨plus p.entry 244,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3424 t1
  have pc1 : t1.rip = plus p.entry 247 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 247,4,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d542420 t2
  have pc2 : t2.rip = plus p.entry 251 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 251,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 256 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 244 3 .none,cpu .bind .linuxX86 p 247 4 .none,cpu .bind .linuxX86 p 251 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 244 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 247 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 251 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d542420_eq t2 h.live]
    exact .nil _
  have atChild : t3.rip+5+(-469) = ShellSockaddr.Registered.linkedEntry .linuxX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x243910#64+l.slide)+256+5+(-469) = 0x243840#64+l.slide
    bv_omega
  have cont : t3.rip+5 = plus p.entry 261 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope82bfeffff t3
  have sp : t3.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have canon : canonical (t3.rip+5+(-469)) = true := by
    rw [atChild]
    apply e.encodeCanonical
    exact withinSelf e.encodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .linux p) t3.mem v.mem := by
    change MemoryFrame _ _ (t3.mem.writeSize .q (t3.regs.rsp-8) (t3.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .linux p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t3.rip = plus p.entry 256 := loc
  have callEvent : observe t3 ⟨.call (.rel (-469)), 5⟩ = ⟨plus p.entry 256,5,Operand.data .bind .linuxX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .linux p env) p.ret t3 [cpu .bind .linuxX86 p 256 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t3) e h.broad 256 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-469)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope82bfeffff_eq t3 h.live canon]
    exact .nil _
  have stack := MemoryFrame.weaken written (fun _ hx => (retBelow g hx).1)
  refine ⟨v,run.append edge,⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft stack⟩,
    wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,?_,h.df,h.fs,h.gs,h.csr⟩
  · exact (Quic.DerIntGet.X86_64.readWordWrite t3.mem (t3.regs.rsp-8) (t3.rip+5)).trans cont
  change (⟨u.regs.rbp,u.regs.rsp,
    plus u.regs.rsp 32⟩ : ShellSockaddr.Buffers) = _
  rw [h.input,h.sp]
  simp [encodeBuffers,addr,addrOffset,profile,ShellAddress.X86_64.profile,plus];rfl

theorem call_encode_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s) (w : Input)
    (h : Positioned .macos p s u 342 r (some fd)) :
    ∃ t, Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 342 3 .none,cpu .bind .macosX86 p 345 4 .none,cpu .bind .macosX86 p 349 5 .none,cpu .bind .macosX86 p 354 5 .pushReturn] t ∧
      EncodedEntry .macos p s w r fd t := by
  have g := e.geometry
  let t1 := op4889ef u
  have pc0 : u.rip = plus p.entry 342 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ = ⟨plus p.entry 342,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3424 t1
  have pc1 : t1.rip = plus p.entry 345 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 345,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d542420 t2
  have pc2 : t2.rip = plus p.entry 349 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 349,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 354 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 342 3 .none,cpu .bind .macosX86 p 345 4 .none,cpu .bind .macosX86 p 349 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 342 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 345 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 349 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d542420_eq t2 h.live]
    exact .nil _
  have atChild : t3.rip+5+(-567) = ShellSockaddr.Registered.linkedEntry .macosX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014520#64+l.slide)+354+5+(-567) = 0x100014450#64+l.slide
    bv_omega
  have cont : t3.rip+5 = plus p.entry 359 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope8c9fdffff t3
  have sp : t3.regs.rsp = p.frame .bind .macosX86 := h.sp
  have canon : canonical (t3.rip+5+(-567)) = true := by
    rw [atChild]
    apply e.encodeCanonical
    exact withinSelf e.encodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .macos p) t3.mem v.mem := by
    change MemoryFrame _ _ (t3.mem.writeSize .q (t3.regs.rsp-8) (t3.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .macos p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t3.rip = plus p.entry 354 := loc
  have callEvent : observe t3 ⟨.call (.rel (-567)), 5⟩ = ⟨plus p.entry 354,5,Operand.data .bind .macosX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .macos p env) p.ret t3 [cpu .bind .macosX86 p 354 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t3) e h.broad 354 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-567)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope8c9fdffff_eq t3 h.live canon]
    exact .nil _
  have stack := MemoryFrame.weaken written (fun _ hx => (retBelow g hx).1)
  refine ⟨v,run.append edge,⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft stack⟩,
    wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,?_,h.df,h.fs,h.gs,h.csr⟩
  · exact (Quic.DerIntGet.X86_64.readWordWrite t3.mem (t3.regs.rsp-8) (t3.rip+5)).trans cont
  change (⟨u.regs.rbp,u.regs.rsp,
    plus u.regs.rsp 32⟩ : ShellSockaddr.Buffers) = _
  rw [h.input,h.sp]
  simp [encodeBuffers,addr,addrOffset,profile,ShellAddress.X86_64.profile,plus];rfl

theorem call_encode_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s) (w : Input)
    (h : Positioned .windows p s u 326 r (some fd)) :
    ∃ t, Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 326 3 .none,cpu .bind .windowsX86 p 329 5 .none,cpu .bind .windowsX86 p 334 5 .none,cpu .bind .windowsX86 p 339 5 .pushReturn] t ∧
      EncodedEntry .windows p s w r fd t := by
  have g := e.geometry
  let t1 := op4889ef u
  have pc0 : u.rip = plus p.entry 326 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ = ⟨plus p.entry 326,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d742430 t1
  have pc1 : t1.rip = plus p.entry 329 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 329,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d542450 t2
  have pc2 : t2.rip = plus p.entry 334 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ = ⟨plus p.entry 334,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 339 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 326 3 .none,cpu .bind .windowsX86 p 329 5 .none,cpu .bind .windowsX86 p 334 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 326 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4889ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 329 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d742430_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 334 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 80}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d542450_eq t2 h.live]
    exact .nil _
  have atChild : t3.rip+5+(-632) = ShellSockaddr.Registered.linkedEntry .windowsX86+p.slide := by
    rw [loc,e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001f6c0#64+l.slide)+339+5+(-632) = 0x14001f5a0#64+l.slide
    bv_omega
  have cont : t3.rip+5 = plus p.entry 344 := by
    rw [loc];simp [plus,BitVec.add_assoc]
  let v := ope888fdffff t3
  have sp : t3.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have canon : canonical (t3.rip+5+(-632)) = true := by
    rw [atChild]
    apply e.encodeCanonical
    exact withinSelf e.encodeText.code ⟨0,by decide,by simp; rfl⟩
  have written : MemoryFrame (returnCell .windows p) t3.mem v.mem := by
    change MemoryFrame _ _ (t3.mem.writeSize .q (t3.regs.rsp-8) (t3.rip+5))
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have wide : Frame .windows p s.mem v.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken written (fun _ hx => .inl (retBelow g hx).1))
  have atCall : t3.rip = plus p.entry 339 := loc
  have callEvent : observe t3 ⟨.call (.rel (-632)), 5⟩ = ⟨plus p.entry 339,5,Operand.data .bind .windowsX86 p .pushReturn⟩ := by
    simp [observe,atCall,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp]
  have edge : Segment (engine .windows p env) p.ret t3 [cpu .bind .windowsX86 p 339 5 .pushReturn] v := by
    refine congrStep (bodyStep (t := t3) e h.broad 339 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-632)), 5⟩ (by rfl) atCall h.live ?_) callEvent
    rw [ope888fdffff_eq t3 h.live canon]
    exact .nil _
  have stack := MemoryFrame.weaken written (fun _ hx => (retBelow g hx).1)
  refine ⟨v,run.append edge,⟨h.ctx,h.input,h.output,h.handle,Draft.stack g h.draft stack⟩,
    wide,h.stored.extend g (MemoryFrame.weaken written (slotSafe g)),
    h.live,congrArg (fun x => x-8) sp,atChild,?_,?_,h.df,h.fs,h.gs,h.csr⟩
  · exact (Quic.DerIntGet.X86_64.readWordWrite t3.mem (t3.regs.rsp-8) (t3.rip+5)).trans cont
  change (⟨u.regs.rbp,plus u.regs.rsp 48,
    plus u.regs.rsp 80⟩ : ShellSockaddr.Buffers) = _
  rw [h.input,h.sp]
  rfl

end Quic.ShellUDP.Bind.X86_64.BindProof
