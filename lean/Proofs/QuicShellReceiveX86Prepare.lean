import Proofs.QuicShellReceiveX86Args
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

theorem prepare_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (input : Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (h : Space .linux p s w past i off fd u)
    (hit : w.sockets[i]? = some fd) (k : Nat) :
    ∃ t, Segment (engine .linux p env) p.ret u (preparePlan p .linuxX86) t ∧
      Prepared .linux p s w past i off fd 110 .kernel (.recvfrom k off (ShellReceive.request .linux fd)) t := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .receive .linuxX86 := h.sp
  have cursor : u.regs.rbp+u.regs.rcx = plus p.list off := by
    rw [h.list,h.cursor]
    rfl
  have scratch : MemoryFrame (transient .linux p) u.mem
      (u.mem.writeSize .d (u.regs.rsp+32) 32) := by
    rw [sp]
    exact MemoryFrame.weaken (lengthWrite u.mem (lenPtr .linuxX86 p)) (lenSafe (os := .linux) g)
  have broad : Frame .linux p s.mem (u.mem.writeSize .d (u.regs.rsp+32) 32) :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken scratch (fun _ hit => .inl hit.1))
  let t1 := op4c8d740d00 u
  have pc0 : u.rip = plus p.entry 65 := h.pc
  have ev0 : observe u ⟨.lea .q .r14 {base := some .rbp, index := some .rcx}, 5⟩ = ⟨plus p.entry 65,5,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opc744242020000000 t1
  have pc1 : t1.rip = plus p.entry 70 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ = ⟨plus p.entry 70,8,Operand.data .receive .linuxX86 p (.frame .write 32 4)⟩ := by
    have base : t1.regs.rsp = p.frame .receive .linuxX86 := sp
    simp [base,plus,observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  let t3 := op4c89ef t2
  have pc2 : t2.rip = plus p.entry 78 := by
    change t1.rip+8 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 78,3,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op498d7640 t3
  have pc3 : t3.rip = plus p.entry 81 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rsi {base := some .r14, disp := 64}, 4⟩ = ⟨plus p.entry 81,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opba00080000 t4
  have pc4 : t4.rip = plus p.entry 85 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .rdx) (.imm 2048), 5⟩ = ⟨plus p.entry 85,5,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op41ba40000000 t5
  have pc5 : t5.rip = plus p.entry 90 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .r10) (.imm 64), 6⟩ = ⟨plus p.entry 90,6,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op4c8d0424 t6
  have pc6 : t6.rip = plus p.entry 96 := by
    change t5.rip+6 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.lea .q .r8 {base := some .rsp}, 4⟩ = ⟨plus p.entry 96,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := op4c8d4c2420 t7
  have pc7 : t7.rip = plus p.entry 100 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 ⟨.lea .q .r9 {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 100,5,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  let t9 := opb82d000000 t8
  have pc8 : t8.rip = plus p.entry 105 := by
    change t7.rip+5 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 ⟨.mov .d (.reg .rax) (.imm 45), 5⟩ = ⟨plus p.entry 105,5,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  have loc : t9.rip = plus p.entry 110 := by
    change t8.rip+5 = _
    rw [pc8];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 65 5 .none,cpu .receive .linuxX86 p 70 8 (.frame .write 32 4),cpu .receive .linuxX86 p 78 3 .none,cpu .receive .linuxX86 p 81 4 .none,cpu .receive .linuxX86 p 85 5 .none,cpu .receive .linuxX86 p 90 6 .none,cpu .receive .linuxX86 p 96 4 .none,cpu .receive .linuxX86 p 100 5 .none,cpu .receive .linuxX86 p 105 5 .none] t9 := by
    refine congrStep (bodyStep (t := u) e h.broad 65 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r14 {base := some .rbp, index := some .rcx}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c8d740d00_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 70 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opc744242020000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad 78 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c89ef_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e broad 81 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 64}, 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498d7640_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e broad 85 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 2048), 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [opba00080000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e broad 90 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r10) (.imm 64), 6⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op41ba40000000_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e broad 96 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .r8 {base := some .rsp}, 4⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op4c8d0424_eq t6 h.live]
    refine congrStep (bodyStep (t := t7) e broad 100 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r9 {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc7 h.live ?_) ev7
    rw [op4c8d4c2420_eq t7 h.live]
    refine congrStep (bodyStep (t := t8) e broad 105 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 45), 5⟩ (by rfl) pc8 h.live ?_) ev8
    rw [opb82d000000_eq t8 h.live]
    exact .nil _
  obtain ⟨fr,stored,log⟩ := afterScratch (t := t9) g h.toLoopState scratch
  have ptr : t9.regs.r14 = plus p.list off := cursor
  refine ⟨t9,run,⟨⟨⟨fr,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.list,h.index,log⟩,
    hit,h.handle,ptr,h.room,?_⟩⟩
  have source : (preparedArgs .linux t9).source = (buffers .linuxX86 p off).input := by
    simpa [buffers,addrOffset,plus] using sp
  have len : (preparedArgs .linux t9).addrlen = lenPtr .linuxX86 p := by
    exact (congrArg (fun x => x+32) sp)
  have data : (preparedArgs .linux t9).data = plus p.list off+64 :=
    congrArg (fun x => x+64) ptr
  refine ⟨⟨rfl,rfl⟩,h.handle,data,rfl,rfl,rfl,source,len,?_,rfl,?_,?_,?_⟩
  · rw [len]
    change t9.mem.readSize .d (p.frame .receive .linuxX86+32) = 32
    rw [← sp]
    exact lengthValue u.mem (u.regs.rsp+32)
  · rw [data];exact dataRoom g h.room
  · rw [source];exact sourceRoom g off
  · rw [len];exact lengthRoom g


theorem prepare_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (input : Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (h : Space .macos p s w past i off fd u)
    (hit : w.sockets[i]? = some fd) (k : Nat) :
    ∃ t, Segment (engine .macos p env) p.ret u (preparePlan p .macosX86) t ∧
      Prepared .macos p s w past i off fd 104 .first (.recvfrom k off (ShellReceive.request .macos fd)) t := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .receive .macosX86 := h.sp
  have cursor : u.regs.rbp+u.regs.rcx = plus p.list off := by
    rw [h.list,h.cursor]
    rfl
  have scratch : MemoryFrame (transient .macos p) u.mem
      (u.mem.writeSize .d (u.regs.rsp+32) 32) := by
    rw [sp]
    exact MemoryFrame.weaken (lengthWrite u.mem (lenPtr .macosX86 p)) (lenSafe (os := .macos) g)
  have broad : Frame .macos p s.mem (u.mem.writeSize .d (u.regs.rsp+32) 32) :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken scratch (fun _ hit => .inl hit.1))
  let t1 := op4c8d740d00 u
  have pc0 : u.rip = plus p.entry 65 := h.pc
  have ev0 : observe u ⟨.lea .q .r14 {base := some .rbp, index := some .rcx}, 5⟩ = ⟨plus p.entry 65,5,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opc744242020000000 t1
  have pc1 : t1.rip = plus p.entry 70 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ = ⟨plus p.entry 70,8,Operand.data .receive .macosX86 p (.frame .write 32 4)⟩ := by
    have base : t1.regs.rsp = p.frame .receive .macosX86 := sp
    simp [base,plus,observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  let t3 := op4489ef t2
  have pc2 : t2.rip = plus p.entry 78 := by
    change t1.rip+8 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 78,3,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op498d7640 t3
  have pc3 : t3.rip = plus p.entry 81 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rsi {base := some .r14, disp := 64}, 4⟩ = ⟨plus p.entry 81,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := opba00080000 t4
  have pc4 : t4.rip = plus p.entry 85 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .rdx) (.imm 2048), 5⟩ = ⟨plus p.entry 85,5,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := opb980000000 t5
  have pc5 : t5.rip = plus p.entry 90 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩ = ⟨plus p.entry 90,5,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op4c8d0424 t6
  have pc6 : t6.rip = plus p.entry 95 := by
    change t5.rip+5 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.lea .q .r8 {base := some .rsp}, 4⟩ = ⟨plus p.entry 95,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := op4c8d4c2420 t7
  have pc7 : t7.rip = plus p.entry 99 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 ⟨.lea .q .r9 {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 99,5,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have loc : t8.rip = plus p.entry 104 := by
    change t7.rip+5 = _
    rw [pc7];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 65 5 .none,cpu .receive .macosX86 p 70 8 (.frame .write 32 4),cpu .receive .macosX86 p 78 3 .none,cpu .receive .macosX86 p 81 4 .none,cpu .receive .macosX86 p 85 5 .none,cpu .receive .macosX86 p 90 5 .none,cpu .receive .macosX86 p 95 4 .none,cpu .receive .macosX86 p 99 5 .none] t8 := by
    refine congrStep (bodyStep (t := u) e h.broad 65 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r14 {base := some .rbp, index := some .rcx}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c8d740d00_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 70 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 32}) (.imm 32), 8⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opc744242020000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad 78 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4489ef_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e broad 81 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 64}, 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498d7640_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e broad 85 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.imm 2048), 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [opba00080000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e broad 90 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩ (by rfl) pc5 h.live ?_) ev5
    rw [opb980000000_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e broad 95 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .r8 {base := some .rsp}, 4⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op4c8d0424_eq t6 h.live]
    refine congrStep (bodyStep (t := t7) e broad 99 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r9 {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc7 h.live ?_) ev7
    rw [op4c8d4c2420_eq t7 h.live]
    exact .nil _
  obtain ⟨fr,stored,log⟩ := afterScratch (t := t8) g h.toLoopState scratch
  have ptr : t8.regs.r14 = plus p.list off := cursor
  refine ⟨t8,run,⟨⟨⟨fr,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.list,h.index,log⟩,
    hit,h.handle,ptr,h.room,?_⟩⟩
  have fdok : Value.trunc .d u.regs.r13 = fd := by
    rw [h.handle]
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    exact lowFd fd (input.valid.2.2.1 fd (eq ▸ List.getElem_mem lt))
  have source : (preparedArgs .macos t8).source = (buffers .macosX86 p off).input := by
    simpa [buffers,addrOffset,plus] using sp
  have len : (preparedArgs .macos t8).addrlen = lenPtr .macosX86 p := by
    exact (congrArg (fun x => x+32) sp)
  have data : (preparedArgs .macos t8).data = plus p.list off+64 :=
    congrArg (fun x => x+64) ptr
  refine ⟨rfl,fdok,data,rfl,rfl,rfl,source,len,?_,rfl,?_,?_,?_⟩
  · rw [len]
    change t8.mem.readSize .d (p.frame .receive .macosX86+32) = 32
    rw [← sp]
    exact lengthValue u.mem (u.regs.rsp+32)
  · rw [data];exact dataRoom g h.room
  · rw [source];exact sourceRoom g off
  · rw [len];exact lengthRoom g


theorem prepare_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (input : Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (h : Space .windows p s w past i off fd u)
    (hit : w.sockets[i]? = some fd) (k : Nat) :
    ∃ t, Segment (engine .windows p env) p.ret u (preparePlan p .windowsX86) t ∧
      Prepared .windows p s w past i off fd 114 .first (.recvfrom k off (ShellReceive.request .windows fd)) t := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .receive .windowsX86 := h.sp
  have cursor : u.regs.rbp+u.regs.rcx = plus p.list off := by
    rw [h.list,h.cursor]
    rfl
  have scratch : MemoryFrame (transient .windows p) u.mem
      (u.mem.writeSize .d (u.regs.rsp+80) 32) := by
    rw [sp]
    exact MemoryFrame.weaken (lengthWrite u.mem (lenPtr .windowsX86 p)) (lenSafe (os := .windows) g)
  have broad : Frame .windows p s.mem (u.mem.writeSize .d (u.regs.rsp+80) 32) :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken scratch (fun _ hit => .inl hit.1))
  let a := u.mem.writeSize .d (u.regs.rsp+80) 32
  let b := a.writeSize .q (u.regs.rsp+32) (u.regs.rsp+48)
  have first : MemoryFrame (transient .windows p) a b := by
    unfold b
    rw [sp]
    exact MemoryFrame.word _ _ _ (fun i hi => (homeSlot g (d := 32) (by decide) (by decide) (x := _)
      ⟨i,hi,rfl⟩).1)
  have middle : Frame .windows p s.mem b :=
    MemoryFrame.trans broad (MemoryFrame.weaken first (fun _ hit => .inl hit.1))
  have rest : MemoryFrame (transient .windows p) a (home a u.regs.rsp) ∧
      (home a u.regs.rsp).readSize .q (u.regs.rsp+32) = u.regs.rsp+48 ∧
      (home a u.regs.rsp).readSize .q (u.regs.rsp+40) = u.regs.rsp+80 ∧
      (home a u.regs.rsp).readSize .d (u.regs.rsp+80) = a.readSize .d (u.regs.rsp+80) := by
    rw [sp]; exact homeWrites g a
  let t1 := op4c8d740d00 u
  have pc0 : u.rip = plus p.entry 65 := h.pc
  have ev0 : observe u ⟨.lea .q .r14 {base := some .rbp, index := some .rcx}, 5⟩ = ⟨plus p.entry 65,5,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := opc744245020000000 t1
  have pc1 : t1.rip = plus p.entry 70 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.imm 32), 8⟩ = ⟨plus p.entry 70,8,Operand.data .receive .windowsX86 p (.frame .write 80 4)⟩ := by
    have base : t1.regs.rsp = p.frame .receive .windowsX86 := sp
    simp [base,plus,observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  let t3 := op4c89e9 t2
  have pc2 : t2.rip = plus p.entry 78 := by
    change t1.rip+8 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 78,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op498d5640 t3
  have pc3 : t3.rip = plus p.entry 81 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rdx {base := some .r14, disp := 64}, 4⟩ = ⟨plus p.entry 81,4,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op41b800080000 t4
  have pc4 : t4.rip = plus p.entry 85 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r8) (.imm 2048), 6⟩ = ⟨plus p.entry 85,6,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op4531c9 t5
  have pc5 : t5.rip = plus p.entry 91 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ = ⟨plus p.entry 91,3,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := op488d442430 t6
  have pc6 : t6.rip = plus p.entry 94 := by
    change t5.rip+3 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.lea .q .rax {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 94,5,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  let t8 := op4889442420 t7
  have pc7 : t7.rip = plus p.entry 99 := by
    change t6.rip+5 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ = ⟨plus p.entry 99,5,Operand.data .receive .windowsX86 p (.frame .write 32 8)⟩ := by
    have base : t7.regs.rsp = p.frame .receive .windowsX86 := sp
    simp [base,plus,observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  let t9 := op488d442450 t8
  have pc8 : t8.rip = plus p.entry 104 := by
    change t7.rip+5 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 ⟨.lea .q .rax {base := some .rsp, disp := 80}, 5⟩ = ⟨plus p.entry 104,5,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  let t10 := op4889442428 t9
  have pc9 : t9.rip = plus p.entry 109 := by
    change t8.rip+5 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have ev9 : observe t9 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩ = ⟨plus p.entry 109,5,Operand.data .receive .windowsX86 p (.frame .write 40 8)⟩ := by
    have base : t9.regs.rsp = p.frame .receive .windowsX86 := sp
    simp [base,plus,observe,pc9,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
  have loc : t10.rip = plus p.entry 114 := by
    change t9.rip+5 = _
    rw [pc9];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 65 5 .none,cpu .receive .windowsX86 p 70 8 (.frame .write 80 4),cpu .receive .windowsX86 p 78 3 .none,cpu .receive .windowsX86 p 81 4 .none,cpu .receive .windowsX86 p 85 6 .none,cpu .receive .windowsX86 p 91 3 .none,cpu .receive .windowsX86 p 94 5 .none,cpu .receive .windowsX86 p 99 5 (.frame .write 32 8),cpu .receive .windowsX86 p 104 5 .none,cpu .receive .windowsX86 p 109 5 (.frame .write 40 8)] t10 := by
    refine congrStep (bodyStep (t := u) e h.broad 65 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r14 {base := some .rbp, index := some .rcx}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c8d740d00_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 70 8 (by decide) (by decide) (by decide)
      ⟨.mov .d (.mem {base := some .rsp, disp := 80}) (.imm 32), 8⟩ (by rfl) pc1 h.live ?_) ev1
    rw [opc744245020000000_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad 78 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c89e9_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e broad 81 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .r14, disp := 64}, 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498d5640_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e broad 85 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.imm 2048), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41b800080000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e broad 91 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4531c9_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e broad 94 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rax {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op488d442430_eq t6 h.live]
    refine congrStep (bodyStep (t := t7) e broad 99 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by rfl) pc7 h.live ?_) ev7
    rw [op4889442420_eq t7 h.live]
    refine congrStep (bodyStep (t := t8) e middle 104 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rax {base := some .rsp, disp := 80}, 5⟩ (by rfl) pc8 h.live ?_) ev8
    rw [op488d442450_eq t8 h.live]
    refine congrStep (bodyStep (t := t9) e middle 109 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rax), 5⟩ (by rfl) pc9 h.live ?_) ev9
    rw [op4889442428_eq t9 h.live]
    exact .nil _
  obtain ⟨fr,stored,log⟩ := afterScratch (t := t10) g h.toLoopState (MemoryFrame.trans scratch rest.1)
  have ptr : t10.regs.r14 = plus p.list off := cursor
  refine ⟨t10,run,⟨⟨⟨fr,stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,loc,h.ctx,h.list,h.index,log⟩,
    hit,h.handle,ptr,h.room,?_⟩⟩
  have source : (preparedArgs .windows t10).source = (buffers .windowsX86 p off).input := by
    exact rest.2.1.trans (congrArg (fun x => x+48) sp)
  have len : (preparedArgs .windows t10).addrlen = lenPtr .windowsX86 p := by
    exact rest.2.2.1.trans (congrArg (fun x => x+80) sp)
  have data : (preparedArgs .windows t10).data = plus p.list off+64 :=
    congrArg (fun x => x+64) ptr
  refine ⟨rfl,h.handle,data,rfl,rfl,rfl,source,len,?_,rfl,?_,?_,?_⟩
  · rw [len]
    change t10.mem.readSize .d (p.frame .receive .windowsX86+80) = 32
    rw [← sp]
    exact rest.2.2.2.trans (lengthValue u.mem (u.regs.rsp+80))
  · rw [data];exact dataRoom g h.room
  · rw [source];exact sourceRoom g off
  · rw [len];exact lengthRoom g


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
