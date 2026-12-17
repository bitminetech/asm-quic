import Proofs.QuicShellReceiveX86Put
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

variable {d : Datagram}

theorem publish_linux {l : Load .linuxX86} (e : Loaded .receive .linux l p s)
    (h : Payload .linux p s w past i off fd d 120 u) :
    ∃ t, Segment (engine .linux p env) p.ret u (publishPlan p off .linuxX86) t ∧
      PreparedCall .linux p s w past i off fd d t := by
  have g := e.geometry
  have room := h.room
  have lo := h.log.minimum
  have res : succeeded .linux (u.regs.rax) d.payload.length ∧
      Delivered .linuxX86 p off d u.mem.read (familyWord .linux u.mem) := h.result
  have count : u.regs.rax = BitVec.ofNat 64 d.payload.length := by
    exact res.1
  have size : (u.regs.rax+71) &&& (-8#64) = BitVec.ofNat 64 d.size := by
    rw [count];exact rounded d
  let t1 := op49894638 u
  have pc0 : u.rip = plus p.entry 120 := h.pc
  let t2 := op4883c047 t1
  have pc1 : t1.rip = plus p.entry 124 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 := op4883e0f8 t2
  have pc2 : t2.rip = plus p.entry 128 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 := op498906 t3
  have pc3 : t3.rip = plus p.entry 132 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 := op49c7460801000000 t4
  have pc4 : t4.rip = plus p.entry 135 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 := op4d896610 t5
  have pc5 : t5.rip = plus p.entry 143 := by
    change t4.rip+8 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 := op48014510 t6
  have pc6 : t6.rip = plus p.entry 147 := by
    change t5.rip+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 := op498d7618 t7
  have pc7 : t7.rip = plus p.entry 151 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 := op488d3c24 t8
  have pc8 : t8.rip = plus p.entry 155 := by
    change t7.rip+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have base0 : u.regs.r14 = plus p.list off := h.ptr
  have mem0 : t1.mem = u.mem.writeSize .q (plus p.list (off+56)) (BitVec.ofNat 64 d.payload.length) := by
    change u.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 56) (u.regs.rax) = _
    rw [h.ptr,plus_add,count]
  obtain ⟨put0,fr0⟩ := writeEvent (os := .linux) (t := u) (u := t1) g (by omega) mem0
  have broad1 : Frame .linux p s.mem t1.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr0 (fun _ hit => .inr hit))
  have base3 : t3.regs.r14 = plus p.list off := h.ptr
  have mem1 : t4.mem = t1.mem.writeSize .q (plus p.list off) (BitVec.ofNat 64 d.size) := by
    change t1.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 0) ((u.regs.rax+71) &&& (-8#64)) = _
    rw [h.ptr,size];simp
  obtain ⟨put1,fr1⟩ := writeEvent (os := .linux) (t := t1) (u := t4) g (by omega) mem1
  have broad2 : Frame .linux p s.mem t4.mem :=
    MemoryFrame.trans broad1 (MemoryFrame.weaken fr1 (fun _ hit => .inr hit))
  have base4 : t4.regs.r14 = plus p.list off := h.ptr
  have mem2 : t5.mem = t4.mem.writeSize .q (plus p.list (off+8)) (1) := by
    change t4.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 8) (1) = _
    rw [h.ptr,plus_add]
  obtain ⟨put2,fr2⟩ := writeEvent (os := .linux) (t := t4) (u := t5) g (by omega) mem2
  have broad3 : Frame .linux p s.mem t5.mem :=
    MemoryFrame.trans broad2 (MemoryFrame.weaken fr2 (fun _ hit => .inr hit))
  have base5 : t5.regs.r14 = plus p.list off := h.ptr
  have mem3 : t6.mem = t5.mem.writeSize .q (plus p.list (off+16)) (BitVec.ofNat 64 i) := by
    change t5.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 16) (u.regs.r12) = _
    rw [h.ptr,plus_add,h.index]
  obtain ⟨put3,fr3⟩ := writeEvent (os := .linux) (t := t5) (u := t6) g (by omega) mem3
  have broad4 : Frame .linux p s.mem t6.mem :=
    MemoryFrame.trans broad3 (MemoryFrame.weaken fr3 (fun _ hit => .inr hit))
  have fields : Fields p i off d ((model .linux).reader u) ((model .linux).reader t1) ((model .linux).reader t4) ((model .linux).reader t5) ((model .linux).reader t6) :=
    ⟨put0,put1,put2,put3⟩
  have used : t6.mem.readSize .q (p.list+16) = BitVec.ofNat 64 (off-w.offset) :=
    Option.some.inj (fields.used h.log)
  have base6 : t6.regs.rbp = p.list := h.list
  have mem4 : t7.mem = t6.mem.writeSize .q (plus p.list 16) (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size) := by
    change t6.mem.writeSize .q (u.regs.rbp+BitVec.ofNat 64 16) (t6.mem.readSize .q (u.regs.rbp+16)+((u.regs.rax+71) &&& (-8#64))) = _
    rw [h.list,used,size];rfl
  obtain ⟨put4,fr4⟩ := writeEvent (os := .linux) (t := t6) (u := t7) g (by omega) mem4
  have broad5 : Frame .linux p s.mem t7.mem :=
    MemoryFrame.trans broad4 (MemoryFrame.weaken fr4 (fun _ hit => .inr hit))
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rax), 4⟩ = ⟨plus p.entry 120,4,Operand.data .receive .linuxX86 p (.store (off+56) 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base0]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rax) (.imm 71), 4⟩ = ⟨plus p.entry 124,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩ = ⟨plus p.entry 128,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩ = ⟨plus p.entry 132,3,Operand.data .receive .linuxX86 p (.store off 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base3]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1), 8⟩ = ⟨plus p.entry 135,8,Operand.data .receive .linuxX86 p (.store (off+8) 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base4]
  have ev5 : observe t5 ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12), 4⟩ = ⟨plus p.entry 143,4,Operand.data .receive .linuxX86 p (.store (off+16) 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base5]
  have ev6 : observe t6 ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩ = ⟨plus p.entry 147,4,Operand.data .receive .linuxX86 p .update⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base6]
  have ev7 : observe t7 ⟨.lea .q .rsi {base := some .r14, disp := 24}, 4⟩ = ⟨plus p.entry 151,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 155,4,Operand.data .receive .linuxX86 p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  have loc : t9.rip = plus p.entry 159 := by
    change t8.rip+4 = _
    rw [pc8];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .receive .linuxX86 p 120 4 (.store (off+56) 8),cpu .receive .linuxX86 p 124 4 .none,cpu .receive .linuxX86 p 128 4 .none,cpu .receive .linuxX86 p 132 3 (.store off 8),cpu .receive .linuxX86 p 135 8 (.store (off+8) 8),cpu .receive .linuxX86 p 143 4 (.store (off+16) 8),cpu .receive .linuxX86 p 147 4 .update,cpu .receive .linuxX86 p 151 4 .none,cpu .receive .linuxX86 p 155 4 .none] t9 := by
    refine congrStep (bodyStep (t := u) e h.broad 120 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rax), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49894638_eq u h.live]
    refine congrStep (bodyStep (t := t1) e broad1 124 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rax) (.imm 71), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4883c047_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad1 128 4 (by decide) (by decide) (by decide)
      ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4883e0f8_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e broad1 132 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498906_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e broad2 135 8 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1), 8⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op49c7460801000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e broad3 143 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12), 4⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4d896610_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e broad4 147 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op48014510_eq t6 h.live]
    refine congrStep (bodyStep (t := t7) e broad5 151 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 24}, 4⟩ (by rfl) pc7 h.live ?_) ev7
    rw [op498d7618_eq t7 h.live]
    refine congrStep (bodyStep (t := t8) e broad5 155 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc8 h.live ?_) ev8
    rw [op488d3c24_eq t8 h.live]
    exact .nil _
  have fr : MemoryFrame p.part.Contains u.mem t9.mem :=
    MemoryFrame.trans fr0 (MemoryFrame.trans fr1 (MemoryFrame.trans fr2 (MemoryFrame.trans fr3 fr4)))
  refine ⟨t9,run,prepareCall (os := .linux) g h fr
    ⟨broad5,Stored.event g h.stored fr,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩ loc h.ctx h.list h.index h.handle ?_ ?_
    (fields.update h.log room res.2.payload put4)⟩
  · change u.regs.rsp = _
    rw [h.sp];simp [buffers,addrOffset,profile,Quic.ShellAddress.X86_64.profile,plus]
  · change u.regs.r14+24 = _
    rw [h.ptr];rfl


theorem publish_macos {l : Load .macosX86} (e : Loaded .receive .macos l p s)
    (h : Payload .macos p s w past i off fd d 114 u) :
    ∃ t, Segment (engine .macos p env) p.ret u (publishPlan p off .macosX86) t ∧
      PreparedCall .macos p s w past i off fd d t := by
  have g := e.geometry
  have room := h.room
  have lo := h.log.minimum
  have res : succeeded .macos (u.regs.rax) d.payload.length ∧
      Delivered .macosX86 p off d u.mem.read (familyWord .macos u.mem) := h.result
  have count : u.regs.rax = BitVec.ofNat 64 d.payload.length := by
    exact res.1
  have size : (u.regs.rax+71) &&& (-8#64) = BitVec.ofNat 64 d.size := by
    rw [count];exact rounded d
  let t1 := op49894638 u
  have pc0 : u.rip = plus p.entry 114 := h.pc
  let t2 := op4883c047 t1
  have pc1 : t1.rip = plus p.entry 118 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 := op4883e0f8 t2
  have pc2 : t2.rip = plus p.entry 122 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 := op498906 t3
  have pc3 : t3.rip = plus p.entry 126 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 := op49c7460801000000 t4
  have pc4 : t4.rip = plus p.entry 129 := by
    change t3.rip+3 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 := op4d896610 t5
  have pc5 : t5.rip = plus p.entry 137 := by
    change t4.rip+8 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 := op48014510 t6
  have pc6 : t6.rip = plus p.entry 141 := by
    change t5.rip+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 := op498d7618 t7
  have pc7 : t7.rip = plus p.entry 145 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 := op488d3c24 t8
  have pc8 : t8.rip = plus p.entry 149 := by
    change t7.rip+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have base0 : u.regs.r14 = plus p.list off := h.ptr
  have mem0 : t1.mem = u.mem.writeSize .q (plus p.list (off+56)) (BitVec.ofNat 64 d.payload.length) := by
    change u.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 56) (u.regs.rax) = _
    rw [h.ptr,plus_add,count]
  obtain ⟨put0,fr0⟩ := writeEvent (os := .macos) (t := u) (u := t1) g (by omega) mem0
  have broad1 : Frame .macos p s.mem t1.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr0 (fun _ hit => .inr hit))
  have base3 : t3.regs.r14 = plus p.list off := h.ptr
  have mem1 : t4.mem = t1.mem.writeSize .q (plus p.list off) (BitVec.ofNat 64 d.size) := by
    change t1.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 0) ((u.regs.rax+71) &&& (-8#64)) = _
    rw [h.ptr,size];simp
  obtain ⟨put1,fr1⟩ := writeEvent (os := .macos) (t := t1) (u := t4) g (by omega) mem1
  have broad2 : Frame .macos p s.mem t4.mem :=
    MemoryFrame.trans broad1 (MemoryFrame.weaken fr1 (fun _ hit => .inr hit))
  have base4 : t4.regs.r14 = plus p.list off := h.ptr
  have mem2 : t5.mem = t4.mem.writeSize .q (plus p.list (off+8)) (1) := by
    change t4.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 8) (1) = _
    rw [h.ptr,plus_add]
  obtain ⟨put2,fr2⟩ := writeEvent (os := .macos) (t := t4) (u := t5) g (by omega) mem2
  have broad3 : Frame .macos p s.mem t5.mem :=
    MemoryFrame.trans broad2 (MemoryFrame.weaken fr2 (fun _ hit => .inr hit))
  have base5 : t5.regs.r14 = plus p.list off := h.ptr
  have mem3 : t6.mem = t5.mem.writeSize .q (plus p.list (off+16)) (BitVec.ofNat 64 i) := by
    change t5.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 16) (u.regs.r12) = _
    rw [h.ptr,plus_add,h.index]
  obtain ⟨put3,fr3⟩ := writeEvent (os := .macos) (t := t5) (u := t6) g (by omega) mem3
  have broad4 : Frame .macos p s.mem t6.mem :=
    MemoryFrame.trans broad3 (MemoryFrame.weaken fr3 (fun _ hit => .inr hit))
  have fields : Fields p i off d ((model .macos).reader u) ((model .macos).reader t1) ((model .macos).reader t4) ((model .macos).reader t5) ((model .macos).reader t6) :=
    ⟨put0,put1,put2,put3⟩
  have used : t6.mem.readSize .q (p.list+16) = BitVec.ofNat 64 (off-w.offset) :=
    Option.some.inj (fields.used h.log)
  have base6 : t6.regs.rbp = p.list := h.list
  have mem4 : t7.mem = t6.mem.writeSize .q (plus p.list 16) (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size) := by
    change t6.mem.writeSize .q (u.regs.rbp+BitVec.ofNat 64 16) (t6.mem.readSize .q (u.regs.rbp+16)+((u.regs.rax+71) &&& (-8#64))) = _
    rw [h.list,used,size];rfl
  obtain ⟨put4,fr4⟩ := writeEvent (os := .macos) (t := t6) (u := t7) g (by omega) mem4
  have broad5 : Frame .macos p s.mem t7.mem :=
    MemoryFrame.trans broad4 (MemoryFrame.weaken fr4 (fun _ hit => .inr hit))
  have ev0 : observe u ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rax), 4⟩ = ⟨plus p.entry 114,4,Operand.data .receive .macosX86 p (.store (off+56) 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base0]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rax) (.imm 71), 4⟩ = ⟨plus p.entry 118,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have ev2 : observe t2 ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩ = ⟨plus p.entry 122,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have ev3 : observe t3 ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩ = ⟨plus p.entry 126,3,Operand.data .receive .macosX86 p (.store off 8)⟩ := by
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base3]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1), 8⟩ = ⟨plus p.entry 129,8,Operand.data .receive .macosX86 p (.store (off+8) 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base4]
  have ev5 : observe t5 ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12), 4⟩ = ⟨plus p.entry 137,4,Operand.data .receive .macosX86 p (.store (off+16) 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base5]
  have ev6 : observe t6 ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩ = ⟨plus p.entry 141,4,Operand.data .receive .macosX86 p .update⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base6]
  have ev7 : observe t7 ⟨.lea .q .rsi {base := some .r14, disp := 24}, 4⟩ = ⟨plus p.entry 145,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc7,Operand.data]
  have ev8 : observe t8 ⟨.lea .q .rdi {base := some .rsp}, 4⟩ = ⟨plus p.entry 149,4,Operand.data .receive .macosX86 p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  have loc : t9.rip = plus p.entry 153 := by
    change t8.rip+4 = _
    rw [pc8];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .receive .macosX86 p 114 4 (.store (off+56) 8),cpu .receive .macosX86 p 118 4 .none,cpu .receive .macosX86 p 122 4 .none,cpu .receive .macosX86 p 126 3 (.store off 8),cpu .receive .macosX86 p 129 8 (.store (off+8) 8),cpu .receive .macosX86 p 137 4 (.store (off+16) 8),cpu .receive .macosX86 p 141 4 .update,cpu .receive .macosX86 p 145 4 .none,cpu .receive .macosX86 p 149 4 .none] t9 := by
    refine congrStep (bodyStep (t := u) e h.broad 114 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rax), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op49894638_eq u h.live]
    refine congrStep (bodyStep (t := t1) e broad1 118 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rax) (.imm 71), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4883c047_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad1 122 4 (by decide) (by decide) (by decide)
      ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4883e0f8_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e broad1 126 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498906_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e broad2 129 8 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1), 8⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op49c7460801000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e broad3 137 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12), 4⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4d896610_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e broad4 141 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op48014510_eq t6 h.live]
    refine congrStep (bodyStep (t := t7) e broad5 145 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 24}, 4⟩ (by rfl) pc7 h.live ?_) ev7
    rw [op498d7618_eq t7 h.live]
    refine congrStep (bodyStep (t := t8) e broad5 149 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp}, 4⟩ (by rfl) pc8 h.live ?_) ev8
    rw [op488d3c24_eq t8 h.live]
    exact .nil _
  have fr : MemoryFrame p.part.Contains u.mem t9.mem :=
    MemoryFrame.trans fr0 (MemoryFrame.trans fr1 (MemoryFrame.trans fr2 (MemoryFrame.trans fr3 fr4)))
  refine ⟨t9,run,prepareCall (os := .macos) g h fr
    ⟨broad5,Stored.event g h.stored fr,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩ loc h.ctx h.list h.index h.handle ?_ ?_
    (fields.update h.log room res.2.payload put4)⟩
  · change u.regs.rsp = _
    rw [h.sp];simp [buffers,addrOffset,profile,Quic.ShellAddress.X86_64.profile,plus]
  · change u.regs.r14+24 = _
    rw [h.ptr];rfl


theorem publish_windows {l : Load .windowsX86} (e : Loaded .receive .windows l p s)
    (h : Payload .windows p s w past i off fd d 124 u) :
    ∃ t, Segment (engine .windows p env) p.ret u (publishPlan p off .windowsX86) t ∧
      PreparedCall .windows p s w past i off fd d t := by
  have g := e.geometry
  have room := h.room
  have lo := h.log.minimum
  have res : succeeded .windows (u.regs.rax) d.payload.length ∧
      Delivered .windowsX86 p off d u.mem.read (familyWord .windows u.mem) := h.result
  have count : Value.trunc .d u.regs.rax = BitVec.ofNat 64 d.payload.length := by
    have low : (u.regs.rax).setWidth 32 = BitVec.ofNat 32 d.payload.length := res.1
    rw [truncD,low]
    have := d.fits
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth];omega
  have size : (Value.trunc .d u.regs.rax+71) &&& (-8#64) = BitVec.ofNat 64 d.size := by
    rw [count];exact rounded d
  let t1 := op89c0 u
  have pc0 : u.rip = plus p.entry 124 := h.pc
  let t2 := op49894638 t1
  have pc1 : t1.rip = plus p.entry 126 := by
    change u.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  let t3 := op4883c047 t2
  have pc2 : t2.rip = plus p.entry 130 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  let t4 := op4883e0f8 t3
  have pc3 : t3.rip = plus p.entry 134 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  let t5 := op498906 t4
  have pc4 : t4.rip = plus p.entry 138 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  let t6 := op49c7460801000000 t5
  have pc5 : t5.rip = plus p.entry 141 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  let t7 := op4d896610 t6
  have pc6 : t6.rip = plus p.entry 149 := by
    change t5.rip+8 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  let t8 := op48014510 t7
  have pc7 : t7.rip = plus p.entry 153 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  let t9 := op498d7618 t8
  have pc8 : t8.rip = plus p.entry 157 := by
    change t7.rip+4 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  let t10 := op488d7c2430 t9
  have pc9 : t9.rip = plus p.entry 161 := by
    change t8.rip+4 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have base1 : t1.regs.r14 = plus p.list off := h.ptr
  have mem0 : t2.mem = u.mem.writeSize .q (plus p.list (off+56)) (BitVec.ofNat 64 d.payload.length) := by
    change u.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 56) (Value.trunc .d u.regs.rax) = _
    rw [h.ptr,plus_add,count]
  obtain ⟨put0,fr0⟩ := writeEvent (os := .windows) (t := u) (u := t2) g (by omega) mem0
  have broad1 : Frame .windows p s.mem t2.mem :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken fr0 (fun _ hit => .inr hit))
  have base4 : t4.regs.r14 = plus p.list off := h.ptr
  have mem1 : t5.mem = t2.mem.writeSize .q (plus p.list off) (BitVec.ofNat 64 d.size) := by
    change t2.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 0) ((Value.trunc .d u.regs.rax+71) &&& (-8#64)) = _
    rw [h.ptr,size];simp
  obtain ⟨put1,fr1⟩ := writeEvent (os := .windows) (t := t2) (u := t5) g (by omega) mem1
  have broad2 : Frame .windows p s.mem t5.mem :=
    MemoryFrame.trans broad1 (MemoryFrame.weaken fr1 (fun _ hit => .inr hit))
  have base5 : t5.regs.r14 = plus p.list off := h.ptr
  have mem2 : t6.mem = t5.mem.writeSize .q (plus p.list (off+8)) (1) := by
    change t5.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 8) (1) = _
    rw [h.ptr,plus_add]
  obtain ⟨put2,fr2⟩ := writeEvent (os := .windows) (t := t5) (u := t6) g (by omega) mem2
  have broad3 : Frame .windows p s.mem t6.mem :=
    MemoryFrame.trans broad2 (MemoryFrame.weaken fr2 (fun _ hit => .inr hit))
  have base6 : t6.regs.r14 = plus p.list off := h.ptr
  have mem3 : t7.mem = t6.mem.writeSize .q (plus p.list (off+16)) (BitVec.ofNat 64 i) := by
    change t6.mem.writeSize .q (u.regs.r14+BitVec.ofNat 64 16) (u.regs.r12) = _
    rw [h.ptr,plus_add,h.index]
  obtain ⟨put3,fr3⟩ := writeEvent (os := .windows) (t := t6) (u := t7) g (by omega) mem3
  have broad4 : Frame .windows p s.mem t7.mem :=
    MemoryFrame.trans broad3 (MemoryFrame.weaken fr3 (fun _ hit => .inr hit))
  have fields : Fields p i off d ((model .windows).reader u) ((model .windows).reader t2) ((model .windows).reader t5) ((model .windows).reader t6) ((model .windows).reader t7) :=
    ⟨put0,put1,put2,put3⟩
  have used : t7.mem.readSize .q (p.list+16) = BitVec.ofNat 64 (off-w.offset) :=
    Option.some.inj (fields.used h.log)
  have base7 : t7.regs.rbp = p.list := h.list
  have mem4 : t8.mem = t7.mem.writeSize .q (plus p.list 16) (BitVec.ofNat 64 (off-w.offset)+BitVec.ofNat 64 d.size) := by
    change t7.mem.writeSize .q (u.regs.rbp+BitVec.ofNat 64 16) (t7.mem.readSize .q (u.regs.rbp+16)+((Value.trunc .d u.regs.rax+71) &&& (-8#64))) = _
    rw [h.list,used,size];rfl
  obtain ⟨put4,fr4⟩ := writeEvent (os := .windows) (t := t7) (u := t8) g (by omega) mem4
  have broad5 : Frame .windows p s.mem t8.mem :=
    MemoryFrame.trans broad4 (MemoryFrame.weaken fr4 (fun _ hit => .inr hit))
  have ev0 : observe u ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 124,2,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rax), 4⟩ = ⟨plus p.entry 126,4,Operand.data .receive .windowsX86 p (.store (off+56) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base1]
  have ev2 : observe t2 ⟨.bin .add .q (.reg .rax) (.imm 71), 4⟩ = ⟨plus p.entry 130,4,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have ev3 : observe t3 ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩ = ⟨plus p.entry 134,4,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩ = ⟨plus p.entry 138,3,Operand.data .receive .windowsX86 p (.store off 8)⟩ := by
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base4]
  have ev5 : observe t5 ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1), 8⟩ = ⟨plus p.entry 141,8,Operand.data .receive .windowsX86 p (.store (off+8) 8)⟩ := by
    simp [observe,pc5,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base5]
  have ev6 : observe t6 ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12), 4⟩ = ⟨plus p.entry 149,4,Operand.data .receive .windowsX86 p (.store (off+16) 8)⟩ := by
    simp [observe,pc6,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base6]
  have ev7 : observe t7 ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩ = ⟨plus p.entry 153,4,Operand.data .receive .windowsX86 p .update⟩ := by
    simp [observe,pc7,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,BitVec.ofNat_add,BitVec.add_assoc,base7]
  have ev8 : observe t8 ⟨.lea .q .rsi {base := some .r14, disp := 24}, 4⟩ = ⟨plus p.entry 157,4,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc8,Operand.data]
  have ev9 : observe t9 ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 161,5,Operand.data .receive .windowsX86 p .none⟩ := by
    simp only [observe,pc9,Operand.data]
  have loc : t10.rip = plus p.entry 166 := by
    change t9.rip+5 = _
    rw [pc9];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .receive .windowsX86 p 124 2 .none,cpu .receive .windowsX86 p 126 4 (.store (off+56) 8),cpu .receive .windowsX86 p 130 4 .none,cpu .receive .windowsX86 p 134 4 .none,cpu .receive .windowsX86 p 138 3 (.store off 8),cpu .receive .windowsX86 p 141 8 (.store (off+8) 8),cpu .receive .windowsX86 p 149 4 (.store (off+16) 8),cpu .receive .windowsX86 p 153 4 .update,cpu .receive .windowsX86 p 157 4 .none,cpu .receive .windowsX86 p 161 5 .none] t10 := by
    refine congrStep (bodyStep (t := u) e h.broad 124 2 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op89c0_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 126 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 56}) (.reg .rax), 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op49894638_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad1 130 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.reg .rax) (.imm 71), 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4883c047_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e broad1 134 4 (by decide) (by decide) (by decide)
      ⟨.bin .and .q (.reg .rax) (.imm (-8)), 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op4883e0f8_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e broad1 138 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14}) (.reg .rax), 3⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op498906_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e broad2 141 8 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 8}) (.imm 1), 8⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op49c7460801000000_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e broad3 149 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .r14, disp := 16}) (.reg .r12), 4⟩ (by rfl) pc6 h.live ?_) ev6
    rw [op4d896610_eq t6 h.live]
    refine congrStep (bodyStep (t := t7) e broad4 153 4 (by decide) (by decide) (by decide)
      ⟨.bin .add .q (.mem {base := some .rbp, disp := 16}) (.reg .rax), 4⟩ (by rfl) pc7 h.live ?_) ev7
    rw [op48014510_eq t7 h.live]
    refine congrStep (bodyStep (t := t8) e broad5 157 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r14, disp := 24}, 4⟩ (by rfl) pc8 h.live ?_) ev8
    rw [op498d7618_eq t8 h.live]
    refine congrStep (bodyStep (t := t9) e broad5 161 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc9 h.live ?_) ev9
    rw [op488d7c2430_eq t9 h.live]
    exact .nil _
  have fr : MemoryFrame p.part.Contains u.mem t10.mem :=
    MemoryFrame.trans fr0 (MemoryFrame.trans fr1 (MemoryFrame.trans fr2 (MemoryFrame.trans fr3 fr4)))
  refine ⟨t10,run,prepareCall (os := .windows) g h fr
    ⟨broad5,Stored.event g h.stored fr,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩ loc h.ctx h.list h.index h.handle ?_ ?_
    (fields.update h.log room res.2.payload put4)⟩
  · change u.regs.rsp+48 = _
    rw [h.sp];rfl
  · change u.regs.r14+24 = _
    rw [h.ptr];rfl


end Quic.ShellUDP.Receive.X86_64.ReceiveProof
