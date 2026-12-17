import Proofs.QuicShellSendArguments
import Proofs.QuicShellSendX86Return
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

open Quic.ShellSockaddr (nativeLength)
open Quic.ShellSend (request)
variable {off next : Nat} {d : Packet} {fd : Word}

def preparedArgs (os : OS) (t : Cpu) :=
  if os = .windows then
    Send.Args.mk t.regs.rax t.regs.rcx t.regs.rdx t.regs.r8 t.regs.r9
      (t.mem.readSize .q (t.regs.rsp+32)) (t.mem.readSize .q (t.regs.rsp+40))
  else args os t

theorem lowFd (fd : Word) (small : fd.toNat < 2^31) : Value.trunc .d fd = fd := by
  apply BitVec.eq_of_toNat_eq
  change (fd &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  change fd.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem windowsHome (g : Geometry .send .windowsX86 p) (x : Address)
    (hit : ShellSockaddr.Within (p.frame .send .windowsX86+32) 8 x) :
    transient .windows p x ∧ ¬ ShellSockaddr.Within (p.frame .send .windowsX86+40) 8 x ∧
      ¬ ShellSockaddr.Within (p.frame .send .windowsX86+48) 32 x := by
  have room := g.room 32 8 (by decide) (by decide)
  have inStack := Send.withinRegion g.stackValid room hit
  have hi : x.toNat < (plus (p.frame .send .windowsX86) 32).toNat+8 :=
    (Send.withinSelf (Nat.le_trans room.2 g.stackValid) hit).2
  rw [Send.frameOffset g (by decide)] at hi
  refine ⟨⟨inStack,?_⟩,?_,?_⟩
  · change x.toNat < (p.frame .send .windowsX86).toNat+88
    omega
  · intro h
    have lo : (plus (p.frame .send .windowsX86) 40).toNat ≤ x.toNat :=
      (Send.withinSelf (Nat.le_trans (g.room 40 8 (by decide) (by decide)).2 g.stackValid) h).1
    rw [Send.frameOffset g (by decide)] at lo;omega
  · intro h
    have lo : (plus (p.frame .send .windowsX86) 48).toNat ≤ x.toNat :=
      (Send.withinSelf (Nat.le_trans (g.room 48 32 (by decide) (by decide)).2 g.stackValid) h).1
    rw [Send.frameOffset g (by decide)] at lo;omega


structure Prepared (os : OS) (p : Key) (s : Cpu) (w : Input) (next pos : Nat)
    (port : Port) (q : Query) (t : Cpu) : Prop extends LoopState os p s w next pos t where
  params : Send.Arguments (profile os) p port (preparedArgs os t) t.mem.read q

theorem prepare_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (h : Encoded .linux p s w off next fd d u) (small : d.payload.length < 2^31)
    (fits : off+64+d.payload.length ≤ p.extent)
    (pk : Send.PacketAt ((model .linux).reader s) (plus p.list off) d)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.payloadPlan p off .linuxX86) t ∧
      Prepared .linux p s w next 118 .kernel (.sendto off (request .linux fd d)) t := by
  have g := e.geometry
  have sp := h.sp
  have row := h.row
  have pos : u.rip = plus p.entry 87 := h.pc
  let t1 := op4c8b4c2420 u
  have pc0 : u.rip = plus p.entry 87 := pos
  have ev0 : observe u ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 32}), 5⟩ = ⟨plus p.entry 87,5,Operand.data .send .linuxX86 p (.frame .read 32 8)⟩ := by
    have base : u.regs.rsp = p.frame .send .linuxX86 := sp
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t2 := op4c89f7 t1
  have pc1 : t1.rip = plus p.entry 92 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩ = ⟨plus p.entry 92,3,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op498d7540 t2
  have pc2 : t2.rip = plus p.entry 95 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rsi {base := some .r13, disp := 64}, 4⟩ = ⟨plus p.entry 95,4,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op498b5538 t3
  have pc3 : t3.rip = plus p.entry 99 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 56}), 4⟩ = ⟨plus p.entry 99,4,Operand.data .send .linuxX86 p (.part (off+56) 8)⟩ := by
    have base : t3.regs.r13 = plus p.list off := row
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t5 := op41ba40000000 t4
  have pc4 : t4.rip = plus p.entry 103 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .r10) (.imm 64), 6⟩ = ⟨plus p.entry 103,6,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op4c8d0424 t5
  have pc5 : t5.rip = plus p.entry 109 := by
    change t4.rip+6 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.lea .q .r8 {base := some .rsp}, 4⟩ = ⟨plus p.entry 109,4,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  let t7 := opb82c000000 t6
  have pc6 : t6.rip = plus p.entry 113 := by
    change t5.rip+4 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.mov .d (.reg .rax) (.imm 44), 5⟩ = ⟨plus p.entry 113,5,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc6,Operand.data]
  have loc : t7.rip = plus p.entry 118 := by
    change t6.rip+5 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 87 5 (.frame .read 32 8),cpu .send .linuxX86 p 92 3 .none,cpu .send .linuxX86 p 95 4 .none,cpu .send .linuxX86 p 99 4 (.part (off+56) 8),cpu .send .linuxX86 p 103 6 .none,cpu .send .linuxX86 p 109 4 .none,cpu .send .linuxX86 p 113 5 .none] t7 := by
    refine congrStep (bodyStep (t := u) e h.broad 87 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r9) (.mem {base := some .rsp, disp := 32}), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c8b4c2420_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 92 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c89f7_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 95 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r13, disp := 64}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op498d7540_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 99 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 56}), 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498b5538_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 103 6 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r10) (.imm 64), 6⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op41ba40000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 109 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .r8 {base := some .rsp}, 4⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4c8d0424_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e h.broad 113 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 44), 5⟩ (by rfl) pc6 h.live ?_) ev6
    rw [opb82c000000_eq t6 h.live]
    exact .nil _
  have count : u.mem.readSize .q (u.regs.r13+56) = BitVec.ofNat 64 d.payload.length := by
    have eq := partWord g h.broad (d := off+56) (by omega)
    rw [← Send.plus_add] at eq
    rw [row]
    exact eq.trans (Option.some.inj pk.count)
  have stable : Stable .linux p s t7 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  refine ⟨t7,run,⟨⟨stable,loc,h.ctx,h.here,h.limit,h.aligned⟩,?_⟩⟩
  · refine Send.arguments g (preparedArgs .linux t7) _ small fits pk (partByte g stable.broad) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact h.dest
    · exact ⟨rfl,rfl⟩
    · exact h.descriptor
    · exact congrArg (fun x : Word => x+64) row
    · exact count
    · rfl
    · change u.regs.rsp = plus (p.frame .send .linuxX86) 0
      simpa [plus] using sp
    · change u.mem.readSize .q (u.regs.rsp+32) = _
      rw [sp];exact h.size


theorem prepare_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (h : Encoded .macos p s w off next fd d u) (small : d.payload.length < 2^31)
    (fits : off+64+d.payload.length ≤ p.extent)
    (pk : Send.PacketAt ((model .macos).reader s) (plus p.list off) d)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.payloadPlan p off .macosX86) t ∧
      Prepared .macos p s w next 112 .first (.sendto off (request .macos fd d)) t := by
  have g := e.geometry
  have sp := h.sp
  have row := h.row
  have pos : u.rip = plus p.entry 87 := h.pc
  have ok : fd.toNat < 2^31 := input.valid.2.2.1 fd (List.mem_of_getElem? hit)
  let t1 := op448b4c2420 u
  have pc0 : u.rip = plus p.entry 87 := pos
  have ev0 : observe u ⟨.mov .d (.reg .r9) (.mem {base := some .rsp, disp := 32}), 5⟩ = ⟨plus p.entry 87,5,Operand.data .send .macosX86 p (.frame .read 32 4)⟩ := by
    have base : u.regs.rsp = p.frame .send .macosX86 := sp
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t2 := op4489f7 t1
  have pc1 : t1.rip = plus p.entry 92 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rdi) (.reg .r14), 3⟩ = ⟨plus p.entry 92,3,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op498d7540 t2
  have pc2 : t2.rip = plus p.entry 95 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rsi {base := some .r13, disp := 64}, 4⟩ = ⟨plus p.entry 95,4,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op498b5538 t3
  have pc3 : t3.rip = plus p.entry 99 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 56}), 4⟩ = ⟨plus p.entry 99,4,Operand.data .send .macosX86 p (.part (off+56) 8)⟩ := by
    have base : t3.regs.r13 = plus p.list off := row
    simp [observe,pc3,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t5 := opb980000000 t4
  have pc4 : t4.rip = plus p.entry 103 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩ = ⟨plus p.entry 103,5,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  let t6 := op4c8d0424 t5
  have pc5 : t5.rip = plus p.entry 108 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.lea .q .r8 {base := some .rsp}, 4⟩ = ⟨plus p.entry 108,4,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 112 := by
    change t5.rip+4 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 87 5 (.frame .read 32 4),cpu .send .macosX86 p 92 3 .none,cpu .send .macosX86 p 95 4 .none,cpu .send .macosX86 p 99 4 (.part (off+56) 8),cpu .send .macosX86 p 103 5 .none,cpu .send .macosX86 p 108 4 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 87 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r9) (.mem {base := some .rsp, disp := 32}), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op448b4c2420_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 92 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r14), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4489f7_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 95 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .r13, disp := 64}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op498d7540_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 99 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdx) (.mem {base := some .r13, disp := 56}), 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498b5538_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 103 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rcx) (.imm 128), 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [opb980000000_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 108 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .r8 {base := some .rsp}, 4⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4c8d0424_eq t5 h.live]
    exact .nil _
  have count : u.mem.readSize .q (u.regs.r13+56) = BitVec.ofNat 64 d.payload.length := by
    have eq := partWord g h.broad (d := off+56) (by omega)
    rw [← Send.plus_add] at eq
    rw [row]
    exact eq.trans (Option.some.inj pk.count)
  have stable : Stable .macos p s t6 := ⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  refine ⟨t6,run,⟨⟨stable,loc,h.ctx,h.here,h.limit,h.aligned⟩,?_⟩⟩
  · refine Send.arguments g (preparedArgs .macos t6) _ small fits pk (partByte g stable.broad) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact h.dest
    · rfl
    · change Value.trunc .d u.regs.r14 = fd;rw [h.descriptor,lowFd fd ok]
    · exact congrArg (fun x : Word => x+64) row
    · exact count
    · rfl
    · change u.regs.rsp = plus (p.frame .send .macosX86) 0
      simpa [plus] using sp
    · change Value.trunc .d (u.mem.readSize .d (u.regs.rsp+32)) = _
      rw [sp];exact h.size32


theorem prepare_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (h : Encoded .windows p s w off next fd d u) (small : d.payload.length < 2^31)
    (fits : off+64+d.payload.length ≤ p.extent)
    (pk : Send.PacketAt ((model .windows).reader s) (plus p.list off) d)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.payloadPlan p off .windowsX86) t ∧
      Prepared .windows p s w next 112 .first (.sendto off (request .windows fd d)) t := by
  have g := e.geometry
  have sp := h.sp
  have row := h.row
  have pos : u.rip = plus p.entry 88 := h.pc
  let f := p.frame .send .windowsX86
  let m := u.mem.writeSize .q (f+32) (f+48)
  have wr : MemoryFrame (ShellSockaddr.Within (f+32) 8) u.mem m :=
    MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have narrow : MemoryFrame (transient .windows p) u.mem m :=
    MemoryFrame.weaken wr (fun x hx => (windowsHome g x hx).1)
  have wide : Frame .windows p s.mem m :=
    MemoryFrame.trans h.broad (MemoryFrame.weaken narrow (fun x hx => hx.1))
  have maddr : m.readSize .q (f+32) = f+48 := Quic.DerIntGet.X86_64.readWordWrite _ _ _
  have msize : m.readSize .q (f+40) = BitVec.ofNat 64 (nativeLength d.peer.family) :=
    (MemoryFrame.read64 wr _ (fun i hi touched => (windowsHome g _ touched).2.1 ⟨i,hi,rfl⟩)).trans h.size
  have destination : reads m.read (f+48) (request .windows fd d).destination := by
    intro i hi
    refine (wr _ ?_).trans (h.dest i hi)
    intro hit
    apply (windowsHome g _ hit).2.2
    refine ⟨i,?_,rfl⟩
    rw [Send.requestSize] at hi
    cases eq : d.peer.family <;> rw [eq] at hi <;> simp [nativeLength] at hi <;> omega
  let t1 := op488d442430 u
  have pc0 : u.rip = plus p.entry 88 := pos
  have ev0 : observe u ⟨.lea .q .rax {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 88,5,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4889442420 t1
  have pc1 : t1.rip = plus p.entry 93 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ = ⟨plus p.entry 93,5,Operand.data .send .windowsX86 p (.frame .write 32 8)⟩ := by
    have base : t1.regs.rsp = p.frame .send .windowsX86 := sp
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t3 := op4c89f1 t2
  have pc2 : t2.rip = plus p.entry 98 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ = ⟨plus p.entry 98,3,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op498d5540 t3
  have pc3 : t3.rip = plus p.entry 101 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rdx {base := some .r13, disp := 64}, 4⟩ = ⟨plus p.entry 101,4,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op4d8b4538 t4
  have pc4 : t4.rip = plus p.entry 105 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.reg .r8) (.mem {base := some .r13, disp := 56}), 4⟩ = ⟨plus p.entry 105,4,Operand.data .send .windowsX86 p (.part (off+56) 8)⟩ := by
    have base : t4.regs.r13 = plus p.list off := row
    simp [observe,pc4,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,base,plus,BitVec.ofNat_add,BitVec.add_assoc]
  let t6 := op4531c9 t5
  have pc5 : t5.rip = plus p.entry 109 := by
    change t4.rip+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ = ⟨plus p.entry 109,3,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc5,Operand.data]
  have loc : t6.rip = plus p.entry 112 := by
    change t5.rip+3 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have written : t2.mem = m := by
    change u.mem.writeSize .q (u.regs.rsp+32) (u.regs.rsp+48) = _
    rw [sp];rfl
  have broad2 : Frame .windows p s.mem t2.mem := by rw [written];exact wide
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 88 5 .none,cpu .send .windowsX86 p 93 5 (.frame .write 32 8),cpu .send .windowsX86 p 98 3 .none,cpu .send .windowsX86 p 101 4 .none,cpu .send .windowsX86 p 105 4 (.part (off+56) 8),cpu .send .windowsX86 p 109 3 .none] t6 := by
    refine congrStep (bodyStep (t := u) e h.broad 88 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rax {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488d442430_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 93 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4889442420_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e broad2 98 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c89f1_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e broad2 101 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .r13, disp := 64}, 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op498d5540_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e broad2 105 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r8) (.mem {base := some .r13, disp := 56}), 4⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op4d8b4538_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e broad2 109 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op4531c9_eq t5 h.live]
    exact .nil _
  have count : m.readSize .q (u.regs.r13+56) = BitVec.ofNat 64 d.payload.length := by
    have eq := partWord g wide (d := off+56) (by omega)
    rw [← Send.plus_add] at eq
    rw [row]
    exact eq.trans (Option.some.inj pk.count)
  have stable : Stable .windows p s t6 :=
    ⟨by change Frame .windows p s.mem t2.mem;exact broad2,
     by change Stored .windows p s t2.mem;rw [written];exact h.stored.extend g narrow,
     h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩
  have finalMem : t6.mem = m := written
  refine ⟨t6,run,⟨⟨stable,loc,h.ctx,h.here,h.limit,h.aligned⟩,?_⟩⟩
  · refine Send.arguments g (preparedArgs .windows t6) _ small fits pk (partByte g stable.broad) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [finalMem];exact destination
    · rfl
    · exact h.descriptor
    · exact congrArg (fun x : Word => x+64) row
    · change t2.mem.readSize .q (u.regs.r13+56) = _
      rw [written];exact count
    · rfl
    · change t6.mem.readSize .q (u.regs.rsp+32) = _
      rw [finalMem,sp];exact maddr
    · change t6.mem.readSize .q (u.regs.rsp+40) = _
      rw [finalMem,sp];exact msize

end Quic.ShellUDP.X86_64.SendProof
