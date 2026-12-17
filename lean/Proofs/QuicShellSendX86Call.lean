import Proofs.QuicShellSendX86Entry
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

variable {off next : Nat} {d : Packet} {fd : Word}

theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    arg + (Value.imulPair .q id 40).1 + 16 = plus arg (16+40*id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

theorem callWrite (g : Geometry .send (profile os) p)
    (m : Mem) (v : Word) :
    MemoryFrame (transient os p) m (m.writeSize .q (p.frame .send (profile os)-8) v) := by
  apply MemoryFrame.word
  intro j hj
  have stack : (profile os).stack = 8 := by cases os <;> rfl
  refine ⟨offset_in g.stackValid (g.callSlot stack) hj,?_⟩
  have low := g.low
  have fn := g.frame_nat
  have sub := sub_fit (p.frame .send (profile os)) (d := 8) (by omega)
  change (p.frame .send (profile os) - 8).toNat = _ at sub
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega


theorem call_linux {l : Load .linuxX86} (e : Loaded .send .linux l p s)
    (input : Send.Inputs (platform .linuxX86) ((model .linux).reader s) p w)
    (h : Found .linux p s w off next d.socket fd u)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .linux p) p.ret u (Send.encodePlan p d.socket.toNat .linuxX86) t ∧
      Entered .linux p s w off next fd t := by
  have g := e.geometry
  obtain ⟨small,word⟩ := Send.socketPosition (d := d) input hit
  let i := d.socket.toNat
  have addr : u.regs.rbx + (Value.imulPair .q u.regs.rax 40).1 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ small]
  have descriptor : u.mem.readSize .q (u.regs.rbx + (Value.imulPair .q u.regs.rax 40).1 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by unfold i;omega)).trans (Option.some.inj word)
  let t1 := op486bc028 u
  have pc0 : u.rip = plus p.entry 60 := h.pc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .rax) (some 40), 4⟩ = ⟨plus p.entry 60,4,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4c8b740310 t1
  have pc1 : t1.rip = plus p.entry 64 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 64,5,Operand.data .send .linuxX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    rw [show Scale.s1.toVal = 1#64 by rfl,BitVec.mul_one]
    exact addr
  let t3 := op498d7d18 t2
  have pc2 : t2.rip = plus p.entry 69 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩ = ⟨plus p.entry 69,4,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488d3424 t3
  have pc3 : t3.rip = plus p.entry 73 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 73,4,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op488d542420 t4
  have pc4 : t4.rip = plus p.entry 77 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 77,5,Operand.data .send .linuxX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 82 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .send .linuxX86 p 60 4 .none,cpu .send .linuxX86 p 64 5 (.buffer .read (16+40*i) 8),cpu .send .linuxX86 p 69 4 .none,cpu .send .linuxX86 p 73 4 .none,cpu .send .linuxX86 p 77 5 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 60 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .rax) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op486bc028_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 64 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c8b740310_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 69 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op498d7d18_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 73 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d3424_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 77 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op488d542420_eq t4 h.live]
    exact .nil _
  have atChild : t5.rip+5+(-727) = (image .send .linuxX86).adapter+p.slide := by
    have entry : p.entry = (image .send .linuxX86).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .send .linuxX86).entry+p.slide)+BitVec.ofNat 64 82+5+(-727) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : t5.rip+5 = plus p.entry (Send.adapterRet .linuxX86) := by
    change _ = plus p.entry 87
    rw [loc];simp [plus,BitVec.add_assoc]
  have sp : t5.regs.rsp = p.frame .send .linuxX86 := h.sp
  let v : Cpu := {t5 with
    regs := {t5.regs with rsp := p.frame .send .linuxX86-8},
    mem := u.mem.writeSize .q (p.frame .send .linuxX86-8) (plus p.entry (Send.adapterRet .linuxX86)),
    rip := (image .send .linuxX86).adapter+p.slide}
  have updated : ope829fdffff t5 = v := by
    unfold ope829fdffff v
    rw [atChild,cont,sp];rfl
  have canon : canonical (t5.rip+5+(-727)) = true := by
    rw [atChild]
    apply e.adapterCanonical
    exact Send.withinSelf e.child.code ⟨0,by decide,by simp; rfl⟩
  have written := callWrite g u.mem (plus p.entry (Send.adapterRet .linuxX86))
  have edge : Segment (engine .linux p) p.ret t5 [cpu .send .linuxX86 p 82 5 .pushReturn] v := by
    have ev : observe t5 ⟨.call (.rel (-727)), 5⟩ = ⟨plus p.entry 82,5,Operand.data .send .linuxX86 p .pushReturn⟩ := by
      simp [observe,loc,Operand.data,sp]
    refine congrStep (bodyStep (t := t5) e h.broad 82 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-727)), 5⟩ (by rfl) loc h.live ?_) ev
    rw [ope829fdffff_eq t5 h.live canon,updated]
    exact .nil _
  have wide : Frame .linux p s.mem v.mem :=
    MemoryFrame.trans h.broad (fun x away => written x (fun hit => away hit.1))
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g written,h.live,rfl,rfl,
    Quic.DerIntGet.X86_64.readWordWrite _ _ _,?_,h.ctx,h.here,h.limit,h.row,descriptor,
    h.aligned,h.startAligned,h.df,h.fs,h.gs,h.csr⟩⟩
  change ShellSockaddr.Buffers.mk (u.regs.r13+24) (u.regs.rsp) (u.regs.rsp+32) = _
  rw [h.row,h.sp]
  simp [Send.buffers,Send.addrOffset,Send.lenOffset,plus,profile,ShellSockaddr.X86_64.profile]

theorem call_macos {l : Load .macosX86} (e : Loaded .send .macos l p s)
    (input : Send.Inputs (platform .macosX86) ((model .macos).reader s) p w)
    (h : Found .macos p s w off next d.socket fd u)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .macos p) p.ret u (Send.encodePlan p d.socket.toNat .macosX86) t ∧
      Entered .macos p s w off next fd t := by
  have g := e.geometry
  obtain ⟨small,word⟩ := Send.socketPosition (d := d) input hit
  let i := d.socket.toNat
  have addr : u.regs.rbx + (Value.imulPair .q u.regs.rax 40).1 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ small]
  have descriptor : u.mem.readSize .q (u.regs.rbx + (Value.imulPair .q u.regs.rax 40).1 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by unfold i;omega)).trans (Option.some.inj word)
  let t1 := op486bc028 u
  have pc0 : u.rip = plus p.entry 60 := h.pc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .rax) (some 40), 4⟩ = ⟨plus p.entry 60,4,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4c8b740310 t1
  have pc1 : t1.rip = plus p.entry 64 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 64,5,Operand.data .send .macosX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    rw [show Scale.s1.toVal = 1#64 by rfl,BitVec.mul_one]
    exact addr
  let t3 := op498d7d18 t2
  have pc2 : t2.rip = plus p.entry 69 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩ = ⟨plus p.entry 69,4,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488d3424 t3
  have pc3 : t3.rip = plus p.entry 73 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 73,4,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op488d542420 t4
  have pc4 : t4.rip = plus p.entry 77 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 77,5,Operand.data .send .macosX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 82 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .send .macosX86 p 60 4 .none,cpu .send .macosX86 p 64 5 (.buffer .read (16+40*i) 8),cpu .send .macosX86 p 69 4 .none,cpu .send .macosX86 p 73 4 .none,cpu .send .macosX86 p 77 5 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 60 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .rax) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op486bc028_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 64 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c8b740310_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 69 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op498d7d18_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 73 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d3424_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 77 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op488d542420_eq t4 h.live]
    exact .nil _
  have atChild : t5.rip+5+(-807) = (image .send .macosX86).adapter+p.slide := by
    have entry : p.entry = (image .send .macosX86).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .send .macosX86).entry+p.slide)+BitVec.ofNat 64 82+5+(-807) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : t5.rip+5 = plus p.entry (Send.adapterRet .macosX86) := by
    change _ = plus p.entry 87
    rw [loc];simp [plus,BitVec.add_assoc]
  have sp : t5.regs.rsp = p.frame .send .macosX86 := h.sp
  let v : Cpu := {t5 with
    regs := {t5.regs with rsp := p.frame .send .macosX86-8},
    mem := u.mem.writeSize .q (p.frame .send .macosX86-8) (plus p.entry (Send.adapterRet .macosX86)),
    rip := (image .send .macosX86).adapter+p.slide}
  have updated : ope8d9fcffff t5 = v := by
    unfold ope8d9fcffff v
    rw [atChild,cont,sp];rfl
  have canon : canonical (t5.rip+5+(-807)) = true := by
    rw [atChild]
    apply e.adapterCanonical
    exact Send.withinSelf e.child.code ⟨0,by decide,by simp; rfl⟩
  have written := callWrite g u.mem (plus p.entry (Send.adapterRet .macosX86))
  have edge : Segment (engine .macos p) p.ret t5 [cpu .send .macosX86 p 82 5 .pushReturn] v := by
    have ev : observe t5 ⟨.call (.rel (-807)), 5⟩ = ⟨plus p.entry 82,5,Operand.data .send .macosX86 p .pushReturn⟩ := by
      simp [observe,loc,Operand.data,sp]
    refine congrStep (bodyStep (t := t5) e h.broad 82 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-807)), 5⟩ (by rfl) loc h.live ?_) ev
    rw [ope8d9fcffff_eq t5 h.live canon,updated]
    exact .nil _
  have wide : Frame .macos p s.mem v.mem :=
    MemoryFrame.trans h.broad (fun x away => written x (fun hit => away hit.1))
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g written,h.live,rfl,rfl,
    Quic.DerIntGet.X86_64.readWordWrite _ _ _,?_,h.ctx,h.here,h.limit,h.row,descriptor,
    h.aligned,h.startAligned,h.df,h.fs,h.gs,h.csr⟩⟩
  change ShellSockaddr.Buffers.mk (u.regs.r13+24) (u.regs.rsp) (u.regs.rsp+32) = _
  rw [h.row,h.sp]
  simp [Send.buffers,Send.addrOffset,Send.lenOffset,plus,profile,ShellSockaddr.X86_64.profile]

theorem call_windows {l : Load .windowsX86} (e : Loaded .send .windows l p s)
    (input : Send.Inputs (platform .windowsX86) ((model .windows).reader s) p w)
    (h : Found .windows p s w off next d.socket fd u)
    (hit : w.sockets[d.socket.toNat]? = some fd) :
    ∃ t, Segment (engine .windows p) p.ret u (Send.encodePlan p d.socket.toNat .windowsX86) t ∧
      Entered .windows p s w off next fd t := by
  have g := e.geometry
  obtain ⟨small,word⟩ := Send.socketPosition (d := d) input hit
  let i := d.socket.toNat
  have addr : u.regs.rbx + (Value.imulPair .q u.regs.rax 40).1 + 16 = plus p.arg (16+40*i) := by
    rw [h.ctx,h.index,indexAddr _ _ small]
  have descriptor : u.mem.readSize .q (u.regs.rbx + (Value.imulPair .q u.regs.rax 40).1 + 16) = fd := by
    rw [addr]
    exact (contextWord g h.broad (by unfold i;omega)).trans (Option.some.inj word)
  let t1 := op486bc028 u
  have pc0 : u.rip = plus p.entry 60 := h.pc
  have ev0 : observe u ⟨.imulr .q .rax (.reg .rax) (some 40), 4⟩ = ⟨plus p.entry 60,4,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op4c8b740310 t1
  have pc1 : t1.rip = plus p.entry 64 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ = ⟨plus p.entry 64,5,Operand.data .send .windowsX86 p (.buffer .read (16+40*i) 8)⟩ := by
    simp [observe,pc1,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes]
    rw [show Scale.s1.toVal = 1#64 by rfl,BitVec.mul_one]
    exact addr
  let t3 := op498d7d18 t2
  have pc2 : t2.rip = plus p.entry 69 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩ = ⟨plus p.entry 69,4,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := op488d742430 t3
  have pc3 : t3.rip = plus p.entry 73 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 73,5,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  let t5 := op488d542428 t4
  have pc4 : t4.rip = plus p.entry 78 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 78,5,Operand.data .send .windowsX86 p .none⟩ := by
    simp only [observe,pc4,Operand.data]
  have loc : t5.rip = plus p.entry 83 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .send .windowsX86 p 60 4 .none,cpu .send .windowsX86 p 64 5 (.buffer .read (16+40*i) 8),cpu .send .windowsX86 p 69 4 .none,cpu .send .windowsX86 p 73 5 .none,cpu .send .windowsX86 p 78 5 .none] t5 := by
    refine congrStep (bodyStep (t := u) e h.broad 60 4 (by decide) (by decide) (by decide)
      ⟨.imulr .q .rax (.reg .rax) (some 40), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op486bc028_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 64 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r14) (.mem {base := some .rbx, index := some .rax, disp := 16}), 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c8b740310_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 69 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .r13, disp := 24}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op498d7d18_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 73 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [op488d742430_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 78 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op488d542428_eq t4 h.live]
    exact .nil _
  have atChild : t5.rip+5+(-888) = (image .send .windowsX86).adapter+p.slide := by
    have entry : p.entry = (image .send .windowsX86).entry+p.slide := by
      rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide];rfl
    rw [loc,entry]
    change ((image .send .windowsX86).entry+p.slide)+BitVec.ofNat 64 83+5+(-888) = _
    rw [BitVec.add_comm _ p.slide]
    simp only [BitVec.add_assoc]
    rw [BitVec.add_comm _ p.slide]
    rfl
  have cont : t5.rip+5 = plus p.entry (Send.adapterRet .windowsX86) := by
    change _ = plus p.entry 88
    rw [loc];simp [plus,BitVec.add_assoc]
  have sp : t5.regs.rsp = p.frame .send .windowsX86 := h.sp
  let v : Cpu := {t5 with
    regs := {t5.regs with rsp := p.frame .send .windowsX86-8},
    mem := u.mem.writeSize .q (p.frame .send .windowsX86-8) (plus p.entry (Send.adapterRet .windowsX86)),
    rip := (image .send .windowsX86).adapter+p.slide}
  have updated : ope888fcffff t5 = v := by
    unfold ope888fcffff v
    rw [atChild,cont,sp];rfl
  have canon : canonical (t5.rip+5+(-888)) = true := by
    rw [atChild]
    apply e.adapterCanonical
    exact Send.withinSelf e.child.code ⟨0,by decide,by simp; rfl⟩
  have written := callWrite g u.mem (plus p.entry (Send.adapterRet .windowsX86))
  have edge : Segment (engine .windows p) p.ret t5 [cpu .send .windowsX86 p 83 5 .pushReturn] v := by
    have ev : observe t5 ⟨.call (.rel (-888)), 5⟩ = ⟨plus p.entry 83,5,Operand.data .send .windowsX86 p .pushReturn⟩ := by
      simp [observe,loc,Operand.data,sp]
    refine congrStep (bodyStep (t := t5) e h.broad 83 5 (by decide) (by decide) (by decide)
      ⟨.call (.rel (-888)), 5⟩ (by rfl) loc h.live ?_) ev
    rw [ope888fcffff_eq t5 h.live canon,updated]
    exact .nil _
  have wide : Frame .windows p s.mem v.mem :=
    MemoryFrame.trans h.broad (fun x away => written x (fun hit => away hit.1))
  refine ⟨v,run.append edge,⟨wide,h.stored.extend g written,h.live,rfl,rfl,
    Quic.DerIntGet.X86_64.readWordWrite _ _ _,?_,h.ctx,h.here,h.limit,h.row,descriptor,
    h.aligned,h.startAligned,h.df,h.fs,h.gs,h.csr⟩⟩
  change ShellSockaddr.Buffers.mk (u.regs.r13+24) (u.regs.rsp+48) (u.regs.rsp+40) = _
  rw [h.row,h.sp]
  rfl

end Quic.ShellUDP.X86_64.SendProof
