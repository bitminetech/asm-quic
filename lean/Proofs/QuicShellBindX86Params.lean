import Proofs.QuicShellBindX86Encode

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

open Quic.ShellSockaddr (nativeLength)
open Quic.ShellBind (Report)
variable {r : Report}

theorem addressReturn (g : Geometry .bind (profile os) p)
    (fr : MemoryFrame (returnCell os p) m z)
    (val : reads m.read (addr (profile os) p) (requestData os w.address)) :
    reads z.read (addr (profile os) p) (requestData os w.address) := by
  intro i hi
  refine (fr _ ?_).trans (val i hi)
  rw [requestSize] at hi
  have lt : i < 32 := by
    cases eq : w.address.family <;> rw [eq] at hi <;> simp [nativeLength] at hi <;> omega
  intro bad
  have below := (retBelow g bad).2
  have hit := (Bind.withinSelf (Nat.le_trans (Bind.outputRoom g).2 g.stackValid)
    (x := plus (addr (profile os) p) i) ⟨i,lt,rfl⟩).1
  change (encodeBuffers (profile os) p).output.toNat ≤ _ at hit
  rw [Bind.outputNat g] at hit
  omega

theorem args_attach_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (h : Encoded .linux p s w r fd u) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 261 5 (.frame .read 32 8),cpu .bind .linuxX86 p 266 3 .none,cpu .bind .linuxX86 p 269 4 .none,cpu .bind .linuxX86 p 273 5 .none] t ∧
      Positioned .linux p s t 278 r (some fd) ∧
      Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) (.provider (ShellBind.bind .linux fd w.address)) := by
  have g := e.geometry
  have sz := requestSize .linux w.address
  have sizes : (requestData .linux w.address).length = 16 ∨ (requestData .linux w.address).length = 28 := by
    rw [sz];cases w.address.family <;> decide
  have room : inside (p.stack .bind .linuxX86) (addr .linuxX86 p) (requestData .linux w.address).length := by
    have fit := Bind.outputRoom g
    exact ⟨fit.1,Nat.le_trans (Nat.add_le_add_left (by omega) _) fit.2⟩
  have sp : u.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have ptr : u.regs.rsp = addr .linuxX86 p := by
    rw [sp];change _ = _ + 0;simp
  have len : u.regs.rsp+32 = lenPtr .linuxX86 p := by rw [sp];rfl
  let t1 := op488b542420 u
  have pc0 : u.rip = plus p.entry 261 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ = ⟨plus p.entry 261,5,Operand.data .bind .linuxX86 p (.frame .read 32 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp,plus]
  let t2 := op4c89ef t1
  have pc1 : t1.rip = plus p.entry 266 := by
    change u.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 266,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d3424 t2
  have pc2 : t2.rip = plus p.entry 269 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 269,4,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opb831000000 t3
  have pc3 : t3.rip = plus p.entry 273 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .d (.reg .rax) (.imm 49), 5⟩ = ⟨plus p.entry 273,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.rip = plus p.entry 278 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 261 5 (.frame .read 32 8),cpu .bind .linuxX86 p 266 3 .none,cpu .bind .linuxX86 p 269 4 .none,cpu .bind .linuxX86 p 273 5 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 261 5 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op488b542420_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 266 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4c89ef_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 269 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d3424_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 273 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 49), 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [opb831000000_eq t3 h.live]
    exact .nil _
  refine ⟨t4,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,ptr,?_,sizes,?_,?_⟩
  · change u.mem.readSize .q (u.regs.rsp+32) =
      BitVec.ofNat 64 (requestData .linux w.address).length
    rw [len,sz];exact h.size
  · change inside _ (u.regs.rsp) _
    rw [ptr];exact room
  · change reads u.mem.read (u.regs.rsp) (requestData .linux w.address)
    rw [ptr];exact h.dest

theorem args_name_linux {l : Load .linuxX86} (e : Loaded .bind .linux l p s)
    (w : Input) (h : Positioned .linux p s u 296 r (some fd))
    (value : intAt u.mem (lenPtr .linuxX86 p) = 32) :
    ∃ t, Segment (engine .linux p env) p.ret u
        [cpu .bind .linuxX86 p 296 3 .none,cpu .bind .linuxX86 p 299 4 .none,cpu .bind .linuxX86 p 303 5 .none,cpu .bind .linuxX86 p 308 5 .none] t ∧
      Positioned .linux p s t 313 r (some fd) ∧
      Arguments .linuxX86 p .kernel (args .linux t) t.mem.read (t.mem.readSize .d) (.provider (.name fd w.address.family 32)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .linuxX86 := h.sp
  have ptr : u.regs.rsp = addr .linuxX86 p := by
    rw [sp];change _ = _ + 0;simp
  have len : u.regs.rsp+32 = lenPtr .linuxX86 p := by rw [sp];rfl
  let t1 := op4c89ef u
  have pc0 : u.rip = plus p.entry 296 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 296,3,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3424 t1
  have pc1 : t1.rip = plus p.entry 299 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 299,4,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d542420 t2
  have pc2 : t2.rip = plus p.entry 303 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 303,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  let t4 := opb833000000 t3
  have pc3 : t3.rip = plus p.entry 308 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .d (.reg .rax) (.imm 51), 5⟩ = ⟨plus p.entry 308,5,Operand.data .bind .linuxX86 p .none⟩ := by
    simp only [observe,pc3,Operand.data]
  have loc : t4.rip = plus p.entry 313 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p env) p.ret u [cpu .bind .linuxX86 p 296 3 .none,cpu .bind .linuxX86 p 299 4 .none,cpu .bind .linuxX86 p 303 5 .none,cpu .bind .linuxX86 p 308 5 .none] t4 := by
    refine congrStep (bodyStep (t := u) e h.broad 296 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 299 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 303 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d542420_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 308 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 51), 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [opb833000000_eq t3 h.live]
    exact .nil _
  refine ⟨t4,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  refine ⟨⟨rfl,rfl⟩,h.handle fd rfl,ptr,len,rfl,?_,?_,?_⟩
  · change intAt u.mem (u.regs.rsp+32) = 32
    rw [len];exact value
  · change inside _ (u.regs.rsp) _
    rw [ptr];exact Bind.outputRoom g
  · change inside _ (u.regs.rsp+32) _
    rw [len];exact g.room 32 4 (by decide) (by decide)


theorem args_attach_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (h : Encoded .macos p s w r fd u) (fit : fd.toNat < 2^31) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 359 4 (.frame .read 32 4),cpu .bind .macosX86 p 363 3 .none,cpu .bind .macosX86 p 366 4 .none] t ∧
      Positioned .macos p s t 370 r (some fd) ∧
      preArgs .macos p t (.api 2) (.provider (ShellBind.bind .macos fd w.address)) := by
  have g := e.geometry
  have sz := requestSize .macos w.address
  have sizes : (requestData .macos w.address).length = 16 ∨ (requestData .macos w.address).length = 28 := by
    rw [sz];cases w.address.family <;> decide
  have room : inside (p.stack .bind .macosX86) (addr .macosX86 p) (requestData .macos w.address).length := by
    have fit := Bind.outputRoom g
    exact ⟨fit.1,Nat.le_trans (Nat.add_le_add_left (by omega) _) fit.2⟩
  have sp : u.regs.rsp = p.frame .bind .macosX86 := h.sp
  have ptr : u.regs.rsp = addr .macosX86 p := by
    rw [sp];change _ = _ + 0;simp
  have len : u.regs.rsp+32 = lenPtr .macosX86 p := by rw [sp];rfl
  let t1 := op8b542420 u
  have pc0 : u.rip = plus p.entry 359 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 4⟩ = ⟨plus p.entry 359,4,Operand.data .bind .macosX86 p (.frame .read 32 4)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp,plus]
  let t2 := op4489ef t1
  have pc1 : t1.rip = plus p.entry 363 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 363,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d3424 t2
  have pc2 : t2.rip = plus p.entry 366 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 366,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 370 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 359 4 (.frame .read 32 4),cpu .bind .macosX86 p 363 3 .none,cpu .bind .macosX86 p 366 4 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 359 4 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op8b542420_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 363 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4489ef_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 366 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d3424_eq t2 h.live]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  intro m fr
  have handle : Value.trunc .d u.regs.r13 = fd := by
    rw [truncD,h.handle fd rfl]
    exact narrowHandle fit
  refine ⟨rfl,handle,ptr,?_,sizes,?_,?_⟩
  · change Value.trunc .d (u.mem.readSize .d (u.regs.rsp+32)) =
      BitVec.ofNat 64 (requestData .macos w.address).length
    rw [len,sz];exact h.size32
  · change inside _ (u.regs.rsp) _
    rw [ptr];exact room
  · change reads m.read (u.regs.rsp) (requestData .macos w.address)
    rw [ptr];exact addressReturn (w := w) (os := .macos) (m := u.mem) (z := m) (p := p) g fr h.dest

theorem args_name_macos {l : Load .macosX86} (e : Loaded .bind .macos l p s)
    (w : Input) (h : Positioned .macos p s u 387 r (some fd)) (fit : fd.toNat < 2^31)
    (value : intAt u.mem (lenPtr .macosX86 p) = 32) :
    ∃ t, Segment (engine .macos p env) p.ret u
        [cpu .bind .macosX86 p 387 3 .none,cpu .bind .macosX86 p 390 4 .none,cpu .bind .macosX86 p 394 5 .none] t ∧
      Positioned .macos p s t 399 r (some fd) ∧
      preArgs .macos p t (.api 3) (.provider (.name fd w.address.family 32)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .macosX86 := h.sp
  have ptr : u.regs.rsp = addr .macosX86 p := by
    rw [sp];change _ = _ + 0;simp
  have len : u.regs.rsp+32 = lenPtr .macosX86 p := by rw [sp];rfl
  let t1 := op4489ef u
  have pc0 : u.rip = plus p.entry 387 := h.here
  have ev0 : observe u ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ = ⟨plus p.entry 387,3,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d3424 t1
  have pc1 : t1.rip = plus p.entry 390 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rsi {base := some .rsp}, 4⟩ = ⟨plus p.entry 390,4,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op488d542420 t2
  have pc2 : t2.rip = plus p.entry 394 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 394,5,Operand.data .bind .macosX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 399 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p env) p.ret u [cpu .bind .macosX86 p 387 3 .none,cpu .bind .macosX86 p 390 4 .none,cpu .bind .macosX86 p 394 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 387 3 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4489ef_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 390 4 (by decide) (by decide) (by decide)
      ⟨.lea .q .rsi {base := some .rsp}, 4⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d3424_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 394 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d542420_eq t2 h.live]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  intro m fr
  have handle : Value.trunc .d u.regs.r13 = fd := by
    rw [truncD,h.handle fd rfl]
    exact narrowHandle fit
  refine ⟨rfl,handle,ptr,len,rfl,?_,?_,?_⟩
  · change intAt m (u.regs.rsp+32) = 32
    rw [len];exact (intReturn g fr 32 (by decide)).trans value
  · change inside _ (u.regs.rsp) _
    rw [ptr];exact Bind.outputRoom g
  · change inside _ (u.regs.rsp+32) _
    rw [len];exact g.room 32 4 (by decide) (by decide)


theorem args_attach_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (h : Encoded .windows p s w r fd u) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 344 3 .none,cpu .bind .windowsX86 p 347 5 .none,cpu .bind .windowsX86 p 352 5 (.frame .read 80 4)] t ∧
      Positioned .windows p s t 357 r (some fd) ∧
      preArgs .windows p t (.api 2) (.provider (ShellBind.bind .windows fd w.address)) := by
  have g := e.geometry
  have sz := requestSize .windows w.address
  have sizes : (requestData .windows w.address).length = 16 ∨ (requestData .windows w.address).length = 28 := by
    rw [sz];cases w.address.family <;> decide
  have room : inside (p.stack .bind .windowsX86) (addr .windowsX86 p) (requestData .windows w.address).length := by
    have fit := Bind.outputRoom g
    exact ⟨fit.1,Nat.le_trans (Nat.add_le_add_left (by omega) _) fit.2⟩
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have ptr : u.regs.rsp+48 = addr .windowsX86 p := by
    rw [sp];rfl
  have len : u.regs.rsp+80 = lenPtr .windowsX86 p := by rw [sp];rfl
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 344 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 344,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d542430 t1
  have pc1 : t1.rip = plus p.entry 347 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 347,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op448b442450 t2
  have pc2 : t2.rip = plus p.entry 352 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .d (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ = ⟨plus p.entry 352,5,Operand.data .bind .windowsX86 p (.frame .read 80 4)⟩ := by
    simp [observe,pc2,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,sp,plus,show t2.regs.rsp = p.frame .bind .windowsX86 from sp]
  have loc : t3.rip = plus p.entry 357 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 344 3 .none,cpu .bind .windowsX86 p 347 5 .none,cpu .bind .windowsX86 p 352 5 (.frame .read 80 4)] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 344 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 347 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d542430_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 352 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .r8) (.mem {base := some .rsp, disp := 80}), 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op448b442450_eq t2 h.live]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  intro m fr
  refine ⟨rfl,h.handle fd rfl,ptr,?_,sizes,?_,?_⟩
  · change Value.trunc .d (u.mem.readSize .d (u.regs.rsp+80)) =
      BitVec.ofNat 64 (requestData .windows w.address).length
    rw [len,sz];exact h.size32
  · change inside _ (u.regs.rsp+48) _
    rw [ptr];exact room
  · change reads m.read (u.regs.rsp+48) (requestData .windows w.address)
    rw [ptr];exact addressReturn (w := w) (os := .windows) (m := u.mem) (z := m) (p := p) g fr h.dest

theorem args_name_windows {l : Load .windowsX86} (e : Loaded .bind .windows l p s)
    (w : Input) (h : Positioned .windows p s u 374 r (some fd))
    (value : intAt u.mem (lenPtr .windowsX86 p) = 32) :
    ∃ t, Segment (engine .windows p env) p.ret u
        [cpu .bind .windowsX86 p 374 3 .none,cpu .bind .windowsX86 p 377 5 .none,cpu .bind .windowsX86 p 382 5 .none] t ∧
      Positioned .windows p s t 387 r (some fd) ∧
      preArgs .windows p t (.api 3) (.provider (.name fd w.address.family 32)) := by
  have g := e.geometry
  have sp : u.regs.rsp = p.frame .bind .windowsX86 := h.sp
  have ptr : u.regs.rsp+48 = addr .windowsX86 p := by
    rw [sp];rfl
  have len : u.regs.rsp+80 = lenPtr .windowsX86 p := by rw [sp];rfl
  let t1 := op4c89e9 u
  have pc0 : u.rip = plus p.entry 374 := h.here
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ = ⟨plus p.entry 374,3,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc0,Operand.data]
  let t2 := op488d542430 t1
  have pc1 : t1.rip = plus p.entry 377 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ = ⟨plus p.entry 377,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  let t3 := op4c8d442450 t2
  have pc2 : t2.rip = plus p.entry 382 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .r8 {base := some .rsp, disp := 80}, 5⟩ = ⟨plus p.entry 382,5,Operand.data .bind .windowsX86 p .none⟩ := by
    simp only [observe,pc2,Operand.data]
  have loc : t3.rip = plus p.entry 387 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p env) p.ret u [cpu .bind .windowsX86 p 374 3 .none,cpu .bind .windowsX86 p 377 5 .none,cpu .bind .windowsX86 p 382 5 .none] t3 := by
    refine congrStep (bodyStep (t := u) e h.broad 374 3 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c89e9_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 377 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdx {base := some .rsp, disp := 48}, 5⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op488d542430_eq t1 h.live]
    refine congrStep (bodyStep (t := t2) e h.broad 382 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .r8 {base := some .rsp, disp := 80}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op4c8d442450_eq t2 h.live]
    exact .nil _
  refine ⟨t3,run,⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,⟨h.ctx,h.input,h.output,h.handle,h.draft⟩,loc⟩,?_⟩
  intro m fr
  refine ⟨rfl,h.handle fd rfl,ptr,len,rfl,?_,?_,?_⟩
  · change intAt m (u.regs.rsp+80) = 32
    rw [len];exact (intReturn g fr 80 (by decide)).trans value
  · change inside _ (u.regs.rsp+48) _
    rw [ptr];exact Bind.outputRoom g
  · change inside _ (u.regs.rsp+80) _
    rw [len];exact g.room 80 4 (by decide) (by decide)


end Quic.ShellUDP.Bind.X86_64.BindProof
