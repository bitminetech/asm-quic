import Proofs.QuicShellCloseX86Decode
import Proofs.QuicShellCloseX86Syscall

namespace Quic.ShellClose.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 730000
set_option maxRecDepth 26000
set_option linter.unusedSimpArgs false

theorem prepare_macos {l : Load .macosX86} (e : Loaded .macos l p s)
    (h : Active .macos p s n i k u)
    (start : u.rip = plus p.entry 28)
    (hi : i < 4) {fd : Word} (input : u.mem.readSize .q (p.slot i) = fd)
    (valid : fd.toNat < 2^31) :
    ∃ t, Segment (engine .macos p) p.ret u
      [cpu .macosX86 p i 28 3 (.slot .read 0 8),
       cpu .macosX86 p i 31 5 .pushReturn,
       bridge p ((image .macosX86).imports[0]!) 0 6 true] t ∧
      Calling .macos p u t (.close fd) none := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x10001ea8a,[0xff,0x25,0xc8,0x75,0x00,0x00],0x100026058⟩
  have mem : b ∈ (image (profile .macos)).imports := .head _
  have destEq : plus p.entry 31+5+41174 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x100014990#64+l.slide)+31+5+41174 = 0x10001ea8a#64+l.slide
    bv_omega
  let t1 := op488b3b u
  have pc0 : u.rip = plus p.entry 28 := start
  have ev0 : observe u ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩ = ⟨plus p.entry 28,3,Operand.data .macosX86 p i (.slot .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Size.bytes,Regs.get] <;> exact h.cursor
  let t2 := ope8d6a00000 t1
  have pc1 : t1.rip = plus p.entry 31 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.call (.rel 41174), 5⟩ = ⟨plus p.entry 31,5,Operand.data .macosX86 p i .pushReturn⟩ := by
    simp only [observe,pc1,Operand.data]
    rw [show t1.regs.rsp = p.frame (profile .macos) from h.sp] <;> rfl
  have destPC : t2.rip = b.thunk+p.slide := by
    change t1.rip+5+41174 = _
    rw [pc1];exact destEq
  have canCall : canonical (t1.rip+5+41174) = true := by
    rw [pc1,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : t1.regs.rsp = p.frame (profile .macos) := h.sp
  have scratch : MemoryFrame (area .macos p) u.mem t2.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .macos p s.mem t2.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t2.mem.readSize .q (p.frame (profile .macos)-8) = plus p.entry 36 := by
    change (u.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc1];simp [plus,BitVec.add_assoc]
  have slotAddr : t2.rip+6+30152 = b.slot+p.slide := by
    rw [destPC]
    change 0x10001ea8a#64+p.slide+6+30152 = 0x100026058#64+p.slide
    bv_omega
  have value : t2.mem.readSize .q (t2.rip+6+30152) = p.closeAPI := by
    rw [slotAddr]
    exact e.slotValue (t := t2) bridgeFrame 0 (by decide)
  have canJump : canonical (t2.mem.readSize .q (t2.rip+6+30152)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t3 := opff25c8750000 t2
  have api : t3.rip = p.closeAPI := value
  have veneer : observe t2 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30152})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have arg : t3.regs.rdi = fd := by
    change u.mem.readSize .q (u.regs.rbx) = _
    rw [h.cursor];exact input
  have gate : advance (profile .macos) p t3 = some (.native none (.close fd)) := by
    rw [← arg]
    exact closeGate (os := .macos) (by decide) h.live api
  have localPC : t3.rip ≠ p.ret := api.symm ▸ (g.external (by decide)).2
  refine ⟨t3,?_,?_⟩
  rotate_left
  · have sp : t3.regs.rsp = p.frame (profile .macos)-8 :=
      congrArg (fun x : Word => x-8) tos
    exact ⟨localPC,gate,⟨h.live,h.df,alignedFrame g,⟨sp,resume⟩,
      (fun h => by cases h),⟨arg,valid⟩⟩,scratch,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e broad 28 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rbx}), 3⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op488b3b_eq u h.live]
  refine congrStep (bodyStep (t := t1) e broad 31 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 41174), 5⟩ (by rfl) pc1 h.live ?_) ev1
  rw [ope8d6a00000_eq t1 h.live canCall]
  refine congrStep (bridgeStep (t := t2) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30152})), 6⟩ decode_ff25c8750000 destPC h.live ?_) veneer
  rw [opff25c8750000_eq t2 h.live canJump]
  exact .nil _

theorem prepare_windows {l : Load .windowsX86} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (start : u.rip = plus p.entry 28)
    (hi : i < 4) {fd : Word} (input : u.mem.readSize .q (p.slot i) = fd)
    (valid : fd ≠ -1) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .windowsX86 p i 28 3 (.slot .read 0 8),
       cpu .windowsX86 p i 31 5 .pushReturn,
       bridge p ((image .windowsX86).imports[0]!) 0 6 true] t ∧
      Calling .windows p u t (.close fd) none := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x140020680,[0xff,0x25,0x2a,0x15,0x00,0x00],0x140021bb0⟩
  have mem : b ∈ (image (profile .windows)).imports := .head _
  have destEq : plus p.entry 31+5+2828 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001fb50#64+l.slide)+31+5+2828 = 0x140020680#64+l.slide
    bv_omega
  let t1 := op488b0b u
  have pc0 : u.rip = plus p.entry 28 := start
  have ev0 : observe u ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩ = ⟨plus p.entry 28,3,Operand.data .windowsX86 p i (.slot .read 0 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Size.bytes,Regs.get] <;> exact h.cursor
  let t2 := ope80c0b0000 t1
  have pc1 : t1.rip = plus p.entry 31 := by
    change u.rip+3 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.call (.rel 2828), 5⟩ = ⟨plus p.entry 31,5,Operand.data .windowsX86 p i .pushReturn⟩ := by
    simp only [observe,pc1,Operand.data]
    rw [show t1.regs.rsp = p.frame (profile .windows) from h.sp] <;> rfl
  have destPC : t2.rip = b.thunk+p.slide := by
    change t1.rip+5+2828 = _
    rw [pc1];exact destEq
  have canCall : canonical (t1.rip+5+2828) = true := by
    rw [pc1,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : t1.regs.rsp = p.frame (profile .windows) := h.sp
  have scratch : MemoryFrame (area .windows p) u.mem t2.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .windows p s.mem t2.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t2.mem.readSize .q (p.frame (profile .windows)-8) = plus p.entry 36 := by
    change (u.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc1];simp [plus,BitVec.add_assoc]
  have slotAddr : t2.rip+6+5418 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020680#64+p.slide+6+5418 = 0x140021bb0#64+p.slide
    bv_omega
  have value : t2.mem.readSize .q (t2.rip+6+5418) = p.closeAPI := by
    rw [slotAddr]
    exact e.slotValue (t := t2) bridgeFrame 0 (by decide)
  have canJump : canonical (t2.mem.readSize .q (t2.rip+6+5418)) = true := by
    rw [value];exact (e.slots 0 (by decide)).2
  let t3 := opff252a150000 t2
  have api : t3.rip = p.closeAPI := value
  have veneer : observe t2 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have arg : t3.regs.rcx = fd := by
    change u.mem.readSize .q (u.regs.rbx) = _
    rw [h.cursor];exact input
  have gate : advance (profile .windows) p t3 = some (.native none (.close fd)) := by
    rw [← arg]
    exact closeGate (os := .windows) (by decide) h.live api
  have localPC : t3.rip ≠ p.ret := api.symm ▸ (g.external (by decide)).2
  refine ⟨t3,?_,?_⟩
  rotate_left
  · have sp : t3.regs.rsp = p.frame (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    exact ⟨localPC,gate,⟨h.live,h.df,alignedFrame g,⟨sp,resume⟩,
      (fun _ => by simpa [plus] using g.room 0 32 (by decide) (by decide)),⟨arg,valid⟩⟩,scratch,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e broad 28 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx}), 3⟩ (by rfl) pc0 h.live ?_) ev0
  rw [op488b0b_eq u h.live]
  refine congrStep (bodyStep (t := t1) e broad 31 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 2828), 5⟩ (by rfl) pc1 h.live ?_) ev1
  rw [ope80c0b0000_eq t1 h.live canCall]
  refine congrStep (bridgeStep (t := t2) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5418})), 6⟩ decode_ff252a150000 destPC h.live ?_) veneer
  rw [opff252a150000_eq t2 h.live canJump]
  exact .nil _

theorem prepare_windows_cleanup {l : Load .windowsX86} (e : Loaded .windows l p s)
    (h : Active .windows p s n i k u)
    (start : u.rip = plus p.entry 39) :
    ∃ t, Segment (engine .windows p) p.ret u
      [cpu .windowsX86 p i 39 5 .pushReturn,
       bridge p ((image .windowsX86).imports[1]!) 0 6 true] t ∧
      Calling .windows p u t .cleanup none := by
  have g := e.geometry
  have broad := h.broad
  let b : Stub := ⟨0x140020690,[0xff,0x25,0xf2,0x14,0x00,0x00],0x140021b88⟩
  have mem : b ∈ (image (profile .windows)).imports := .tail _ (.head _)
  have destEq : plus p.entry 39+5+2836 = b.thunk+p.slide := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.slide]
    change (0x14001fb50#64+l.slide)+39+5+2836 = 0x140020690#64+l.slide
    bv_omega
  let t1 := ope8140b0000 u
  have pc0 : u.rip = plus p.entry 39 := start
  have ev0 : observe u ⟨.call (.rel 2836), 5⟩ = ⟨plus p.entry 39,5,Operand.data .windowsX86 p i .pushReturn⟩ := by
    simp only [observe,pc0,Operand.data]
    rw [show u.regs.rsp = p.frame (profile .windows) from h.sp] <;> rfl
  have destPC : t1.rip = b.thunk+p.slide := by
    change u.rip+5+2836 = _
    rw [pc0];exact destEq
  have canCall : canonical (u.rip+5+2836) = true := by
    rw [pc0,destEq]
    apply e.canonicalCode
    exact .inr ⟨b,mem,⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < b.code.length by change 0 < 6; decide)⟩⟩
  have tos : u.regs.rsp = p.frame (profile .windows) := h.sp
  have scratch : MemoryFrame (area .windows p) u.mem t1.mem := by
    change MemoryFrame _ _ (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5))
    rw [tos];exact callWrite g (by decide) _ _
  have bridgeFrame : Frame .windows p s.mem t1.mem :=
    MemoryFrame.trans broad (MemoryFrame.weaken scratch (fun _ hx => .inl hx.2.1))
  have resume : t1.mem.readSize .q (p.frame (profile .windows)-8) = plus p.entry 44 := by
    change (u.mem.writeSize .q (u.regs.rsp-8) (u.rip+5)).readSize .q _ = _
    rw [tos,Quic.DerIntGet.X86_64.readWordWrite,pc0];simp [plus,BitVec.add_assoc]
  have slotAddr : t1.rip+6+5362 = b.slot+p.slide := by
    rw [destPC]
    change 0x140020690#64+p.slide+6+5362 = 0x140021b88#64+p.slide
    bv_omega
  have value : t1.mem.readSize .q (t1.rip+6+5362) = p.cleanupAPI := by
    rw [slotAddr]
    exact e.slotValue (t := t1) bridgeFrame 1 (by decide)
  have canJump : canonical (t1.mem.readSize .q (t1.rip+6+5362)) = true := by
    rw [value];exact (e.slots 1 (by decide)).2
  let t2 := opff25f2140000 t1
  have api : t2.rip = p.cleanupAPI := value
  have veneer : observe t1 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩ =
      ⟨plus (b.thunk+p.slide) 0,6,[(.read,b.slot+p.slide,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus]
    exact ⟨destPC,slotAddr⟩
  have splitAPI := g.second (by decide)
  have gate := cleanupGate (s := t2) h.live splitAPI.2.2 api
  have localPC : t2.rip ≠ p.ret := api.symm ▸ splitAPI.2.1
  refine ⟨t2,?_,?_⟩
  rotate_left
  · have sp : t2.regs.rsp = p.frame (profile .windows)-8 :=
      congrArg (fun x : Word => x-8) tos
    exact ⟨localPC,gate,⟨h.live,h.df,alignedFrame g,⟨sp,resume⟩,
      (fun _ => by simpa [plus] using g.room 0 32 (by decide) (by decide)),rfl⟩,scratch,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  refine congrStep (bodyStep (t := u) e broad 39 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 2836), 5⟩ (by rfl) pc0 h.live ?_) ev0
  rw [ope8140b0000_eq u h.live canCall]
  refine congrStep (bridgeStep (t := t1) e bridgeFrame b mem rfl
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5362})), 6⟩ decode_ff25f2140000 destPC h.live ?_) veneer
  rw [opff25f2140000_eq t1 h.live canJump]
  exact .nil _


end Quic.ShellClose.X86_64
