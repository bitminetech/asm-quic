import Proofs.QuicShellWaitX86Convert



namespace Quic.ShellTime.X86_64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellWait (millis delay)

def Timed (os : OS) (p : Key) (us : Nat) (t : Cpu) : Prop :=
  match os with
  | .linux => Timeout p us t.mem
  | .macos | .windows => t.regs.r14 = BitVec.ofNat 64 (millis us)

def Prefix (os : OS) (p : Key) (w : Resources) (i : Nat) (m : Mem) :=
  ∀ j (lt : j < i) (hj : j < w.sockets.length),
    Wait.Row os (m.readSize .q) (fun v => (m.readSize .d v).setWidth 32)
      (plus (Wait.arrayBase (profile os) p) (Wait.stride os*j)) w.sockets[j]

structure Loop (os : OS) (p : Key) (s : Cpu) (w : Resources) (us i pos : Nat)
    (t : Cpu) : Prop extends Armed os p s w t where
  loc : t.rip = plus p.entry pos
  timed : Timed os p us t
  count : t.regs.r12 = BitVec.ofNat 64 w.sockets.length
  idx : t.regs.r13 = BitVec.ofNat 64 i
  rows : Prefix os p w i t.mem

theorem context (e : Loaded .wait os l p s) (h : Stable os p s u)
    (i : Nat) (bound : i+8 ≤ 176) :
    u.mem.readSize .q (plus p.arg i) = s.mem.readSize .q (plus p.arg i) := by
  have g := e.geometry
  have valid := inside_offset g.buffer (d := i) (w := 8) bound (by decide)
  have same := MemoryFrame.read64 h.broad (plus p.arg i)
    (fun j hj => g.apart _ (offset_in g.buffer valid hj))
  exact same

theorem count_linux {l : Load .linuxX86} (e : Loaded .wait .linux l p s)
    (input : Wait.Inputs (model .linux) p s w)
    (h : Armed .linux p s w u) (initPC : u.rip = plus p.entry 124)
    (us : Nat) (time : Timed .linux p us u) :
    ∃ t, Segment (engine .linux p) p.ret u (Wait.countPlan p .linuxX86) t ∧
      Loop .linux p s w us 0 131 t := by
  have same := context e h.toStable 8 (by decide)
  have seen : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.arg]
    exact same.trans (Option.some.inj input.count)
  let t1 := op4c8b6308 u
  have pc0 : u.rip = plus p.entry 124 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 124,4,Operand.data .wait .linuxX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.arg]
  let t2 := op4531ed t1
  have pc1 : t1.rip = plus p.entry 128 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ = ⟨plus p.entry 128,3,Operand.data .wait .linuxX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 131 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u [cpu .wait .linuxX86 p 124 4 (.buffer .read 8 8),cpu .wait .linuxX86 p 128 3 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 124 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c8b6308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 128 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4531ed_eq t1 h.live]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,time,seen,rfl,fun j lt => False.elim (Nat.not_lt_zero j lt)⟩⟩

theorem count_macos {l : Load .macosX86} (e : Loaded .wait .macos l p s)
    (input : Wait.Inputs (model .macos) p s w)
    (h : Armed .macos p s w u) (initPC : u.rip = plus p.entry 89)
    (us : Nat) (time : Timed .macos p us u) :
    ∃ t, Segment (engine .macos p) p.ret u (Wait.countPlan p .macosX86) t ∧
      Loop .macos p s w us 0 96 t := by
  have same := context e h.toStable 8 (by decide)
  have seen : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.arg]
    exact same.trans (Option.some.inj input.count)
  let t1 := op4c8b6308 u
  have pc0 : u.rip = plus p.entry 89 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 89,4,Operand.data .wait .macosX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.arg]
  let t2 := op4531ed t1
  have pc1 : t1.rip = plus p.entry 93 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ = ⟨plus p.entry 93,3,Operand.data .wait .macosX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 96 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .macos p) p.ret u [cpu .wait .macosX86 p 89 4 (.buffer .read 8 8),cpu .wait .macosX86 p 93 3 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 89 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c8b6308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 93 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4531ed_eq t1 h.live]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,time,seen,rfl,fun j lt => False.elim (Nat.not_lt_zero j lt)⟩⟩

theorem count_windows {l : Load .windowsX86} (e : Loaded .wait .windows l p s)
    (input : Wait.Inputs (model .windows) p s w)
    (h : Armed .windows p s w u) (initPC : u.rip = plus p.entry 76)
    (us : Nat) (time : Timed .windows p us u) :
    ∃ t, Segment (engine .windows p) p.ret u (Wait.countPlan p .windowsX86) t ∧
      Loop .windows p s w us 0 83 t := by
  have same := context e h.toStable 8 (by decide)
  have seen : u.mem.readSize .q (u.regs.rbx+8) = BitVec.ofNat 64 w.sockets.length := by
    rw [h.arg]
    exact same.trans (Option.some.inj input.count)
  let t1 := op4c8b6308 u
  have pc0 : u.rip = plus p.entry 76 := initPC
  have ev0 : observe u ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ = ⟨plus p.entry 76,4,Operand.data .wait .windowsX86 p (.buffer .read 8 8)⟩ := by
    simp [observe,pc0,Operand.data,Ea.addr,Ea.offset,Regs.get,Size.bytes,plus,h.arg]
  let t2 := op4531ed t1
  have pc1 : t1.rip = plus p.entry 80 := by
    change u.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ = ⟨plus p.entry 80,3,Operand.data .wait .windowsX86 p .none⟩ := by
    simp only [observe,pc1,Operand.data]
  have loc : t2.rip = plus p.entry 83 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .windows p) p.ret u [cpu .wait .windowsX86 p 76 4 (.buffer .read 8 8),cpu .wait .windowsX86 p 80 3 .none] t2 := by
    refine congrStep (bodyStep (t := u) e h.broad 76 4 (by decide) (by decide) (by decide)
      ⟨.mov .q (.reg .r12) (.mem {base := some .rbx, disp := 8}), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4c8b6308_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 80 3 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op4531ed_eq t1 h.live]
    exact .nil _
  exact ⟨t2,run,⟨⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,h.deadline⟩,loc,time,seen,rfl,fun j lt => False.elim (Nat.not_lt_zero j lt)⟩⟩

end Quic.ShellTime.X86_64.WaitProof
