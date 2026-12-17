import Proofs.QuicShellClockX86Kernel

namespace Quic.ShellTime.X86_64
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86

open ClockProof (engine model destination Ready)
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


open Quic.ShellClock (Bytes)

theorem askLinux {l : Load .linuxX86} (e : Loaded .clock .linux l p s)
    {now unix : Word} {xs : Bytes} (h : Filling .linux p s now unix xs u)
    (len : xs.length+n = 32) (pos : 0 < n) :
    ∃ t, Segment (engine .linux p) p.ret u (Clock.askPlan p .linuxX86) t ∧
      Active .linux p s t ∧ t.rip = plus p.entry 131 ∧
      Calling .linux p s t .kernel (.entropy (32-n) n) ∧
      destination .linux t .kernel = Clock.remaining p xs.length n ∧
      t.regs.rbp = BitVec.ofNat 64 xs.length ∧ t.mem = u.mem := by
  have g := e.geometry
  have initPC : u.rip = plus p.entry 105 := by
    simpa [loopPC] using h.pc
  have idx := h.index rfl
  have small : (u.regs.rbp).toNat < 32 := by rw [idx];simp;omega
  have pc0 : u.rip = plus p.entry 105 := initPC
  have ev0 : observe u ⟨.bin .cmp .q (.reg .rbp) (.imm 32), 4⟩ = ⟨plus p.entry 105,4,[]⟩ := by simp only [observe,pc0]
  let t1 := op4883fd20 u
  have next0 : t1.rip = plus p.entry 109 := by
    change u.rip+4 = _
    rw [pc0];simp [plus,BitVec.add_assoc]
  have pc1 : t1.rip = plus p.entry 109 := next0
  have ev1 : observe t1 ⟨.jcc .ae 32, 2⟩ = ⟨plus p.entry 109,2,[]⟩ := by simp only [observe,pc1]
  have test1 : (Cc.ae.eval t1.flags) = false := by
    change Cc.ae.eval (Flags.sub .q u.regs.rbp 32 u.flags) = false
    exact beforeLimit _ _ small
  let t2 : Cpu := {t1 with rip := plus p.entry 111}
  have take1 : op7320 t1 = t2 := by
    unfold op7320
    rw [test1,pc1]
    simp [plus,BitVec.add_assoc,t2]
  have next1 : t2.rip = plus p.entry 111 := rfl
  have pc2 : t2.rip = plus p.entry 111 := next1
  have ev2 : observe t2 ⟨.lea .q .rdi {base := some .rbx, index := some .rbp, disp := 16}, 5⟩ = ⟨plus p.entry 111,5,[]⟩ := by simp only [observe,pc2]
  let t3 := op488d7c2b10 t2
  have next2 : t3.rip = plus p.entry 116 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus,BitVec.add_assoc]
  have pc3 : t3.rip = plus p.entry 116 := next2
  have ev3 : observe t3 ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ = ⟨plus p.entry 116,5,[]⟩ := by simp only [observe,pc3]
  let t4 := opbe20000000 t3
  have next3 : t4.rip = plus p.entry 121 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus,BitVec.add_assoc]
  have pc4 : t4.rip = plus p.entry 121 := next3
  have ev4 : observe t4 ⟨.bin .sub .q (.reg .rsi) (.reg .rbp), 3⟩ = ⟨plus p.entry 121,3,[]⟩ := by simp only [observe,pc4]
  let t5 := op4829ee t4
  have next4 : t5.rip = plus p.entry 124 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus,BitVec.add_assoc]
  have pc5 : t5.rip = plus p.entry 124 := next4
  have ev5 : observe t5 ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ = ⟨plus p.entry 124,2,[]⟩ := by simp only [observe,pc5]
  let t6 := op31d2 t5
  have next5 : t6.rip = plus p.entry 126 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus,BitVec.add_assoc]
  have pc6 : t6.rip = plus p.entry 126 := next5
  have ev6 : observe t6 ⟨.mov .d (.reg .rax) (.imm 318), 5⟩ = ⟨plus p.entry 126,5,[]⟩ := by simp only [observe,pc6]
  let t7 := opb83e010000 t6
  have next6 : t7.rip = plus p.entry 131 := by
    change t6.rip+5 = _
    rw [pc6];simp [plus,BitVec.add_assoc]
  have run : Segment (engine .linux p) p.ret u (Clock.askPlan p .linuxX86) t7 := by
    refine congrStep (bodyStep (t := u) e h.broad 105 4 (by decide) (by decide) (by decide)
      ⟨.bin .cmp .q (.reg .rbp) (.imm 32), 4⟩ (by rfl) pc0 h.live ?_) ev0
    rw [op4883fd20_eq u h.live]
    refine congrStep (bodyStep (t := t1) e h.broad 109 2 (by decide) (by decide) (by decide)
      ⟨.jcc .ae 32, 2⟩ (by rfl) pc1 h.live ?_) ev1
    rw [op7320_eq t1 h.live,take1]
    refine congrStep (bodyStep (t := t2) e h.broad 111 5 (by decide) (by decide) (by decide)
      ⟨.lea .q .rdi {base := some .rbx, index := some .rbp, disp := 16}, 5⟩ (by rfl) pc2 h.live ?_) ev2
    rw [op488d7c2b10_eq t2 h.live]
    refine congrStep (bodyStep (t := t3) e h.broad 116 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ (by rfl) pc3 h.live ?_) ev3
    rw [opbe20000000_eq t3 h.live]
    refine congrStep (bodyStep (t := t4) e h.broad 121 3 (by decide) (by decide) (by decide)
      ⟨.bin .sub .q (.reg .rsi) (.reg .rbp), 3⟩ (by rfl) pc4 h.live ?_) ev4
    rw [op4829ee_eq t4 h.live]
    refine congrStep (bodyStep (t := t5) e h.broad 124 2 (by decide) (by decide) (by decide)
      ⟨.bin .xor .d (.reg .rdx) (.reg .rdx), 2⟩ (by rfl) pc5 h.live ?_) ev5
    rw [op31d2_eq t5 h.live]
    refine congrStep (bodyStep (t := t6) e h.broad 126 5 (by decide) (by decide) (by decide)
      ⟨.mov .d (.reg .rax) (.imm 318), 5⟩ (by rfl) pc6 h.live ?_) ev6
    rw [opb83e010000_eq t6 h.live]
    exact .nil _
  have active : Active .linux p s t7 := ⟨⟨h.broad,h.stored,h.live,h.sp,h.df,h.fs,h.gs,h.csr⟩,h.arg,fun ne => False.elim (ne rfl)⟩
  have addr : t7.regs.rdi = plus p.arg (16+xs.length) := by
    change u.regs.rbx + u.regs.rbp + 16 = _
    rw [h.arg,idx,plus,BitVec.ofNat_add]
    rw [BitVec.add_assoc,BitVec.add_comm _ 16];rfl
  have left : t7.regs.rsi = BitVec.ofNat 64 n := by
    change 32 - u.regs.rbp = _
    have eq : (32 : Word) = BitVec.ofNat 64 xs.length + BitVec.ofNat 64 n := by
      rw [← BitVec.ofNat_add,len] <;> rfl
    rw [idx,eq,BitVec.add_comm,BitVec.add_sub_cancel]
  have dst : destination .linux t7 .kernel = Clock.remaining p xs.length n := by
    change Region.mk t7.regs.rdi t7.regs.rsi.toNat = _
    rw [addr,left,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  have room := Clock.room g (Nat.le_of_eq len) pos
  have ready : Ready .linux p t7 .kernel (.entropy (32-n) n) := by
    rw [show 32-n = xs.length by omega]
    refine ⟨h.live,h.df,alignedFrame g,(show _ ∧ _ from ⟨?_,h.sp⟩),(fun he => False.elim (by cases he)),?_,?_,len,pos,rfl,rfl,addr,left,rfl⟩
    · change t7.rip+2 = plus p.entry 133
      rw [next6];simp [plus,BitVec.add_assoc]
    · rw [dst];exact room.1
    · rw [dst];exact fun x hx => e.canonicalData x (.inr (.inr (.inr (room.2 _ hx))))
  exact ⟨t7,run,active,next6,⟨by decide,ready,h.broad,h.stored,h.arg,
    h.fs,h.gs,h.csr⟩,dst,idx,rfl⟩

end Quic.ShellTime.X86_64
