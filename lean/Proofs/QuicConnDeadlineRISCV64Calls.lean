import Proofs.QuicConnDeadlineData
import Proofs.QuicConnDeadlineRISCV64Issue
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


open Sail.ConcurrencyInterfaceV1.PreSail

theorem timers {pc prior : Address} (k : Flow c s pc prior) :
    c.g.d.t = c.g.d.project (fun a => mappedBytes (mapping c.g s) a 8) := by
  apply projection _ _ _ c.grants.timers _ c.grants.loans
  intro r mem a fit
  apply Lookup.RVBody.viewEq
  intro i hi
  have hr : r ∈ c.g.d.connection :: c.g.d.header :: c.g.d.texts := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    exact mem.imp_right Or.inl
  have eq := k.mem.footprint _ (c.grants.code _ hr _ (fit.sub (member fit.1 (i := i) hi)))
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) eq.symm

theorem call0 {prior : Address} (k : Flow c s (c.g.d.entry+26) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 0 ++ c.g.d.events .linuxRV 0 c.g.d.t.now prior) t ∧
      Back c t (c.g.d.entry+36) (WakeAt.deadline c.g.d.t.now prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 0) 8 = c.g.d.t.now :=
    congrArg Timers.now (timers k).symm
  have rd0 : (rX_bits (.Regidx 18)).run (phase c s 30) =
      .ok c.g.d.node (phase c s 30) := by
    have got : (phase c s 30).regs.get? .x18 = some c.g.d.node :=
      (read_put_other _ _ _ _ (by decide)).trans k.node
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 26) (idx := 11) (fall := 30)
    (op := .ITYPE (208,.Regidx 18,.Regidx 10,.ADDI))
    (.Regidx 18) 208 c.g.d.node (c.g.d.candidate .linuxRV 0)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 30 .x10 (c.g.d.candidate .linuxRV 0)
  have k0 := keepA0 k h0
  have ptr : s0.regs.get? .x10 = some (c.g.d.candidate .linuxRV 0) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 0 12 30 (-62864)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 32 (-62864) (by decide +kernel))
    (by change c.g.d.entry + 36 = c.g.d.entry + 32 + 4;rw [BitVec.add_assoc];rfl)
    k0 ptr word
  exact ⟨t,.cons p0 path,back⟩

theorem call1 {prior : Address} (k : Flow c s (c.g.d.entry+38) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 1 ++ c.g.d.events .linuxRV 1 c.g.d.t.loss prior) t ∧
      Back c t (c.g.d.entry+52) (WakeAt.deadline c.g.d.t.loss prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 1) 8 = c.g.d.t.loss :=
    congrArg Timers.loss (timers k).symm
  have rd0 : (rX_bits (.Regidx 9)).run (phase c s 42) =
      .ok c.g.d.conn (phase c s 42) := by
    have got : (phase c s 42).regs.get? .x9 = some c.g.d.conn :=
      (read_put_other _ _ _ _ (by decide)).trans k.conn
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 38) (idx := 15) (fall := 42)
    (op := .ITYPE (2047,.Regidx 9,.Regidx 10,.ADDI))
    (.Regidx 9) 2047 c.g.d.conn (c.g.d.conn+2047)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 42 .x10 (c.g.d.conn+2047)
  have k0 := keepA0 k h0
  have rd1 : (rX_bits (.Regidx 10)).run (phase c s0 46) =
      .ok (c.g.d.conn+2047) (phase c s0 46) := by
    have got : (phase c s0 46).regs.get? .x10 = some (c.g.d.conn+2047) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put_other _ _ _ _ (by decide) |>.trans (read_put _ _ _))
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p1,h1⟩ := setA0 (i := 42) (idx := 16) (fall := 46)
    (op := .ITYPE (257,.Regidx 10,.Regidx 10,.ADDI))
    (.Regidx 10) 257 (c.g.d.conn+2047) (c.g.d.candidate .linuxRV 1)
    (by rw [BitVec.add_assoc];rfl) (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k0.pc k0.mem rd1
  let s1 := write c s0 46 .x10 (c.g.d.candidate .linuxRV 1)
  have k1 := keepA0 k0 h1
  have ptr : s1.regs.get? .x10 = some (c.g.d.candidate .linuxRV 1) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 1 17 46 (-62880)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 48 (-62880) (by decide +kernel))
    (by change c.g.d.entry + 52 = c.g.d.entry + 48 + 4;rw [BitVec.add_assoc];rfl)
    k1 ptr word
  exact ⟨t,.cons p0 (.cons p1 path),back⟩

theorem call2 {prior : Address} (k : Flow c s (c.g.d.entry+52) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 2 ++ c.g.d.events .linuxRV 2 c.g.d.t.idle prior) t ∧
      Back c t (c.g.d.entry+66) (WakeAt.deadline c.g.d.t.idle prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 2) 8 = c.g.d.t.idle :=
    congrArg Timers.idle (timers k).symm
  have rd0 : (rX_bits (.Regidx 9)).run (phase c s 56) =
      .ok c.g.d.conn (phase c s 56) := by
    have got : (phase c s 56).regs.get? .x9 = some c.g.d.conn :=
      (read_put_other _ _ _ _ (by decide)).trans k.conn
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 52) (idx := 19) (fall := 56)
    (op := .ITYPE (2047,.Regidx 9,.Regidx 10,.ADDI))
    (.Regidx 9) 2047 c.g.d.conn (c.g.d.conn+2047)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 56 .x10 (c.g.d.conn+2047)
  have k0 := keepA0 k h0
  have rd1 : (rX_bits (.Regidx 10)).run (phase c s0 60) =
      .ok (c.g.d.conn+2047) (phase c s0 60) := by
    have got : (phase c s0 60).regs.get? .x10 = some (c.g.d.conn+2047) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put_other _ _ _ _ (by decide) |>.trans (read_put _ _ _))
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p1,h1⟩ := setA0 (i := 56) (idx := 20) (fall := 60)
    (op := .ITYPE (265,.Regidx 10,.Regidx 10,.ADDI))
    (.Regidx 10) 265 (c.g.d.conn+2047) (c.g.d.candidate .linuxRV 2)
    (by rw [BitVec.add_assoc];rfl) (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k0.pc k0.mem rd1
  let s1 := write c s0 60 .x10 (c.g.d.candidate .linuxRV 2)
  have k1 := keepA0 k0 h1
  have ptr : s1.regs.get? .x10 = some (c.g.d.candidate .linuxRV 2) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 2 21 60 (-62894)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 62 (-62894) (by decide +kernel))
    (by change c.g.d.entry + 66 = c.g.d.entry + 62 + 4;rw [BitVec.add_assoc];rfl)
    k1 ptr word
  exact ⟨t,.cons p0 (.cons p1 path),back⟩

theorem call3 {prior : Address} (k : Flow c s (c.g.d.entry+66) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 3 ++ c.g.d.events .linuxRV 3 c.g.d.t.close prior) t ∧
      Back c t (c.g.d.entry+80) (WakeAt.deadline c.g.d.t.close prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 3) 8 = c.g.d.t.close :=
    congrArg Timers.close (timers k).symm
  have rd0 : (rX_bits (.Regidx 9)).run (phase c s 70) =
      .ok c.g.d.conn (phase c s 70) := by
    have got : (phase c s 70).regs.get? .x9 = some c.g.d.conn :=
      (read_put_other _ _ _ _ (by decide)).trans k.conn
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 66) (idx := 23) (fall := 70)
    (op := .ITYPE (2047,.Regidx 9,.Regidx 10,.ADDI))
    (.Regidx 9) 2047 c.g.d.conn (c.g.d.conn+2047)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 70 .x10 (c.g.d.conn+2047)
  have k0 := keepA0 k h0
  have rd1 : (rX_bits (.Regidx 10)).run (phase c s0 74) =
      .ok (c.g.d.conn+2047) (phase c s0 74) := by
    have got : (phase c s0 74).regs.get? .x10 = some (c.g.d.conn+2047) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put_other _ _ _ _ (by decide) |>.trans (read_put _ _ _))
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p1,h1⟩ := setA0 (i := 70) (idx := 24) (fall := 74)
    (op := .ITYPE (289,.Regidx 10,.Regidx 10,.ADDI))
    (.Regidx 10) 289 (c.g.d.conn+2047) (c.g.d.candidate .linuxRV 3)
    (by rw [BitVec.add_assoc];rfl) (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k0.pc k0.mem rd1
  let s1 := write c s0 74 .x10 (c.g.d.candidate .linuxRV 3)
  have k1 := keepA0 k0 h1
  have ptr : s1.regs.get? .x10 = some (c.g.d.candidate .linuxRV 3) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 3 25 74 (-62908)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 76 (-62908) (by decide +kernel))
    (by change c.g.d.entry + 80 = c.g.d.entry + 76 + 4;rw [BitVec.add_assoc];rfl)
    k1 ptr word
  exact ⟨t,.cons p0 (.cons p1 path),back⟩

theorem call4 {prior : Address} (k : Flow c s (c.g.d.entry+80) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 4 ++ c.g.d.events .linuxRV 4 c.g.d.t.ping prior) t ∧
      Back c t (c.g.d.entry+94) (WakeAt.deadline c.g.d.t.ping prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 4) 8 = c.g.d.t.ping :=
    congrArg Timers.ping (timers k).symm
  have rd0 : (rX_bits (.Regidx 9)).run (phase c s 84) =
      .ok c.g.d.conn (phase c s 84) := by
    have got : (phase c s 84).regs.get? .x9 = some c.g.d.conn :=
      (read_put_other _ _ _ _ (by decide)).trans k.conn
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 80) (idx := 27) (fall := 84)
    (op := .ITYPE (2047,.Regidx 9,.Regidx 10,.ADDI))
    (.Regidx 9) 2047 c.g.d.conn (c.g.d.conn+2047)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 84 .x10 (c.g.d.conn+2047)
  have k0 := keepA0 k h0
  have rd1 : (rX_bits (.Regidx 10)).run (phase c s0 88) =
      .ok (c.g.d.conn+2047) (phase c s0 88) := by
    have got : (phase c s0 88).regs.get? .x10 = some (c.g.d.conn+2047) :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put_other _ _ _ _ (by decide) |>.trans (read_put _ _ _))
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p1,h1⟩ := setA0 (i := 84) (idx := 28) (fall := 88)
    (op := .ITYPE (297,.Regidx 10,.Regidx 10,.ADDI))
    (.Regidx 10) 297 (c.g.d.conn+2047) (c.g.d.candidate .linuxRV 4)
    (by rw [BitVec.add_assoc];rfl) (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k0.pc k0.mem rd1
  let s1 := write c s0 88 .x10 (c.g.d.candidate .linuxRV 4)
  have k1 := keepA0 k0 h1
  have ptr : s1.regs.get? .x10 = some (c.g.d.candidate .linuxRV 4) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 4 29 88 (-62922)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 90 (-62922) (by decide +kernel))
    (by change c.g.d.entry + 94 = c.g.d.entry + 90 + 4;rw [BitVec.add_assoc];rfl)
    k1 ptr word
  exact ⟨t,.cons p0 (.cons p1 path),back⟩

theorem call5 {prior : Address} (k : Flow c s (c.g.d.entry+94) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 5 ++ c.g.d.events .linuxRV 5 c.g.d.t.previous prior) t ∧
      Back c t (c.g.d.entry+104) (WakeAt.deadline c.g.d.t.previous prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 5) 8 = c.g.d.t.previous :=
    congrArg Timers.previous (timers k).symm
  have rd0 : (rX_bits (.Regidx 9)).run (phase c s 98) =
      .ok c.g.d.conn (phase c s 98) := by
    have got : (phase c s 98).regs.get? .x9 = some c.g.d.conn :=
      (read_put_other _ _ _ _ (by decide)).trans k.conn
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 94) (idx := 31) (fall := 98)
    (op := .ITYPE (2008,.Regidx 9,.Regidx 10,.ADDI))
    (.Regidx 9) 2008 c.g.d.conn (c.g.d.candidate .linuxRV 5)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 98 .x10 (c.g.d.candidate .linuxRV 5)
  have k0 := keepA0 k h0
  have ptr : s0.regs.get? .x10 = some (c.g.d.candidate .linuxRV 5) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 5 32 98 (-62932)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 100 (-62932) (by decide +kernel))
    (by change c.g.d.entry + 104 = c.g.d.entry + 100 + 4;rw [BitVec.add_assoc];rfl)
    k0 ptr word
  exact ⟨t,.cons p0 path,back⟩

theorem call6 {prior : Address} (k : Flow c s (c.g.d.entry+104) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 6 ++ c.g.d.events .linuxRV 6 c.g.d.t.ack prior) t ∧
      Back c t (c.g.d.entry+114) (WakeAt.deadline c.g.d.t.ack prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 6) 8 = c.g.d.t.ack :=
    congrArg Timers.ack (timers k).symm
  have rd0 : (rX_bits (.Regidx 9)).run (phase c s 108) =
      .ok c.g.d.conn (phase c s 108) := by
    have got : (phase c s 108).regs.get? .x9 = some c.g.d.conn :=
      (read_put_other _ _ _ _ (by decide)).trans k.conn
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 104) (idx := 34) (fall := 108)
    (op := .ITYPE (1384,.Regidx 9,.Regidx 10,.ADDI))
    (.Regidx 9) 1384 c.g.d.conn (c.g.d.candidate .linuxRV 6)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 108 .x10 (c.g.d.candidate .linuxRV 6)
  have k0 := keepA0 k h0
  have ptr : s0.regs.get? .x10 = some (c.g.d.candidate .linuxRV 6) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 6 35 108 (-62942)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 110 (-62942) (by decide +kernel))
    (by change c.g.d.entry + 114 = c.g.d.entry + 110 + 4;rw [BitVec.add_assoc];rfl)
    k0 ptr word
  exact ⟨t,.cons p0 path,back⟩

theorem call7 {prior : Address} (k : Flow c s (c.g.d.entry+152) prior)
    (computed : mappedBytes (mapping c.g s) (c.g.d.base+32) 8 = c.g.d.t.handshake) :
    ∃ t, Route c s ((block c.g.d.toArgs 7).drop 7 ++ c.g.d.events .linuxRV 7 c.g.d.t.handshake prior) t ∧
      Back c t (c.g.d.entry+160) (WakeAt.deadline c.g.d.t.handshake prior) := by
  have word : mappedBytes (mapping c.g s) (c.g.d.candidate .linuxRV 7) 8 = c.g.d.t.handshake :=
    computed
  have rd0 : (rX_bits (.Regidx 2)).run (phase c s 154) =
      .ok c.g.d.base (phase c s 154) := by
    have got : (phase c s 154).regs.get? .x2 = some c.g.d.base :=
      (read_put_other _ _ _ _ (by decide)).trans k.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  obtain ⟨p0,h0⟩ := setA0 (i := 152) (idx := 47) (fall := 154)
    (op := .C_ADDI4SPN (.Cregidx 2,8))
    (.Regidx 2) 32 c.g.d.base (c.g.d.candidate .linuxRV 7)
    rfl (by decide) rfl (by decide) (by decide +kernel) rfl rfl
    (by intros; rfl) k.pc k.mem rd0
  let s0 := write c s 154 .x10 (c.g.d.candidate .linuxRV 7)
  have k0 := keepA0 k h0
  have ptr : s0.regs.get? .x10 = some (c.g.d.candidate .linuxRV 7) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨t,path,back⟩ := issue 7 48 154 (-62988)
    (by decide) rfl rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    rfl rfl (by intros;rfl) (by intros;rfl)
    (destination c.g.d 156 (-62988) (by decide +kernel))
    (by change c.g.d.entry + 160 = c.g.d.entry + 156 + 4;rw [BitVec.add_assoc];rfl)
    k0 ptr word
  exact ⟨t,.cons p0 path,back⟩

end Quic.ConnDeadline.RVBody
