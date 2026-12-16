import Proofs.QuicStreamLostRISCV64Prologue
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail
theorem Ready.set (h : Ready c data s) (r : Register) (x : RegisterType r)
    (ok : scratch r ∨ r ∈ saved) (sp : Register.x2 ≠ r) :
    Ready c data (setReg s r x) :=
  ⟨h.view,h.stable.set r x ok,h.frame,(read_put_other _ _ _ _ sp).trans h.sp⟩

theorem Ready.phaseAt (h : Ready c data s) (j : Nat) : Ready c data (phase c s j) :=
  h.set .nextPC _ (by simp [scratch]) (by decide)

theorem Ready.atPC (h : Ready c data s) (j : Nat) :
    At c data j (setReg s .PC (Offset c.g.d.b.entry j)) :=
  ⟨h.set .PC _ (by simp [scratch]) (by decide),read_put _ _ _⟩

theorem loadSaved {data : Bytes} (h : Ready c data s) {j : Nat} (hj : j < 13)
    (imm : BitVec 12) (r : regidx) (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 (8*j))
    (wr : (wX_bits r (savedValue c.g.s j)).run s = .ok () t) :
    (execute_LOAD imm (.Regidx 2) r false 8).run s = .ok (.Retire_Success ()) t := by
  have sp : (rX_bits (.Regidx 2)).run s = .ok (frame c.g.d.b).base s := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ h.sp]
  have addr : (frame c.g.d.b).base + sign_extend (m := 64) imm = savedAt c.g.d j := by
    rw [eq];rfl
  refine loadWord c h.stable imm _ r _ sp ?_ ?_ ?_
  · rw [addr];exact stackRead c hj
  · rw [addr];exact (stackRead c hj).2.1
  · rw [addr,h.view.saved hj];exact wr

theorem run104 {data : Bytes} (h : At c data 104 s) :
    let t := setReg (setReg (phase c s 106) .x1 (savedValue c.g.s 0)) .PC (Offset c.g.d.b.entry 106)
    Tracked c s [cpu c.g.d.key 104 [(.read,(frame c.g.d.b).base,8)]] t ∧ At c data 106 t := by
  let q := phase c s 106
  have ready := h.1.phaseAt 106
  refine ⟨tick (c := c) (i := 104) (t := setReg q .x1 (savedValue c.g.s 0))
    ((phase_present c s 106).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 38 (by decide) rfl
    (by decide) h.2 h.1.stable 106 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,(frame c.g.d.b).base,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    have a := stackRead c (j := 0) (by decide)
    rw [saveAddr] at a
    simpa [Offset] using a
  · exact loadSaved ready (j := 0) (by decide) 0 (.Regidx 1) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x1 (savedValue c.g.s 0) (by simp [scratch,saved]) (by decide)).atPC 106

theorem run106 {data : Bytes} (h : At c data 106 s) :
    let t := setReg (setReg (phase c s 108) .x8 (savedValue c.g.s 1)) .PC (Offset c.g.d.b.entry 108)
    Tracked c s [cpu c.g.d.key 106 [(.read,Offset (frame c.g.d.b).base 8,8)]] t ∧ At c data 108 t := by
  let q := phase c s 108
  have ready := h.1.phaseAt 108
  refine ⟨tick (c := c) (i := 106) (t := setReg q .x8 (savedValue c.g.s 1))
    ((phase_present c s 108).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 39 (by decide) rfl
    (by decide) h.2 h.1.stable 108 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 1) (by decide)
  · exact loadSaved ready (j := 1) (by decide) 8 (.Regidx 8) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x8 (savedValue c.g.s 1) (by simp [scratch,saved]) (by decide)).atPC 108

theorem run108 {data : Bytes} (h : At c data 108 s) :
    let t := setReg (setReg (phase c s 110) .x9 (savedValue c.g.s 2)) .PC (Offset c.g.d.b.entry 110)
    Tracked c s [cpu c.g.d.key 108 [(.read,Offset (frame c.g.d.b).base 16,8)]] t ∧ At c data 110 t := by
  let q := phase c s 110
  have ready := h.1.phaseAt 110
  refine ⟨tick (c := c) (i := 108) (t := setReg q .x9 (savedValue c.g.s 2))
    ((phase_present c s 110).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 40 (by decide) rfl
    (by decide) h.2 h.1.stable 110 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 2) (by decide)
  · exact loadSaved ready (j := 2) (by decide) 16 (.Regidx 9) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x9 (savedValue c.g.s 2) (by simp [scratch,saved]) (by decide)).atPC 110

theorem run110 {data : Bytes} (h : At c data 110 s) :
    let t := setReg (setReg (phase c s 112) .x18 (savedValue c.g.s 3)) .PC (Offset c.g.d.b.entry 112)
    Tracked c s [cpu c.g.d.key 110 [(.read,Offset (frame c.g.d.b).base 24,8)]] t ∧ At c data 112 t := by
  let q := phase c s 112
  have ready := h.1.phaseAt 112
  refine ⟨tick (c := c) (i := 110) (t := setReg q .x18 (savedValue c.g.s 3))
    ((phase_present c s 112).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 41 (by decide) rfl
    (by decide) h.2 h.1.stable 112 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 24,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 3) (by decide)
  · exact loadSaved ready (j := 3) (by decide) 24 (.Regidx 18) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x18 (savedValue c.g.s 3) (by simp [scratch,saved]) (by decide)).atPC 112

theorem run112 {data : Bytes} (h : At c data 112 s) :
    let t := setReg (setReg (phase c s 114) .x19 (savedValue c.g.s 4)) .PC (Offset c.g.d.b.entry 114)
    Tracked c s [cpu c.g.d.key 112 [(.read,Offset (frame c.g.d.b).base 32,8)]] t ∧ At c data 114 t := by
  let q := phase c s 114
  have ready := h.1.phaseAt 114
  refine ⟨tick (c := c) (i := 112) (t := setReg q .x19 (savedValue c.g.s 4))
    ((phase_present c s 114).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 42 (by decide) rfl
    (by decide) h.2 h.1.stable 114 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 32,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 4) (by decide)
  · exact loadSaved ready (j := 4) (by decide) 32 (.Regidx 19) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x19 (savedValue c.g.s 4) (by simp [scratch,saved]) (by decide)).atPC 114

theorem run114 {data : Bytes} (h : At c data 114 s) :
    let t := setReg (setReg (phase c s 116) .x20 (savedValue c.g.s 5)) .PC (Offset c.g.d.b.entry 116)
    Tracked c s [cpu c.g.d.key 114 [(.read,Offset (frame c.g.d.b).base 40,8)]] t ∧ At c data 116 t := by
  let q := phase c s 116
  have ready := h.1.phaseAt 116
  refine ⟨tick (c := c) (i := 114) (t := setReg q .x20 (savedValue c.g.s 5))
    ((phase_present c s 116).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 43 (by decide) rfl
    (by decide) h.2 h.1.stable 116 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 40,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 5) (by decide)
  · exact loadSaved ready (j := 5) (by decide) 40 (.Regidx 20) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x20 (savedValue c.g.s 5) (by simp [scratch,saved]) (by decide)).atPC 116

theorem run116 {data : Bytes} (h : At c data 116 s) :
    let t := setReg (setReg (phase c s 118) .x21 (savedValue c.g.s 6)) .PC (Offset c.g.d.b.entry 118)
    Tracked c s [cpu c.g.d.key 116 [(.read,Offset (frame c.g.d.b).base 48,8)]] t ∧ At c data 118 t := by
  let q := phase c s 118
  have ready := h.1.phaseAt 118
  refine ⟨tick (c := c) (i := 116) (t := setReg q .x21 (savedValue c.g.s 6))
    ((phase_present c s 118).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 44 (by decide) rfl
    (by decide) h.2 h.1.stable 118 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 48,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 6) (by decide)
  · exact loadSaved ready (j := 6) (by decide) 48 (.Regidx 21) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x21 (savedValue c.g.s 6) (by simp [scratch,saved]) (by decide)).atPC 118

theorem run118 {data : Bytes} (h : At c data 118 s) :
    let t := setReg (setReg (phase c s 120) .x22 (savedValue c.g.s 7)) .PC (Offset c.g.d.b.entry 120)
    Tracked c s [cpu c.g.d.key 118 [(.read,Offset (frame c.g.d.b).base 56,8)]] t ∧ At c data 120 t := by
  let q := phase c s 120
  have ready := h.1.phaseAt 120
  refine ⟨tick (c := c) (i := 118) (t := setReg q .x22 (savedValue c.g.s 7))
    ((phase_present c s 120).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 45 (by decide) rfl
    (by decide) h.2 h.1.stable 120 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 56,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 7) (by decide)
  · exact loadSaved ready (j := 7) (by decide) 56 (.Regidx 22) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x22 (savedValue c.g.s 7) (by simp [scratch,saved]) (by decide)).atPC 120

theorem run120 {data : Bytes} (h : At c data 120 s) :
    let t := setReg (setReg (phase c s 122) .x23 (savedValue c.g.s 8)) .PC (Offset c.g.d.b.entry 122)
    Tracked c s [cpu c.g.d.key 120 [(.read,Offset (frame c.g.d.b).base 64,8)]] t ∧ At c data 122 t := by
  let q := phase c s 122
  have ready := h.1.phaseAt 122
  refine ⟨tick (c := c) (i := 120) (t := setReg q .x23 (savedValue c.g.s 8))
    ((phase_present c s 122).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 46 (by decide) rfl
    (by decide) h.2 h.1.stable 122 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 64,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 8) (by decide)
  · exact loadSaved ready (j := 8) (by decide) 64 (.Regidx 23) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x23 (savedValue c.g.s 8) (by simp [scratch,saved]) (by decide)).atPC 122

theorem run122 {data : Bytes} (h : At c data 122 s) :
    let t := setReg (setReg (phase c s 124) .x24 (savedValue c.g.s 9)) .PC (Offset c.g.d.b.entry 124)
    Tracked c s [cpu c.g.d.key 122 [(.read,Offset (frame c.g.d.b).base 72,8)]] t ∧ At c data 124 t := by
  let q := phase c s 124
  have ready := h.1.phaseAt 124
  refine ⟨tick (c := c) (i := 122) (t := setReg q .x24 (savedValue c.g.s 9))
    ((phase_present c s 124).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 47 (by decide) rfl
    (by decide) h.2 h.1.stable 124 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 72,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 9) (by decide)
  · exact loadSaved ready (j := 9) (by decide) 72 (.Regidx 24) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x24 (savedValue c.g.s 9) (by simp [scratch,saved]) (by decide)).atPC 124

theorem run124 {data : Bytes} (h : At c data 124 s) :
    let t := setReg (setReg (phase c s 126) .x25 (savedValue c.g.s 10)) .PC (Offset c.g.d.b.entry 126)
    Tracked c s [cpu c.g.d.key 124 [(.read,Offset (frame c.g.d.b).base 80,8)]] t ∧ At c data 126 t := by
  let q := phase c s 126
  have ready := h.1.phaseAt 126
  refine ⟨tick (c := c) (i := 124) (t := setReg q .x25 (savedValue c.g.s 10))
    ((phase_present c s 126).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 48 (by decide) rfl
    (by decide) h.2 h.1.stable 126 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 80,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 10) (by decide)
  · exact loadSaved ready (j := 10) (by decide) 80 (.Regidx 25) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x25 (savedValue c.g.s 10) (by simp [scratch,saved]) (by decide)).atPC 126

theorem run126 {data : Bytes} (h : At c data 126 s) :
    let t := setReg (setReg (phase c s 128) .x26 (savedValue c.g.s 11)) .PC (Offset c.g.d.b.entry 128)
    Tracked c s [cpu c.g.d.key 126 [(.read,Offset (frame c.g.d.b).base 88,8)]] t ∧ At c data 128 t := by
  let q := phase c s 128
  have ready := h.1.phaseAt 128
  refine ⟨tick (c := c) (i := 126) (t := setReg q .x26 (savedValue c.g.s 11))
    ((phase_present c s 128).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 49 (by decide) rfl
    (by decide) h.2 h.1.stable 128 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 88,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 11) (by decide)
  · exact loadSaved ready (j := 11) (by decide) 88 (.Regidx 26) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x26 (savedValue c.g.s 11) (by simp [scratch,saved]) (by decide)).atPC 128

theorem run128 {data : Bytes} (h : At c data 128 s) :
    let t := setReg (setReg (phase c s 130) .x27 (savedValue c.g.s 12)) .PC (Offset c.g.d.b.entry 130)
    Tracked c s [cpu c.g.d.key 128 [(.read,Offset (frame c.g.d.b).base 96,8)]] t ∧ At c data 130 t := by
  let q := phase c s 130
  have ready := h.1.phaseAt 130
  refine ⟨tick (c := c) (i := 128) (t := setReg q .x27 (savedValue c.g.s 12))
    ((phase_present c s 130).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 50 (by decide) rfl
    (by decide) h.2 h.1.stable 130 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 96,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 12) (by decide)
  · exact loadSaved ready (j := 12) (by decide) 96 (.Regidx 27) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x27 (savedValue c.g.s 12) (by simp [scratch,saved]) (by decide)).atPC 130

def reloadEvents (k : Public) :=
  [cpu k 104 [(.read,(frame k.b).base,8)],
       cpu k 106 [(.read,(Offset (frame k.b).base 8),8)],
       cpu k 108 [(.read,(Offset (frame k.b).base 16),8)],
       cpu k 110 [(.read,(Offset (frame k.b).base 24),8)],
       cpu k 112 [(.read,(Offset (frame k.b).base 32),8)],
       cpu k 114 [(.read,(Offset (frame k.b).base 40),8)],
       cpu k 116 [(.read,(Offset (frame k.b).base 48),8)],
       cpu k 118 [(.read,(Offset (frame k.b).base 56),8)],
       cpu k 120 [(.read,(Offset (frame k.b).base 64),8)],
       cpu k 122 [(.read,(Offset (frame k.b).base 72),8)],
       cpu k 124 [(.read,(Offset (frame k.b).base 80),8)],
       cpu k 126 [(.read,(Offset (frame k.b).base 88),8)],
       cpu k 128 [(.read,(Offset (frame k.b).base 96),8)]]

def Restored (c : Call) (s : RAMMachine) :=
  ∀ r ∈ saved, r ≠ .x2 → s.regs.get? r = c.g.s.regs.get? r

theorem reload {data : Bytes} (h0 : At c data 104 s) :
    ∃ t, At c data 130 t ∧ Restored c t ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      Tracked c s (reloadEvents c.g.d.key) t := by
  obtain ⟨p1,h1⟩ := run104 h0
  obtain ⟨p2,h2⟩ := run106 h1
  obtain ⟨p3,h3⟩ := run108 h2
  obtain ⟨p4,h4⟩ := run110 h3
  obtain ⟨p5,h5⟩ := run112 h4
  obtain ⟨p6,h6⟩ := run114 h5
  obtain ⟨p7,h7⟩ := run116 h6
  obtain ⟨p8,h8⟩ := run118 h7
  obtain ⟨p9,h9⟩ := run120 h8
  obtain ⟨p10,h10⟩ := run122 h9
  obtain ⟨p11,h11⟩ := run124 h10
  obtain ⟨p12,h12⟩ := run126 h11
  obtain ⟨p13,h13⟩ := run128 h12
  have path := p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (p6.cons (p7.cons (p8.cons (p9.cons (p10.cons (p11.cons (p12.cons (p13))))))))))))
  refine ⟨_,h13,?_,?_,path⟩
  · intro r hr ne
    have ok := c.loaded.registers r hr
    simp [saved] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals try contradiction
    all_goals
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ok
      simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,savedValue,reg,hx]
  · simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert]

theorem linkAligned (c : Call) : Sail.BitVec.access c.g.d.b.ret 0 = 0#1 := by
  have h := c.g.d.loaded
  rw [h.resume,c.g.d.load.callIdentity,h.call,c.g.d.load.elfFixed (Or.inr (Or.inr rfl))]
  have edges := h.incoming
  simp only [Quic.StreamLost.Linked.sites,List.mem_cons,List.not_mem_nil,or_false] at edges
  rcases edges with eq | eq <;> rw [eq] <;> decide +kernel

def unwound (c : Call) (s : RAMMachine) :=
  setReg (setReg (phase c s 132) .x2 c.g.d.b.sp) .PC (Offset c.g.d.b.entry 132)

def returnedTo (c : Call) (s : RAMMachine) :=
  setReg (setReg (phase c (unwound c s) 134) .nextPC c.g.d.b.ret) .PC c.g.d.b.ret

theorem deallocate {data : Bytes} (h : At c data 130 s) :
    Tracked c s [cpu c.g.d.key 130 []] (unwound c s) ∧ stable c.g (unwound c s) := by
  let q := phase c s 132
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    have sp : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans h.1.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ sp]
  have top : (frame c.g.d.b).base + ((144 : BitVec 12)).signExtend 64 = c.g.d.b.sp := by
    change c.g.d.b.sp - 144#64 + 144#64 = _
    bv_omega
  refine ⟨tick (c := c) (i := 130) (t := setReg q .x2 c.g.d.b.sp)
    ((phase_present c s 132).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 51 (by decide) rfl
    (by decide) h.2 h.1.stable 132 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 144 (.Regidx 2) (.Regidx 2) _ rd (by change (wX_bits (.Regidx 2) ((frame c.g.d.b).base + ((144 : BitVec 12)).signExtend 64)).run q = _;rw [top];rfl)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 132).stable.set .x2 _ (by simp [saved])).set .PC _ (by simp [scratch])

theorem exitTail {data : Bytes} (h : At c data 130 s) (regs : Restored c s) :
    Tracked c s [cpu c.g.d.key 130 [],cpu c.g.d.key 132 []] (returnedTo c s) ∧ ABI c (returnedTo c s) := by
  obtain ⟨p,f⟩ := deallocate h
  let b := unwound c s
  let q := phase c b 134
  have st : stable c.g q := f.set .nextPC _ (by simp [scratch])
  have link : s.regs.get? .x1 = some c.g.d.b.ret :=
    (regs _ (by simp [saved]) (by decide)).trans c.loaded.link
  have ra : q.regs.get? .x1 = some c.g.d.b.ret := by
    simp (config := {decide := true}) [q,b,unwound,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,link]
  obtain ⟨_,zca,lpad⟩ := c.loaded.live _ st
  refine ⟨p.cons (tick (c := c) (i := 132) (t := setReg q .nextPC c.g.d.b.ret)
    ((phase_present c b 134).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 52 (by decide) rfl (by decide) (read_put _ _ _) f 134 (by decide +kernel)
    c.g.d.b.ret rfl ?_ ?_ (read_put _ _ _)),read_put _ _ _,?_,st.retains⟩
  · intro op hit;cases hit
  · exact run_link_return q _ (Offset c.g.d.b.entry 134) ra (read_put _ _ _) (linkAligned c) zca lpad
  · intro r nr
    have pc : r ≠ .PC := fun eq => nr (eq.symm ▸ (by simp [scratch] : scratch .PC))
    have npc : r ≠ .nextPC := fun eq => nr (eq.symm ▸ (by simp [scratch] : scratch .nextPC))
    by_cases sp : r = .x2
    · subst r
      simp (config := {decide := true}) [returnedTo,unwound,phase,setReg,Quic.RISCV64.LinuxRAM.put,
        Std.ExtDHashMap.get?_insert,c.loaded.sp]
    · have kept : s.regs.get? r = c.g.s.regs.get? r := by
        by_cases inSet : r ∈ saved
        · exact regs _ inSet sp
        · exact (h.1.stable.1 _ nr inSet).symm
      unfold returnedTo unwound phase setReg
      simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ npc,read_put_other _ _ _ _ sp,kept]

theorem exitBlock {data : Bytes} {status : Nat} (h : At c data 104 s)
    (value : s.regs.get? .x10 = some (BitVec.ofNat 64 status)) :
    ∃ t, (ABI c t ∧ Frame c t ∧ t.regs.get? .x10 = some (BitVec.ofNat 64 status) ∧
      View c data 13 t) ∧ Tracked c s (exitEvents c.g.d.key) t := by
  obtain ⟨a,ha,ra,va,first⟩ := reload h
  obtain ⟨path,abi⟩ := exitTail ha ra
  refine ⟨returnedTo c a,⟨abi,ha.1.frame,?_,ha.1.view⟩,.append first path⟩
  simp (config := {decide := true}) [returnedTo,unwound,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,va,value]

end Quic.StreamLoss.RVBody
