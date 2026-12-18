import Proofs.QuicOnStreamFrameRISCV64Sum

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem Initialized.skip {base : Address} {off : Nat} (h : Initialized s) :
    Initialized (skipStep base off s) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl; contradiction
  have np : j ≠ .nextPC := by rintro rfl; contradiction
  rw [skipStep,stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ np]
  exact h j hj

theorem Initialized.jump {base v : Address} {off : Nat} (h : Initialized s) :
    Initialized (jumpStep base off s v) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl; contradiction
  have np : j ≠ .nextPC := by rintro rfl; contradiction
  rw [jumpStep,stage,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ np,read_put_other _ _ _ _ np]
  exact h j hj

def carryLog (p : Buffers) : List Event :=
  [⟨p.entry + 48, 4, []⟩]

def highLog (p : Buffers) : List Event :=
  [⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩]

def rangeLog (a : Invocation) := carryLog a.b ++
  if a.input.size.stop < 2^64 then highLog a.b else []

def rangePC (a : Invocation) :=
  if a.input.size.stop < StreamRead.streamLimit then 60 else 170

theorem choose (e : Loaded load a) (c : Prepared a s) (p : At (a := a) load s 48)
    (carry : decide ((stop a.input).toNat < (first a.input).toNat) = decide (2^64 ≤ a.input.size.stop)) :
    ∃ t, Runs a (rangeLog a) s t ∧ Prepared a t ∧ At (a := a) load t (rangePC a) := by
  have z := c.base
  have branch := one_bltu e p (by decide) (lhs := 22) (rhs := 21) (target := 170)
    122 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.stop c.offset rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at branch
  rw [carry] at branch
  by_cases large : 2^64 ≤ a.input.size.stop
  · have big : ¬ a.input.size.stop < StreamRead.streamLimit := by unfold StreamRead.streamLimit; omega
    simp only [decide_eq_true large,if_true] at branch
    refine ⟨_,?_,?_,by rw [rangePC,if_neg big]; exact branch.2⟩
    · simpa only [rangeLog,if_neg (Nat.not_lt.mpr large),carryLog,List.append_nil,observe,e.width,
        e.located.entry] using branch.1
    · exact ⟨⟨z.frame.mem branch.2.frame rfl,z.view,z.spill,
        jump_keeps (z.sp) (by decide) (by decide)⟩,
        jump_keeps (c.state) (by decide) (by decide),
        jump_keeps (c.output) (by decide) (by decide),
        jump_keeps (c.inputAddr) (by decide) (by decide),
        jump_keeps (c.payload) (by decide) (by decide),
        jump_keeps (c.offset) (by decide) (by decide),
        jump_keeps (c.stop) (by decide) (by decide),
        jump_keeps (c.arg) (by decide) (by decide),
        jump_keeps (c.req) (by decide) (by decide),
        c.initialized.jump⟩
  have small := Nat.lt_of_not_ge large
  simp only [decide_eq_false large,if_neg (by decide : false ≠ true)] at branch
  let u := skipStep load.actualEntry 48 s
  have atU : At (a := a) load u 52 := branch.2
  have stopU : HasWord u 22 (stop a.input) := skip_keeps c.stop (by decide) (by decide)
  obtain ⟨r,v⟩ := one_srli e atU (by decide) (src := 22) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ stopU 62 rfl
  let w := regStep load.actualEntry 52 u 5 (stop a.input >>> 62)
  have atW : At (a := a) load w 56 := v
  have last : HasWord w 5 (stop a.input >>> 62) := word_set (validReg _ (by decide)) _
  have post := one_branch e atW (by decide) (lhs := 5) (rhs := 0) (target := 170)
    .ne 114 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    last rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at post
  have eq : Quic.HeapFree.RISCV64.Condition.ne.holds (stop a.input >>> 62) 0 =
      decide (¬ a.input.size.stop < StreamRead.streamLimit) := by
    exact decide_eq_decide.mpr (not_congr (high a.input small))
  rw [eq] at post
  rw [rangeLog,if_pos small]
  have prefixRun : Runs a (carryLog a.b ++ [⟨a.b.entry+52,4,[]⟩]) s w := by
    simpa only [carryLog,List.cons_append,List.nil_append,observe,e.width,e.located.entry]
      using branch.1.append r
  by_cases pos : a.input.size.stop < StreamRead.streamLimit
  · simp only [decide_eq_false (not_not_intro pos),if_false] at post
    refine ⟨_,?_,?_,by rw [rangePC,if_pos pos]; exact post.2⟩
    · simpa only [carryLog,highLog,List.cons_append,List.nil_append,observe,e.width,e.located.entry]
        using prefixRun.append post.1
    · exact ⟨⟨z.frame.mem post.2.frame rfl,z.view,z.spill,
        skip_keeps ((skip_keeps (z.sp) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,
        skip_keeps ((skip_keeps (c.state) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        skip_keeps ((skip_keeps (c.output) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        skip_keeps ((skip_keeps (c.inputAddr) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        skip_keeps ((skip_keeps (c.payload) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        skip_keeps ((skip_keeps (c.offset) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        skip_keeps ((skip_keeps (c.stop) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        skip_keeps ((skip_keeps (c.arg) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        skip_keeps ((skip_keeps (c.req) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        c.initialized.skip.write.skip⟩
  · simp only [decide_eq_true pos,if_true] at post
    refine ⟨_,?_,?_,by rw [rangePC,if_neg pos]; exact post.2⟩
    · simpa only [carryLog,highLog,List.cons_append,List.nil_append,observe,e.width,e.located.entry]
        using prefixRun.append post.1
    · exact ⟨⟨z.frame.mem post.2.frame rfl,z.view,z.spill,
        jump_keeps ((skip_keeps (z.sp) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,
        jump_keeps ((skip_keeps (c.state) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        jump_keeps ((skip_keeps (c.output) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        jump_keeps ((skip_keeps (c.inputAddr) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        jump_keeps ((skip_keeps (c.payload) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        jump_keeps ((skip_keeps (c.offset) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        jump_keeps ((skip_keeps (c.stop) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        jump_keeps ((skip_keeps (c.arg) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        jump_keeps ((skip_keeps (c.req) (by decide) (by decide)).regKeep (by decide)) (by decide) (by decide),
        c.initialized.skip.write.jump⟩

end Quic.OnStreamFrame.RISCV64
