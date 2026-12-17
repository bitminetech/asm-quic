import Proofs.QuicStreamNewRISCV64Identity

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def selector (a : Invocation) := BitVec.ofNat 64 (StreamNew.decode (request a)).id + 1

theorem selection (a : Invocation) : selector a = 0 ↔ (StreamNew.decode (request a)).pending = true := by
  rw [selector,pending_iff]
  bv_omega

def prepareLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 118, 2, []⟩]

theorem prepare_field (e : Loaded load a) (k : Building a i 4 s 116)
    (id : HasWord s 11 (BitVec.ofNat 64 ((StreamNew.decode (request a)).id))) :
    ∃ t, Runs a (prepareLog (buffers a) a.input.layout i) s t ∧
      Building a i 4 t 120 ∧ HasWord t 11 (selector a) ∧ HasWord t 5 2 := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p44 := c.atPC e (off := 116) k.pc
  have r44 := one_addi e p44 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 2 rfl
  let u45 := regStep load.actualEntry 116 s 5 2
  have p45 : At (a := a) load u45 118 := r44.2
  have v : HasWord u45 5 2 := word_set (validReg _ (by decide)) _
  have h : HasWord u45 11 (BitVec.ofNat 64 (StreamNew.decode (request a)).id) := id.regKeep (by decide)
  have r45 := one_addi e p45 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h 1 rfl
  let u46 := regStep load.actualEntry 118 u45 11 (selector a)
  have p46 : At (a := a) load u46 120 := r45.2
  have path := r44.1.append r45.1
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨u46,?_,⟨k.ok,⟨c.frame.mem p46.frame rfl,c.view,c.spill,
    ((c.sp.regKeep (by decide)).regKeep (by decide)),((c.state.regKeep (by decide)).regKeep (by decide))⟩,
    by rw [e.entry]; exact p46.pc,((k.conn.regKeep (by decide)).regKeep (by decide)),((k.slot.regKeep (by decide)).regKeep (by decide))⟩,
    word_set (validReg _ (by decide)) _,v.regKeep (by decide)⟩
  rw [prepareLog,e.entry]
  exact path

def flagsTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 120, 4, []⟩]

theorem flags_test (e : Loaded load a) (k : Building a i 4 s 120)
    (sel : HasWord s 11 (selector a)) {v : Address}
    (x : HasWord s 5 v) :
    ∃ t, Runs a (flagsTestLog (buffers a)) s t ∧
      Building a i 4 t (if (StreamNew.decode (request a)).pending then 122 else 126) ∧
      HasWord t 11 (selector a) ∧ HasWord t 5 v := by
  let c := k.control
  have p := c.atPC e (off := 120) k.pc
  have br := one_branch e p (by decide) (lhs := 11) (rhs := 0) (target := 126)
    .ne 6 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) sel rfl rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [ne_eq,selection,decide_not,decide_eq_true_eq] at br
  cases h : (StreamNew.decode (request a)).pending <;> simp only [h, Bool.not_true, Bool.not_false, if_true,
    Bool.false_eq_true, if_false] at br ⊢
  · let u := jumpStep load.actualEntry 120 s (address load.actualEntry 126)
    have pos : At (a := a) load u 126 := br.2
    have path := br.1
    simp only [observe,e.width] at path
    refine ⟨u,?_,⟨k.ok,⟨c.frame.mem pos.frame rfl,c.view,c.spill,
      jump_keeps c.sp (by decide) (by decide),jump_keeps c.state (by decide) (by decide)⟩,
      by rw [e.entry]; exact pos.pc,jump_keeps k.conn (by decide) (by decide),jump_keeps k.slot (by decide) (by decide)⟩,
      jump_keeps sel (by decide) (by decide),jump_keeps x (by decide) (by decide)⟩
    rw [flagsTestLog,e.entry]
    exact path
  · let u := skipStep load.actualEntry 120 s
    have pos : At (a := a) load u 122 := br.2
    have path := br.1
    simp only [observe,e.width] at path
    refine ⟨u,?_,⟨k.ok,⟨c.frame.mem pos.frame rfl,c.view,c.spill,
      skip_keeps c.sp (by decide) (by decide),skip_keeps c.state (by decide) (by decide)⟩,
      by rw [e.entry]; exact pos.pc,skip_keeps k.conn (by decide) (by decide),skip_keeps k.slot (by decide) (by decide)⟩,
      skip_keeps sel (by decide) (by decide),skip_keeps x (by decide) (by decide)⟩
    rw [flagsTestLog,e.entry]
    exact path

def creditTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 152, 4, []⟩]

theorem credit_test (e : Loaded load a) (k : Building a i 7 s 152)
    (sel : HasWord s 11 (selector a)) {v w : Address}
    (x : HasWord s 5 v) (y : HasWord s 31 w) :
    ∃ t, Runs a (creditTestLog (buffers a)) s t ∧
      Building a i 7 t (if (StreamNew.decode (request a)).pending then 154 else 158) ∧
      HasWord t 11 (selector a) ∧ HasWord t 5 v ∧ HasWord t 31 w := by
  let c := k.control
  have p := c.atPC e (off := 152) k.pc
  have br := one_branch e p (by decide) (lhs := 11) (rhs := 0) (target := 158)
    .ne 6 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) sel rfl rfl
    (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  simp only [ne_eq,selection,decide_not,decide_eq_true_eq] at br
  cases h : (StreamNew.decode (request a)).pending <;> simp only [h, Bool.not_true, Bool.not_false, if_true,
    Bool.false_eq_true, if_false] at br ⊢
  · let u := jumpStep load.actualEntry 152 s (address load.actualEntry 158)
    have pos : At (a := a) load u 158 := br.2
    have path := br.1
    simp only [observe,e.width] at path
    refine ⟨u,?_,⟨k.ok,⟨c.frame.mem pos.frame rfl,c.view,c.spill,
      jump_keeps c.sp (by decide) (by decide),jump_keeps c.state (by decide) (by decide)⟩,
      by rw [e.entry]; exact pos.pc,jump_keeps k.conn (by decide) (by decide),jump_keeps k.slot (by decide) (by decide)⟩,
      jump_keeps sel (by decide) (by decide),jump_keeps x (by decide) (by decide),jump_keeps y (by decide) (by decide)⟩
    rw [creditTestLog,e.entry]
    exact path
  · let u := skipStep load.actualEntry 152 s
    have pos : At (a := a) load u 154 := br.2
    have path := br.1
    simp only [observe,e.width] at path
    refine ⟨u,?_,⟨k.ok,⟨c.frame.mem pos.frame rfl,c.view,c.spill,
      skip_keeps c.sp (by decide) (by decide),skip_keeps c.state (by decide) (by decide)⟩,
      by rw [e.entry]; exact pos.pc,skip_keeps k.conn (by decide) (by decide),skip_keeps k.slot (by decide) (by decide)⟩,
      skip_keeps sel (by decide) (by decide),skip_keeps x (by decide) (by decide),skip_keeps y (by decide) (by decide)⟩
    rw [creditTestLog,e.entry]
    exact path

end Quic.StreamNew.RISCV64
