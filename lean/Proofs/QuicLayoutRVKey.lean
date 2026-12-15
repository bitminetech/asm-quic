import Proofs.QuicLayoutRVHeader

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

attribute [local irreducible] readWord byteAt word

def live17 := live12

def checkKey (x : Config) : Check :=
  ⟨x.keyType = 1 ∨ x.keyType = 2, [.field 12 16, .silent 13, .silent 14] ++
    if x.keyType = 1 then [] else [.silent 15, .silent 16]⟩

theorem checkKey_block {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : configPrefix ≤ (key entry.context).configExtent) :
    Block entry.context 46 62 (live12 entry.context) (live17 entry.context)
      (checkKey (cfg entry.context)) 5 := by
  let c := entry.context
  let x := (cfg c).keyType
  have small : x < 2^64 := cfgBound c 16
  have first : Test.equal.taken (word x) 1 = decide (x = 1) := by
    simp only [Test.taken, ← BitVec.toNat_inj, sized small]
    all_goals rfl
  refine ⟨?_, ?_⟩
  · unfold checkKey
    dsimp only
    split <;> decide +kernel
  intro s start regs
  obtain ⟨ra0,ra2⟩ := regs
  let a := writeAt c s 50 .t0 (word x)
  let b := writeAt c a 52 .t1 1
  let d := branchAt c b 56 62 (Test.equal.taken (word x) 1)
  have aa := writeAtSite start 50 .t0 (word x)
  have ab := writeAtSite aa 52 .t1 1
  have ad := branchAtSite ab 56 62 (Test.equal.taken (word x) 1)
  have stepA : BeforeReturn s [readEvent c 12 c.configPtr 16] a :=
    configLoad h room 12 start ra0 .t0 16 (by decide) (by decide) (by decide) rfl rfl rfl
  have stepB : BeforeReturn a [plain c 13] b :=
    retireSilent h (site 13) (siteListed 13) aa rfl rfl .t1 1 (regAddi 1 .zero .t1 0 rfl rfl)
  have stepD : BeforeReturn b [plain c 14] d :=
    retireSilentBranch h (site 14) (siteListed 14) ab rfl 62 (by decide) 10 (by decide)
      .t0 .t1 .equal (word x) 1 (by (try dsimp only [b,a]); layout_reg) (by (try dsimp only [b]); layout_reg) rfl
  have rd : live17 c d := by
    unfold live17 live12
    dsimp only [d,b,a]
    layout_reg
    exact ⟨ra0,ra2⟩
  have md : d.mem = s.mem := by simp only [d,b,a,memory_branchAt,memory_writeAt]
  change AtSite c d (if Test.equal.taken (word x) 1 then 62 else 56) at ad
  rw [first] at ad
  change ∃ t, BeforeReturn s ((checkKey (cfg c)).path.map (Action.event c)) t ∧ _
  unfold checkKey
  dsimp only
  by_cases one : x = 1
  · rw [if_pos one]
    rw [if_pos (decide_eq_true one)] at ad
    exact ⟨d, stepA.join (stepB.join stepD), md, fun _ => ⟨ad,rd⟩, fun h => (h (.inl one)).elim⟩
  rw [if_neg one]
  rw [if_neg (by simpa using one : ¬ decide (x = 1) = true)] at ad
  let e := writeAt c d 58 .t1 2
  let f := branchAt c e 62 290 (Test.different.taken (word x) 2)
  have ae := writeAtSite ad 58 .t1 2
  have af := branchAtSite ae 62 290 (Test.different.taken (word x) 2)
  have stepE : BeforeReturn d [plain c 15] e :=
    retireSilent h (site 15) (siteListed 15) ad rfl rfl .t1 2 (regAddi 2 .zero .t1 0 rfl rfl)
  have stepF : BeforeReturn e [plain c 16] f :=
    retireSilentBranch h (site 16) (siteListed 16) ae rfl 290 (by decide) 232 (by decide)
      .t0 .t1 .different (word x) 2 (by (try dsimp only [e,d,b,a]); layout_reg) (by (try dsimp only [e]); layout_reg) rfl
  have two : (x = 1 ∨ x = 2) ↔ Test.different.taken (word x) 2 = false := by
    simp only [Test.taken, decide_eq_false_iff_not, ne_eq, ← BitVec.toNat_inj, sized small,
      show (2 : Address).toNat = 2 by decide]
    omega
  obtain ⟨yes,no⟩ := branchResult af two
  refine ⟨f, stepA.join (stepB.join (stepD.join (stepE.join stepF))), ?_, fun ok => ⟨yes ok, ?_⟩, no⟩
  · simp only [f,e,memory_branchAt,memory_writeAt,md]
  · unfold live17 live12
    dsimp only [f,e]
    layout_reg
    exact rd

end Quic.Layout.RISCV64
