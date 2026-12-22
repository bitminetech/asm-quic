import Proofs.QuicNextRxKeysARM64Second
namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS}


theorem roleSpan (e : Entry base s) : Quic.ExpandLabel.Span (bottom s) 1680 ((pointers base s).conn+16) 8 :=
  Quic.DeriveKeys.slice (i:=16) e.inputs.connection (by decide) (by decide) (by decide)

theorem selected (e : Entry base s) :
    ConditionHolds .EQ (AddWithCarry64 ((saves s 6).read64 (reg s 19+16)) (~~~0#64) true).2 =
      decide (role (pointers base s) s.mem.read8 = 0) := by
  have same : (saves s 6).read64 (reg s 19+16) = s.mem.read64 (reg s 19+16) := by
    apply read64_agrees
    intro i hi
    apply savedAway _ _ (by decide)
    rintro j hj eq
    have far := (off e).mpr ((roleSpan e).away hi)
    rw [show atByte ((pointers base s).conn+16) i = offset (stack s) j from eq] at far
    exact slotBusy e hj far
  rw [same,role,← wordRead]
  change ConditionHolds .EQ _ = decide (s.mem.read64 (reg s 19+16) = 0)
  rcases e.allowed with h|h <;> rw [h] <;> decide +kernel

def rxLog (base conn : Address) : List Event :=
  [⟨base+28,4,[]⟩,⟨base+32,4,[(.read,conn+16,8)]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩,⟨base+44,4,[]⟩,⟨base+48,4,[]⟩,⟨base+52,4,[]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[]⟩,⟨base+68,4,[]⟩,⟨base+72,4,[]⟩,⟨base+76,4,[]⟩]

theorem rxPath (e : Entry base s) :
    ∃ u, Path base (saving base s 6) (rxLog base (reg s 19)) u ∧ First base s u := by
  have code := saveImage e 6 (by decide)
  have keep := (prefixPath e).keeps
  let v7 := saving base s 6
  have pc7 : v7.pc = base+28 := rfl
  have p7 := one (s:=v7) (k:=7) code (by decide) pc7 e.live dec7 (op7_eq _ _)
  let v8 := op7 v7
  have pc8 : v8.pc = base+32 := by
    change v7.pc+4 = _
    rw [pc7,BitVec.add_assoc];rfl
  have p8 := one (s:=v8) (k:=8) code (by decide) pc8 e.live dec8 (op8_eq _ _ (keep.readable _ _ e.roleRead))
  let v9 := op8 v8
  have pc9 : v9.pc = base+36 := by
    change v8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=v9) (k:=9) code (by decide) pc9 e.live dec9 (op9_eq _ _)
  let v10 := op9 v9
  have pc10 : v10.pc = base+40 := by
    change v9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=v10) (k:=10) code (by decide) pc10 e.live dec10 (op10_eq _ _)
  let v11 := op10 v10
  have pc11 : v11.pc = base+44 := by
    change v10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=v11) (k:=11) code (by decide) pc11 e.live dec11 (op11_eq _ _)
  let v12 := op11 v11
  have pc12 : v12.pc = base+48 := by
    change v11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have p12 := one (s:=v12) (k:=12) code (by decide) pc12 e.live dec12 (op12_eq _ _)
  let v13 := op12 v12
  have pc13 : v13.pc = base+52 := by
    change v12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=v13) (k:=13) code (by decide) pc13 e.live dec13 (op13_eq _ _)
  let v14 := op13 v13
  have pc14 : v14.pc = base+56 := by
    change v13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=v14) (k:=14) code (by decide) pc14 e.live dec14 (op14_eq _ _)
  let v15 := op14 v14
  have pc15 : v15.pc = base+60 := by
    change v14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=v15) (k:=15) code (by decide) pc15 e.live dec15 (op15_eq _ _)
  let v16 := op15 v15
  have pc16 : v16.pc = base+64 := by
    change v15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have p16 := one (s:=v16) (k:=16) code (by decide) pc16 e.live dec16 (op16_eq _ _)
  let v17 := op16 v16
  have pc17 : v17.pc = base+68 := by
    change v16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  have p17 := one (s:=v17) (k:=17) code (by decide) pc17 e.live dec17 (op17_eq _ _)
  let v18 := op17 v17
  have pc18 : v18.pc = base+72 := by
    change v17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) code (by decide) pc18 e.live dec18 (op18_eq _ _)
  let v19 := op18 v18
  have pc19 : v19.pc = base+76 := by
    change v18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) code (by decide) pc19 e.live dec19 (op19_eq _ _)
  let u := op19 v19
  have same (a : Address) (f : free s a) : (saves s 6).cells a = s.mem.cells a := by
    apply savedAway s 6 (by decide)
    rintro i hi rfl
    exact slotBusy e hi f
  have sp : stack s - 80 = inner s := by rw [stack,BitVec.sub_sub];rfl
  refine ⟨u,p7.trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19)))))))))))),
    ⟨sp,e.live,rfl,keep,fun _ _ => rfl,fun a h => same a h.1⟩,?_,?_,?_,?_⟩
  · change v19.pc+(-18588) = base-18512
    rw [pc19,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · change v19.pc+4 = base+80
    rw [pc19,BitVec.add_assoc];rfl
  · change Quic.ExpandLabel.Args.mk
      (if ConditionHolds .EQ (AddWithCarry64 ((saves s 6).read64 (reg s 19+16)) (~~~0#64) true).2
        then reg s 19+1832+32 else reg s 19+1832) (v13.pc+17291) 7 0 0 32 (stack s-80) = _
    rw [selected e,pc13,sp,BitVec.add_assoc,BitVec.add_assoc]
    simp only [expand,source,decide_eq_true_eq];rfl
  · intro a far
    change (saves s 6).read8 a = _
    simp only [Memory.read8,same a ((off e).mpr far)]

def txLog (base : Address) : List Event := [⟨base+80,4,[]⟩,⟨base+84,4,[]⟩,⟨base+88,4,[]⟩]

theorem txPath (e : Entry base s) (h : Middle base s t) :
    ∃ u, Path base t (txLog base) u ∧ Second base s u := by
  have code := h.image e
  let v20 := t
  have pc20 : v20.pc = base+80 := h.pc
  have p20 := one (s:=v20) (k:=20) code (by decide) pc20 h.live dec20 (op20_eq _ _)
  let v21 := op20 v20
  have pc21 : v21.pc = base+84 := by
    change v20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=v21) (k:=21) code (by decide) pc21 h.live dec21 (op21_eq _ _)
  let v22 := op21 v21
  have pc22 : v22.pc = base+88 := by
    change v21.pc+4 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p22 := one (s:=v22) (k:=22) code (by decide) pc22 h.live dec22 (op22_eq _ _)
  refine ⟨op22 v22,p20.trans (p21.trans p22),
    ⟨h.sp,h.live,h.owner,h.keep,h.slots,h.cells⟩,?_,?_,?_,h.stage⟩
  · change v22.pc+(-18024) = base-17936
    rw [pc22,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · change v22.pc+4 = base+92
    rw [pc22,BitVec.add_assoc];rfl
  · change Quic.DeriveKeys.Args.mk t.sp (reg t 19+1896) (childPC base+4782) = _
    rw [h.sp,h.owner];rfl

end Quic.NextRxKeys.ARM64
