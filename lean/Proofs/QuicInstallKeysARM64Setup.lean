import Proofs.QuicInstallKeysARM64Grants
namespace Quic.InstallKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS} {k : Direction} {done : List UInt8}


theorem selected (e : Entry base s) :
    ConditionHolds .EQ (AddWithCarry64 ((saves s 6).read64 (reg s 19+16)) (~~~0#64) true).2 =
      decide (role (pointers base s) s.mem.read8 = 0) := by
  have same : (saves s 6).read64 (reg s 19+16) = s.mem.read64 (reg s 19+16) := by
    apply read64_agrees
    intro i hi
    apply savedAway _ _ (by decide)
    rintro j hj eq
    have far := (off e).mpr (e.inputs.role.away hi)
    rw [show atByte ((pointers base s).conn+16) i = offset (stack s) j from eq] at far
    exact slotBusy e hj far
  rw [same,role,← wordRead]
  change ConditionHolds .EQ _ = decide (s.mem.read64 (reg s 19+16) = 0)
  rcases e.allowed with h|h <;> rw [h] <;> decide +kernel

def rxLog (base conn : Address) : List Event :=
  [⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[(.read,conn+16,8)]⟩,⟨base+44,4,[]⟩,⟨base+48,4,[]⟩,⟨base+52,4,[]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩,⟨base+64,4,[]⟩]

theorem rxPath (e : Entry base s) :
    ∃ u, Path base (saving base s 6) (rxLog base (reg s 19)) u ∧ Ready base s u .rx [] := by
  have code := (start e).image e
  let v7 := (saving base s 6)
  have pc7 : v7.pc = base+28 := rfl
  have p7 := one (s:=v7) (k:=7) code (by decide) pc7 (start e).live dec7 (op7_eq _ _)
  let v8 := op7 v7
  have pc8 : v8.pc = base+32 := by
    change v7.pc+4 = _
    rw [pc7,BitVec.add_assoc];rfl
  have p8 := one (s:=v8) (k:=8) code (by decide) pc8 (start e).live dec8 (op8_eq _ _)
  let v9 := op8 v8
  have pc9 : v9.pc = base+36 := by
    change v8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=v9) (k:=9) code (by decide) pc9 (start e).live dec9 (op9_eq _ _)
  let v10 := op9 v9
  have pc10 : v10.pc = base+40 := by
    change v9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=v10) (k:=10) code (by decide) pc10 (start e).live dec10 (op10_eq _ _ ((start e).keep.readable _ _ e.roleRead))
  let v11 := op10 v10
  have pc11 : v11.pc = base+44 := by
    change v10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=v11) (k:=11) code (by decide) pc11 (start e).live dec11 (op11_eq _ _)
  let v12 := op11 v11
  have pc12 : v12.pc = base+48 := by
    change v11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have p12 := one (s:=v12) (k:=12) code (by decide) pc12 (start e).live dec12 (op12_eq _ _)
  let v13 := op12 v12
  have pc13 : v13.pc = base+52 := by
    change v12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=v13) (k:=13) code (by decide) pc13 (start e).live dec13 (op13_eq _ _)
  let v14 := op13 v13
  have pc14 : v14.pc = base+56 := by
    change v13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=v14) (k:=14) code (by decide) pc14 (start e).live dec14 (op14_eq _ _)
  let v15 := op14 v14
  have pc15 : v15.pc = base+60 := by
    change v14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=v15) (k:=15) code (by decide) pc15 (start e).live dec15 (op15_eq _ _)
  let v16 := op15 v15
  have pc16 : v16.pc = base+64 := by
    change v15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have p16 := one (s:=v16) (k:=16) code (by decide) pc16 (start e).live dec16 (op16_eq _ _)
  let u := op16 v16
  refine ⟨u,p7.trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16))))))))),
    (start e).move rfl rfl (start e).live,⟨?_,?_⟩,?_,?_,?_⟩
  · exact (address _ e.inputs.index).symm
  · change (if ConditionHolds .EQ (AddWithCarry64 ((saves s 6).read64 (reg s 19+16)) (~~~0#64) true).2
      then reg s 1 else reg s 2) = _
    rw [selected e]
    simp only [args,choose,decide_eq_true_eq];rfl
  · change v16.pc+(-17872) = base-17808
    rw [pc16,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · change v16.pc+4 = base+68
    rw [pc16,BitVec.add_assoc];rfl
  · change Quic.DeriveKeys.Args.mk
      (if ConditionHolds .EQ (AddWithCarry64 ((saves s 6).read64 (reg s 19+16)) (~~~0#64) true).2
        then reg s 2 else reg s 1) (reg s 19 + reg s 0 * 496 + 344 + 272) (childPC base+4782) = _
    rw [selected e]
    simp only [args,choose,decide_eq_true_eq,address _ e.inputs.index]
    rfl

def txLog (base : Address) : List Event := [⟨base+68,4,[]⟩,⟨base+72,4,[]⟩,⟨base+76,4,[]⟩]

theorem txPath (e : Entry base s) (h : Returned base s t .rx done) :
    ∃ u, Path base t (txLog base) u ∧ Ready base s u .tx done := by
  have code := h.image e
  have pc17 : t.pc = base+68 := h.pc
  have p17 := one (s:=t) (k:=17) code (by decide) pc17 h.live dec17 (op17_eq _ _)
  let v18 := op17 t
  have pc18 : v18.pc = base+72 := by
    change t.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) code (by decide) pc18 h.live dec18 (op18_eq _ _)
  let v19 := op18 v18
  have pc19 : v19.pc = base+76 := by
    change v18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) code (by decide) pc19 h.live dec19 (op19_eq _ _)
  refine ⟨op19 v19,p17.trans (p18.trans p19),h.move rfl rfl h.live,⟨h.space,h.tx⟩,?_,?_,?_⟩
  · change v19.pc+(-17884) = base-17808
    rw [pc19,BitVec.add_assoc,BitVec.sub_eq_add_neg];rfl
  · change v19.pc+4 = base+80
    rw [pc19,BitVec.add_assoc];rfl
  · change Quic.DeriveKeys.Args.mk (reg t 23) (reg t 21+320) (childPC base+4782) = _
    rw [h.tx,h.space];rfl

end Quic.InstallKeys.ARM64
