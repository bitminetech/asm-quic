import Proofs.QuicKeyUpdateARM64Headers
namespace Quic.KeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base delta a p : Address} {s t u v : State} {os : OS}



open Quic.NextRxKeys.ARM64 (wordRead)
variable {x y : State} {d : Side} {ra : Address}


def saveLog (base a : Address) : List Event :=
  [⟨base+32,4,[]⟩,
   ⟨base+36,4,[]⟩,
   ⟨base+40,4,[]⟩,
   ⟨base+44,4,[]⟩,
   ⟨base+48,4,[(.write,a+128,8)]⟩,
   ⟨base+52,4,[]⟩,
   ⟨base+56,4,[(.write,a+136,8)]⟩,
   ⟨base+60,4,[]⟩,
   ⟨base+64,4,[]⟩,
   ⟨base+68,4,[]⟩,
   ⟨base+72,4,[]⟩,
   ⟨base+76,4,[]⟩]

theorem savePath (e : Entry base s) (r : Resident base s t)
    (pc8 : t.pc = base+32) :
    ∃ u, Path base t (saveLog base (inner s)) u ∧ Outside (bottom s) 1824 t.mem.read8 u.mem.read8 ∧
      CopyArgs base s u (reg s 19+1608) 1944 48 (base+80) ∧ reg u 21 = reg s 19+1336 := by
  have code := r.image e
  let v8 := t
  have p8 := one (s:=v8) (k:=8) code (by decide) pc8 r.live dec8 (op8_eq _ v8)
  let v9 := op8 v8
  have pc9 : v9.pc = base+36 := by
    change v8.pc+4 = _
    rw [pc8,BitVec.add_assoc];rfl
  have p9 := one (s:=v9) (k:=9) code (by decide) pc9 r.live dec9 (op9_eq _ v9)
  let v10 := op9 v9
  have pc10 : v10.pc = base+40 := by
    change v9.pc+4 = _
    rw [pc9,BitVec.add_assoc];rfl
  have p10 := one (s:=v10) (k:=10) code (by decide) pc10 r.live dec10 (op10_eq _ v10)
  let v11 := op10 v10
  have pc11 : v11.pc = base+44 := by
    change v10.pc+4 = _
    rw [pc10,BitVec.add_assoc];rfl
  have p11 := one (s:=v11) (k:=11) code (by decide) pc11 r.live dec11 (op11_eq _ v11)
  let v12 := op11 v11
  have pc12 : v12.pc = base+48 := by
    change v11.pc+4 = _
    rw [pc11,BitVec.add_assoc];rfl
  have p12 := one (s:=v12) (k:=12) code (by decide) pc12 r.live dec12 (op12_eq _ v12 (r.align e) (r.writeLength e))
  let v13 := op12 v12
  obtain ⟨r1,f1⟩ := r.store (u:=v13) (a:=t.sp+128) (z:=(reg v12 2).setWidth 64) e (.inl (by rw [r.sp])) rfl rfl rfl rfl
  have pc13 : v13.pc = base+52 := by
    change v12.pc+4 = _
    rw [pc12,BitVec.add_assoc];rfl
  have p13 := one (s:=v13) (k:=13) (r1.image e) (by decide) pc13 r.live dec13 (op13_eq _ v13)
  let v14 := op13 v13
  have pc14 : v14.pc = base+56 := by
    change v13.pc+4 = _
    rw [pc13,BitVec.add_assoc];rfl
  have p14 := one (s:=v14) (k:=14) (r1.image e) (by decide) pc14 r.live dec14 (op14_eq _ v14 (r1.align e) (r1.writeCursor e))
  let v15 := op14 v14
  obtain ⟨r2,f2⟩ := r1.store (u:=v15) (a:=t.sp+136) (z:=(reg v14 2).setWidth 64) e (.inr (by rw [r.sp])) rfl rfl rfl rfl
  have pc15 : v15.pc = base+60 := by
    change v14.pc+4 = _
    rw [pc14,BitVec.add_assoc];rfl
  have p15 := one (s:=v15) (k:=15) (r2.image e) (by decide) pc15 r.live dec15 (op15_eq _ v15)
  let v16 := op15 v15
  have pc16 : v16.pc = base+64 := by
    change v15.pc+4 = _
    rw [pc15,BitVec.add_assoc];rfl
  have p16 := one (s:=v16) (k:=16) (r2.image e) (by decide) pc16 r.live dec16 (op16_eq _ v16)
  let v17 := op16 v16
  have pc17 : v17.pc = base+68 := by
    change v16.pc+4 = _
    rw [pc16,BitVec.add_assoc];rfl
  have skip : op17 v17 = {v17 with pc := v17.pc+4} := by
    have aligned : reg v16 2 &&& 7#64 = 0 := by
      change ((reg t 19+1944) ||| (reg t 19+1336+272)) &&& 7#64 = 0
      rw [r.owner,BitVec.add_assoc];exact saveAligned e
    simp only [op17,v17,op16,ConditionHolds,aligned]
    rfl
  have p17 := one (s:=v17) (k:=17) (r2.image e) (by decide) pc17 r.live dec17 ((op17_eq _ v17).trans skip)
  let v18 := {v17 with pc := v17.pc+4}
  have pc18 : v18.pc = base+72 := by
    change v17.pc+4 = _
    rw [pc17,BitVec.add_assoc];rfl
  have p18 := one (s:=v18) (k:=18) (r2.image e) (by decide) pc18 r.live dec18 (op18_eq _ v18)
  let v19 := op18 v18
  have pc19 : v19.pc = base+76 := by
    change v18.pc+4 = _
    rw [pc18,BitVec.add_assoc];rfl
  have p19 := one (s:=v19) (k:=19) (r2.image e) (by decide) pc19 r.live dec19 (op19_eq _ v19)
  let v20 := op19 v19
  refine ⟨v20,?_,f1.trans f2,⟨r2.move rfl rfl rfl rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [← r.sp]
    exact p8.trans (p9.trans (p10.trans (p11.trans (p12.trans (p13.trans (p14.trans (p15.trans (p16.trans (p17.trans (p18.trans (p19)))))))))))
  · change v19.pc+(-21260) = _
    rw [pc19,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  · change v19.pc+4 = _
    rw [pc19,BitVec.add_assoc];rfl
  · change reg t 19+1336+272 = _
    rw [r.owner,BitVec.add_assoc];rfl
  · change reg t 19+1944 = _
    rw [r.owner];rfl
  · change t.sp+128 = _
    rw [r.sp]
  · change ((t.mem.write64 (t.sp+128) 48).write64 (t.sp+136) (reg v14 2)).read64 (inner s+128) = _
    rw [r.sp,amount];rfl
  · change reg t 19+1336 = _
    rw [r.owner]


end Quic.KeyUpdate.ARM64
