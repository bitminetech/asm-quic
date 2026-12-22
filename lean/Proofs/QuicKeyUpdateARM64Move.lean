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


def moveLog (base a : Address) : List Event :=
  [⟨base+80,4,[(.read,a+136,8)]⟩,
   ⟨base+84,4,[]⟩,
   ⟨base+136,4,[]⟩,
   ⟨base+140,4,[]⟩,
   ⟨base+144,4,[]⟩,
   ⟨base+148,4,[(.write,a+128,8)]⟩,
   ⟨base+152,4,[]⟩,
   ⟨base+156,4,[(.write,a+136,8)]⟩,
   ⟨base+160,4,[]⟩,
   ⟨base+164,4,[]⟩,
   ⟨base+168,4,[]⟩,
   ⟨base+172,4,[]⟩,
   ⟨base+176,4,[]⟩]

theorem movePath (e : Entry base s) (r : Resident base s t)
    (pc20 : t.pc = base+80) (space : reg t 21 = reg s 19+1336) :
    ∃ u, Path base t (moveLog base (inner s)) u ∧ Outside (bottom s) 1824 t.mem.read8 u.mem.read8 ∧
      CopyArgs base s u (reg s 19+1896) 1608 48 (base+180) ∧ reg u 21 = reg s 19+1336 := by
  have code := r.image e
  let v20 := t
  have p20 := one (s:=v20) (k:=20) code (by decide) pc20 r.live dec20 (op20_eq _ v20 (r.align e) (r.readCursor e))
  let v21 := op20 v20
  have pc21 : v21.pc = base+84 := by
    change v20.pc+4 = _
    rw [pc20,BitVec.add_assoc];rfl
  have p21 := one (s:=v21) (k:=21) code (by decide) pc21 r.live dec21 (op21_eq _ v21)
  let v34 := op21 v21
  have pc34 : v34.pc = base+136 := by
    change v21.pc+52 = _
    rw [pc21,BitVec.add_assoc];rfl
  have p34 := one (s:=v34) (k:=34) code (by decide) pc34 r.live dec34 (op34_eq _ v34)
  let v35 := op34 v34
  have pc35 : v35.pc = base+140 := by
    change v34.pc+4 = _
    rw [pc34,BitVec.add_assoc];rfl
  have p35 := one (s:=v35) (k:=35) code (by decide) pc35 r.live dec35 (op35_eq _ v35)
  let v36 := op35 v35
  have pc36 : v36.pc = base+144 := by
    change v35.pc+4 = _
    rw [pc35,BitVec.add_assoc];rfl
  have p36 := one (s:=v36) (k:=36) code (by decide) pc36 r.live dec36 (op36_eq _ v36)
  let v37 := op36 v36
  have pc37 : v37.pc = base+148 := by
    change v36.pc+4 = _
    rw [pc36,BitVec.add_assoc];rfl
  have p37 := one (s:=v37) (k:=37) code (by decide) pc37 r.live dec37 (op37_eq _ v37 (r.align e) (r.writeLength e))
  let v38 := op37 v37
  obtain ⟨r1,f1⟩ := r.store (u:=v38) (a:=t.sp+128) (z:=(reg v37 2).setWidth 64) e (.inl (by rw [r.sp])) rfl rfl rfl rfl
  have pc38 : v38.pc = base+152 := by
    change v37.pc+4 = _
    rw [pc37,BitVec.add_assoc];rfl
  have p38 := one (s:=v38) (k:=38) (r1.image e) (by decide) pc38 r.live dec38 (op38_eq _ v38)
  let v39 := op38 v38
  have pc39 : v39.pc = base+156 := by
    change v38.pc+4 = _
    rw [pc38,BitVec.add_assoc];rfl
  have p39 := one (s:=v39) (k:=39) (r1.image e) (by decide) pc39 r.live dec39 (op39_eq _ v39 (r1.align e) (r1.writeCursor e))
  let v40 := op39 v39
  obtain ⟨r2,f2⟩ := r1.store (u:=v40) (a:=t.sp+136) (z:=(reg v39 2).setWidth 64) e (.inr (by rw [r.sp])) rfl rfl rfl rfl
  have pc40 : v40.pc = base+160 := by
    change v39.pc+4 = _
    rw [pc39,BitVec.add_assoc];rfl
  have p40 := one (s:=v40) (k:=40) (r2.image e) (by decide) pc40 r.live dec40 (op40_eq _ v40)
  let v41 := op40 v40
  have pc41 : v41.pc = base+164 := by
    change v40.pc+4 = _
    rw [pc40,BitVec.add_assoc];rfl
  have p41 := one (s:=v41) (k:=41) (r2.image e) (by decide) pc41 r.live dec41 (op41_eq _ v41)
  let v42 := op41 v41
  have pc42 : v42.pc = base+168 := by
    change v41.pc+4 = _
    rw [pc41,BitVec.add_assoc];rfl
  have skip : op42 v42 = {v42 with pc := v42.pc+4} := by
    have aligned : reg v41 2 &&& 7#64 = 0 := by
      change ((reg t 21+272) ||| (reg t 19+1896)) &&& 7#64 = 0
      rw [space,r.owner,BitVec.add_assoc];exact moveAligned e
    simp only [op42,v42,op41,ConditionHolds,aligned]
    rfl
  have p42 := one (s:=v42) (k:=42) (r2.image e) (by decide) pc42 r.live dec42 ((op42_eq _ v42).trans skip)
  let v43 := {v42 with pc := v42.pc+4}
  have pc43 : v43.pc = base+172 := by
    change v42.pc+4 = _
    rw [pc42,BitVec.add_assoc];rfl
  have p43 := one (s:=v43) (k:=43) (r2.image e) (by decide) pc43 r.live dec43 (op43_eq _ v43)
  let v44 := op43 v43
  have pc44 : v44.pc = base+176 := by
    change v43.pc+4 = _
    rw [pc43,BitVec.add_assoc];rfl
  have p44 := one (s:=v44) (k:=44) (r2.image e) (by decide) pc44 r.live dec44 (op44_eq _ v44)
  let v45 := op44 v44
  refine ⟨v45,?_,f1.trans f2,⟨r2.move rfl rfl rfl rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [← r.sp]
    exact p20.trans (p21.trans (p34.trans (p35.trans (p36.trans (p37.trans (p38.trans (p39.trans (p40.trans (p41.trans (p42.trans (p43.trans (p44))))))))))))
  · change v44.pc+(-21360) = _
    rw [pc44,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  · change v44.pc+4 = _
    rw [pc44,BitVec.add_assoc];rfl
  · change reg t 19+1896 = _
    rw [r.owner]
  · change reg t 21+272 = _
    rw [space,BitVec.add_assoc];rfl
  · change t.sp+128 = _
    rw [r.sp]
  · change ((t.mem.write64 (t.sp+128) 48).write64 (t.sp+136) (reg v39 2)).read64 (inner s+128) = _
    rw [r.sp,amount];rfl
  · exact space


end Quic.KeyUpdate.ARM64
