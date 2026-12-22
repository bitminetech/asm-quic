import Proofs.QuicKeyUpdateARM64Memory
import Proofs.QuicKeyUpdateARM64Launch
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


open Quic.NextRxKeys.ARM64 (putPair)
open Quic.ExpandLabel (collect)

def txLog (base c a : Address) : List Event :=
  [⟨base+392,4,[(.read,c+16,8)]⟩,⟨base+396,4,[]⟩,⟨base+400,4,[]⟩,
   ⟨base+404,4,[]⟩,⟨base+408,4,[]⟩,⟨base+412,4,[]⟩,
   ⟨base+416,4,[(.read,c+1688,16)]⟩,⟨base+420,4,[(.write,a,16)]⟩,
   ⟨base+424,4,[]⟩,⟨base+428,4,[]⟩,⟨base+432,4,[]⟩]

theorem select (e : Entry base s) (r : Resident base s t) :
    (if ConditionHolds .EQ (AddWithCarry64 ((t.mem.read64 (reg t 19+16)).setWidth 64) (~~~0#64) true).2
     then reg t 19+1832 else reg t 19+1832+32) = ownSlot (pointers base s) s.mem.read8 := by
  rw [r.roleEq e,wordRead,r.owner,BitVec.add_assoc]
  change (if ConditionHolds .EQ (AddWithCarry64 ((role (pointers base s) s.mem.read8).setWidth 64) (~~~0#64) true).2
     then reg s 19+1832 else reg s 19+(1832+32)) = _
  unfold ownSlot
  rcases e.allowed with h|h <;> rw [h] <;> rfl

theorem txPath (e : Entry base s) (r : Resident base s t) (pc98 : t.pc = base+392)
    (space : reg t 21 = reg s 19+1336) :
    ∃ u, Path base t (txLog base (reg s 19) (inner s)) u ∧
      Outside (bottom s) 1824 t.mem.read8 u.mem.read8 ∧ ReadyTx base s u ∧
      reg u 21 = reg s 19+1336 ∧ collect u.mem.read8 (inner s) 16 = collect u.mem.read8 (hp s) 16 := by
  have code := r.image e
  have rr : t.mem.canRead (reg t 19+16) 8 = true := by
    rw [r.owner];exact r.keep.readable _ _ e.roleRead
  have rd0 : t.mem.canRead (reg t 21+352) 8 = true := by
    rw [hpLocation space]
    apply r.keep.readable
    simpa [offset,hp] using e.hpRead 0 (by decide)
  have rd1 : t.mem.canRead (reg t 21+352+8) 8 = true := by
    rw [hpLocation space];exact r.keep.readable _ _ (e.hpRead 1 (by decide))
  have wr0 : t.mem.canWrite t.sp 8 = true := by
    rw [r.sp,Quic.MessageHash.ARM64.writable r.keep]
    simpa [offset] using e.workWrite 0 8 (by decide)
  have wr1 : t.mem.canWrite (t.sp+8) 8 = true := by
    rw [r.sp,Quic.MessageHash.ARM64.writable r.keep];exact e.workWrite 8 8 (by decide)
  let v98 := t
  have p98 := one (s:=v98) (k:=98) code (by decide) pc98 r.live dec98 (op98_eq _ v98 rr)
  let v99 := op98 v98
  have pc99 : v99.pc = base+396 := by
    change v98.pc+(4) = _
    rw [pc98,BitVec.add_assoc];rfl
  have p99 := one (s:=v99) (k:=99) code (by decide) pc99 r.live dec99 (op99_eq _ v99)
  let v100 := op99 v99
  have pc100 : v100.pc = base+400 := by
    change v99.pc+(4) = _
    rw [pc99,BitVec.add_assoc];rfl
  have p100 := one (s:=v100) (k:=100) code (by decide) pc100 r.live dec100 (op100_eq _ v100)
  let v101 := op100 v100
  have pc101 : v101.pc = base+404 := by
    change v100.pc+(4) = _
    rw [pc100,BitVec.add_assoc];rfl
  have p101 := one (s:=v101) (k:=101) code (by decide) pc101 r.live dec101 (op101_eq _ v101)
  let v102 := op101 v101
  have pc102 : v102.pc = base+408 := by
    change v101.pc+(4) = _
    rw [pc101,BitVec.add_assoc];rfl
  have p102 := one (s:=v102) (k:=102) code (by decide) pc102 r.live dec102 (op102_eq _ v102)
  let v103 := op102 v102
  have pc103 : v103.pc = base+412 := by
    change v102.pc+(4) = _
    rw [pc102,BitVec.add_assoc];rfl
  have p103 := one (s:=v103) (k:=103) code (by decide) pc103 r.live dec103 (op103_eq _ v103)
  let v104 := op103 v103
  have pc104 : v104.pc = base+416 := by
    change v103.pc+(4) = _
    rw [pc103,BitVec.add_assoc];rfl
  have p104 := one (s:=v104) (k:=104) code (by decide) pc104 r.live dec104 (op104_eq _ v104 rd0 rd1)
  let v105 := op104 v104
  have pc105 : v105.pc = base+420 := by
    change v104.pc+(4) = _
    rw [pc104,BitVec.add_assoc];rfl
  have p105 := one (s:=v105) (k:=105) code (by decide) pc105 r.live dec105 (op105_eq _ v105 (r.align e) wr0 wr1)
  let v106 := op105 v105
  have data : v106.mem = putPair t.mem (hp s) (inner s) := by
    change putPair t.mem (reg t 21+352) t.sp = _
    rw [hpLocation space,r.sp]
  obtain ⟨stable,out,saved⟩ := r.saveHP e data rfl rfl rfl
  have pc106 : v106.pc = base+424 := by
    change v105.pc+(4) = _
    rw [pc105,BitVec.add_assoc];rfl
  have p106 := one (s:=v106) (k:=106) (stable.image e) (by decide) pc106 r.live dec106 (op106_eq _ v106)
  let v107 := op106 v106
  have pc107 : v107.pc = base+428 := by
    change v106.pc+(4) = _
    rw [pc106,BitVec.add_assoc];rfl
  have p107 := one (s:=v107) (k:=107) (stable.image e) (by decide) pc107 r.live dec107 (op107_eq _ v107)
  let v108 := op107 v107
  have pc108 : v108.pc = base+432 := by
    change v107.pc+(4) = _
    rw [pc107,BitVec.add_assoc];rfl
  have p108 := one (s:=v108) (k:=108) (stable.image e) (by decide) pc108 r.live dec108 (op108_eq _ v108)
  let v109 := op108 v108
  refine ⟨v109,?_,out,⟨stable.move rfl rfl rfl rfl,?_,?_,?_⟩,space,saved⟩
  · have h := p98.trans (p99.trans (p100.trans (p101.trans (p102.trans (p103.trans (p104.trans (p105.trans (p106.trans (p107.trans (p108))))))))))
    change Path base t (txLog base (reg s 19) (inner s)) v109
    unfold txLog
    rw [← r.sp,show reg s 19+1688 = reg t 21+352 from (hpLocation space).symm,← r.owner]
    exact h
  · change v108.pc+(-18512) = _
    rw [pc108,BitVec.add_assoc,childPC,BitVec.sub_eq_add_neg];rfl
  · change v108.pc+4 = _
    rw [pc108,BitVec.add_assoc];rfl
  · have eq : reg v109 0 = ownSlot (pointers base s) s.mem.read8 := select e r
    change Quic.DeriveKeys.Args.mk (reg v109 0) (reg t 21+320) (childPC base+4782) = _
    rw [eq,space,BitVec.add_assoc];rfl

end Quic.KeyUpdate.ARM64
