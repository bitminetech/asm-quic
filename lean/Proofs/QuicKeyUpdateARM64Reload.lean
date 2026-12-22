import Proofs.QuicKeyUpdateARM64Memory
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

def reloadLog (base c a : Address) : List Event :=
  [⟨base+436,4,[(.read,a,16)]⟩,⟨base+440,4,[(.write,c+1688,16)]⟩,⟨base+444,4,[]⟩]

theorem reloadPath (e : Entry base s) (r : Resident base s t) (pc109 : t.pc = base+436)
    (space : reg t 21 = reg s 19+1336) :
    ∃ u, Path base t (reloadLog base (reg s 19) (inner s)) u ∧
      Change (bottom s) 1824 (pointers base s) 1688 16 t.mem.read8 u.mem.read8 ∧
      ReadyNext base s u ∧ collect u.mem.read8 (hp s) 16 = collect t.mem.read8 (inner s) 16 := by
  have code := r.image e
  have wr0 : t.mem.canWrite (reg t 21+352) 8 = true := by
    rw [hpLocation space,Quic.MessageHash.ARM64.writable r.keep]
    simpa [offset,hp] using e.hpWrite 0 (by decide)
  have wr1 : t.mem.canWrite (reg t 21+352+8) 8 = true := by
    rw [hpLocation space,Quic.MessageHash.ARM64.writable r.keep];exact e.hpWrite 1 (by decide)
  have rd0 : t.mem.canRead t.sp 8 = true := by
    rw [r.sp];apply r.keep.readable
    simpa [offset] using e.workRead 0 8 (by decide)
  have rd1 : t.mem.canRead (t.sp+8) 8 = true := by
    rw [r.sp];exact r.keep.readable _ _ (e.workRead 8 8 (by decide))
  let v109 := t
  have p109 := one (s:=v109) (k:=109) code (by decide) pc109 r.live dec109 (op109_eq _ v109 (r.align e) rd0 rd1)
  let v110 := op109 v109
  have pc110 : v110.pc = base+440 := by
    change v109.pc+(4) = _
    rw [pc109,BitVec.add_assoc];rfl
  have p110 := one (s:=v110) (k:=110) code (by decide) pc110 r.live dec110 (op110_eq _ v110 wr0 wr1)
  let v111 := op110 v110
  have data : v111.mem = putPair t.mem (inner s) (hp s) := by
    change putPair t.mem t.sp (reg t 21+352) = _
    rw [hpLocation space,r.sp]
  obtain ⟨stable,out,hpEq⟩ := r.restoreHP e data rfl rfl rfl
  have pc111 : v111.pc = base+444 := by
    change v110.pc+(4) = _
    rw [pc110,BitVec.add_assoc];rfl
  have p111 := one (s:=v111) (k:=111) (stable.image e) (by decide) pc111 r.live dec111 (op111_eq _ v111)
  let v112 := op111 v111
  refine ⟨v112,?_,out,⟨stable.move rfl rfl rfl rfl,?_,?_,?_⟩,hpEq⟩
  · unfold reloadLog
    rw [← r.sp,show reg s 19+1688 = reg t 21+352 from (hpLocation space).symm]
    exact p109.trans (p110.trans (p111))
  · change v111.pc+(-588) = _
    rw [pc111,BitVec.add_assoc,nextPC,BitVec.sub_eq_add_neg];rfl
  · change v111.pc+4 = _
    rw [pc111,BitVec.add_assoc];rfl
  · change Quic.NextRxKeys.Args.mk (reg t 19) (nextPC base+17343)
      (Quic.NextRxKeys.ARM64.childPC (nextPC base)+4782) (t.sp-176) = _
    simp only [r.owner,r.sp,nextPC,Quic.NextRxKeys.ARM64.childPC,nextArgs,pointers,childPC,
      BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

end Quic.KeyUpdate.ARM64
