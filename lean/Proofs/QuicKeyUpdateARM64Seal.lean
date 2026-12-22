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


open Quic.ExpandLabel (collect collect_eq)

theorem scratchKeep (m : Memory) (a z : Address) :
    collect ((m.write64 (a+128) 32).write64 (a+136) z).read8 a 32 = collect m.read8 a 32 := by
  apply collect_eq
  intro i hi
  have same : ((m.write64 (a+128) 32).write64 (a+136) z).cells (offset a i) = m.cells (offset a i) := by
    rw [write64_outside,write64_outside]
    · intro j hj eq
      change offset a i = offset a 128 + BitVec.ofNat 64 j at eq
      rw [addOffset] at eq
      have := Quic.MessageHash.offsetInj (by omega) (by omega) eq
      omega
    · intro j hj eq
      change offset a i = offset a 136 + BitVec.ofNat 64 j at eq
      rw [addOffset] at eq
      have := Quic.MessageHash.offsetInj (by omega) (by omega) eq
      omega
  change ((m.write64 (a+128) 32).write64 (a+136) z).read8 (offset a i) = m.read8 (offset a i)
  simp only [Memory.read8,same]

def sealLog (base a : Address) : List Event :=
  [⟨base+280,4,[]⟩,
   ⟨base+284,4,[]⟩,
   ⟨base+288,4,[]⟩,
   ⟨base+292,4,[(.write,a+128,8)]⟩,
   ⟨base+296,4,[]⟩,
   ⟨base+300,4,[(.write,a+136,8)]⟩,
   ⟨base+304,4,[]⟩,
   ⟨base+308,4,[]⟩,
   ⟨base+312,4,[]⟩,
   ⟨base+316,4,[]⟩,
   ⟨base+320,4,[]⟩]

theorem sealPath (e : Entry base s) (r : Resident base s t)
    (pc70 : t.pc = base+280)
    (ptr : reg t 23 = KeyUpdate.slot (pointers base s) d) :
    ∃ u, Path base t (sealLog base (inner s)) u ∧ Outside (bottom s) 1824 t.mem.read8 u.mem.read8 ∧
      collect u.mem.read8 (inner s) 32 = collect t.mem.read8 (inner s) 32 ∧
      CopyArgs base s u (inner s) d.slot 32 (base+324) ∧ reg u 21 = reg t 21 ∧ reg u 22 = reg t 22 := by
  have code := r.image e
  let v70 := t
  have p70 := one (s:=v70) (k:=70) code (by decide) pc70 r.live dec70 (op70_eq _ v70)
  let v71 := op70 v70
  have pc71 : v71.pc = base+284 := by
    change v70.pc+4 = _
    rw [pc70,BitVec.add_assoc];rfl
  have p71 := one (s:=v71) (k:=71) code (by decide) pc71 r.live dec71 (op71_eq _ v71)
  let v72 := op71 v71
  have pc72 : v72.pc = base+288 := by
    change v71.pc+4 = _
    rw [pc71,BitVec.add_assoc];rfl
  have p72 := one (s:=v72) (k:=72) code (by decide) pc72 r.live dec72 (op72_eq _ v72)
  let v73 := op72 v72
  have pc73 : v73.pc = base+292 := by
    change v72.pc+4 = _
    rw [pc72,BitVec.add_assoc];rfl
  have p73 := one (s:=v73) (k:=73) code (by decide) pc73 r.live dec73 (op73_eq _ v73 (r.align e) (r.writeLength e))
  let v74 := op73 v73
  obtain ⟨r1,f1⟩ := r.store (u:=v74) (a:=t.sp+128) (z:=(reg v73 2).setWidth 64) e (.inl (by rw [r.sp])) rfl rfl rfl rfl
  have pc74 : v74.pc = base+296 := by
    change v73.pc+4 = _
    rw [pc73,BitVec.add_assoc];rfl
  have p74 := one (s:=v74) (k:=74) (r1.image e) (by decide) pc74 r.live dec74 (op74_eq _ v74)
  let v75 := op74 v74
  have pc75 : v75.pc = base+300 := by
    change v74.pc+4 = _
    rw [pc74,BitVec.add_assoc];rfl
  have p75 := one (s:=v75) (k:=75) (r1.image e) (by decide) pc75 r.live dec75 (op75_eq _ v75 (r1.align e) (r1.writeCursor e))
  let v76 := op75 v75
  obtain ⟨r2,f2⟩ := r1.store (u:=v76) (a:=t.sp+136) (z:=(reg v75 2).setWidth 64) e (.inr (by rw [r.sp])) rfl rfl rfl rfl
  have pc76 : v76.pc = base+304 := by
    change v75.pc+4 = _
    rw [pc75,BitVec.add_assoc];rfl
  have p76 := one (s:=v76) (k:=76) (r2.image e) (by decide) pc76 r.live dec76 (op76_eq _ v76)
  let v77 := op76 v76
  have pc77 : v77.pc = base+308 := by
    change v76.pc+4 = _
    rw [pc76,BitVec.add_assoc];rfl
  have p77 := one (s:=v77) (k:=77) (r2.image e) (by decide) pc77 r.live dec77 (op77_eq _ v77)
  let v78 := op77 v77
  have pc78 : v78.pc = base+312 := by
    change v77.pc+4 = _
    rw [pc77,BitVec.add_assoc];rfl
  have skip : op78 v78 = {v78 with pc := v78.pc+4} := by
    have aligned : reg v77 2 &&& 7#64 = 0 := by
      change (reg t 23 ||| (t.sp+0)) &&& 7#64 = 0
      rw [ptr,show t.sp+0 = t.sp from BitVec.add_zero _,r.sp];exact secretAligned e d
    simp only [op78,v78,op77,ConditionHolds,aligned]
    rfl
  have p78 := one (s:=v78) (k:=78) (r2.image e) (by decide) pc78 r.live dec78 ((op78_eq _ v78).trans skip)
  let v79 := {v78 with pc := v78.pc+4}
  have pc79 : v79.pc = base+316 := by
    change v78.pc+4 = _
    rw [pc78,BitVec.add_assoc];rfl
  have p79 := one (s:=v79) (k:=79) (r2.image e) (by decide) pc79 r.live dec79 (op79_eq _ v79)
  let v80 := op79 v79
  have pc80 : v80.pc = base+320 := by
    change v79.pc+4 = _
    rw [pc79,BitVec.add_assoc];rfl
  have p80 := one (s:=v80) (k:=80) (r2.image e) (by decide) pc80 r.live dec80 (op80_eq _ v80)
  let v81 := op80 v80
  refine ⟨v81,?_,f1.trans f2,?_,⟨r2.move rfl rfl rfl rfl,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [← r.sp]
    exact p70.trans (p71.trans (p72.trans (p73.trans (p74.trans (p75.trans (p76.trans (p77.trans (p78.trans (p79.trans (p80))))))))))
  · rw [← r.sp]
    exact scratchKeep t.mem t.sp (reg v75 2)
  · change v80.pc+(-21504) = _
    rw [pc80,BitVec.add_assoc,copyPC,BitVec.sub_eq_add_neg];rfl
  · change v80.pc+4 = _
    rw [pc80,BitVec.add_assoc];rfl
  · change t.sp+0 = inner s
    rw [show t.sp+0 = t.sp from BitVec.add_zero _,r.sp]
  · exact ptr
  · change t.sp+128 = _
    rw [r.sp]
  · change ((t.mem.write64 (t.sp+128) 32).write64 (t.sp+136) (reg v75 2)).read64 (inner s+128) = _
    rw [r.sp,amount];rfl
  · exact ⟨rfl,rfl⟩


end Quic.KeyUpdate.ARM64
