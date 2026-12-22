import Proofs.QuicKeyUpdateARM64Counters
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



def endLog (base c a : Address) : List Event :=
  [⟨base+448,4,[(.read,c+1992,8)]⟩,⟨base+452,4,[]⟩,
   ⟨base+456,4,[(.write,c+1992,8)]⟩,⟨base+460,4,[(.write,c+2016,8)]⟩,
   ⟨base+464,4,[]⟩,⟨base+468,4,[(.write,c+2000,8)]⟩,⟨base+472,4,[]⟩] ++
    restoreLog base a

theorem endPathRetained (e : Entry base s) (r : Resident base s t) (pc112 : t.pc = base+448)
    (ret : reg t 0 = reg s 19+1944) :
    ∃ u, Path base t (endLog base (reg s 19) (stack s)) u ∧
      u.status = .Running ∧ u.pc = reg s 30 ∧ u.sp = s.sp ∧ reg u 0 = reg s 19+1944 ∧
      (∀ r : Fin 11, reg u (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
      Counters (bottom s) 1824 (pointers base s) t.mem.read8 u.mem.read8 ∧
      Retained s.mem u.mem ∧ (∀ a, clear s a → u.mem.cells a = s.mem.cells a) := by
  have code := r.image e
  have rd : t.mem.canRead (reg t 19+1992) 8 = true := by
    rw [r.owner];exact r.keep.readable _ _ e.phaseRead
  have wr : t.mem.canWrite (reg t 19+1992) 8 = true := by
    rw [r.owner,Quic.MessageHash.ARM64.writable r.keep];exact e.phaseWrite
  let v112 := t
  have p112 := one (s:=v112) (k:=112) code (by decide) pc112 r.live dec112 (op112_eq _ v112 rd)
  let v113 := op112 v112
  have pc113 : v113.pc = base+452 := by
    change v112.pc+(4) = _
    rw [pc112,BitVec.add_assoc];rfl
  have p113 := one (s:=v113) (k:=113) code (by decide) pc113 r.live dec113 (op113_eq _ v113)
  let v114 := op113 v113
  have pc114 : v114.pc = base+456 := by
    change v113.pc+(4) = _
    rw [pc113,BitVec.add_assoc];rfl
  have p114 := one (s:=v114) (k:=114) code (by decide) pc114 r.live dec114 (op114_eq _ v114 wr)
  let v115 := op114 v114
  have w1 : v115.mem = t.mem.write64 (reg s 19+1992) (t.mem.read64 (reg s 19+1992) ^^^ 1) := by
    rw [← r.owner];rfl
  obtain ⟨r1,f1⟩ := r.word (i:=1992) (u:=v115) e (by decide) (by decide) w1 rfl rfl rfl
  have sent : v115.mem.canWrite (reg v115 19+2016) 8 = true := by
    rw [r1.owner,Quic.MessageHash.ARM64.writable r1.keep]
    exact e.sentWrite
  have pc115 : v115.pc = base+460 := by
    change v114.pc+(4) = _
    rw [pc114,BitVec.add_assoc];rfl
  have p115 := one (s:=v115) (k:=115) (r1.image e) (by decide) pc115 r.live dec115 (op115_eq _ v115 sent)
  let v116 := op115 v115
  have w2 : v116.mem = v115.mem.write64 (reg s 19+2016) 0 := by
    rw [← r1.owner];rfl
  obtain ⟨r2,f2⟩ := r1.word (i:=2016) (u:=v116) e (by decide) (by decide) w2 rfl rfl rfl
  have first : v116.mem.canWrite (reg v116 19+2000) 8 = true := by
    rw [r2.owner,Quic.MessageHash.ARM64.writable r2.keep]
    exact e.firstWrite
  have pc116 : v116.pc = base+464 := by
    change v115.pc+(4) = _
    rw [pc115,BitVec.add_assoc];rfl
  have p116 := one (s:=v116) (k:=116) (r2.image e) (by decide) pc116 r.live dec116 (op116_eq _ v116)
  let v117 := op116 v116
  have pc117 : v117.pc = base+468 := by
    change v116.pc+(4) = _
    rw [pc116,BitVec.add_assoc];rfl
  have p117 := one (s:=v117) (k:=117) (r2.image e) (by decide) pc117 r.live dec117 (op117_eq _ v117 first)
  let v118 := op117 v117
  have w3 : v118.mem = v116.mem.write64 (reg s 19+2000) (-1) := by
    rw [← r2.owner];rfl
  obtain ⟨r3,f3⟩ := r2.word (i:=2000) (u:=v118) e (by decide) (by decide) w3 rfl rfl rfl
  have pc118 : v118.pc = base+472 := by
    change v117.pc+(4) = _
    rw [pc117,BitVec.add_assoc];rfl
  have p118 := one (s:=v118) (k:=118) (r3.image e) (by decide) pc118 r.live dec118 (op118_eq _ v118)
  let v119 := op118 v118
  have written : Written base s v119 := by
    refine ⟨?_,?_,r.live,r3.keep,r3.image e,r3.slots⟩
    · change v118.pc+4 = _
      rw [pc118,BitVec.add_assoc];rfl
    · change t.sp+32 = stack s
      rw [r.sp,inner,stack]
      bv_omega
  obtain ⟨u,last,mem,sp,pc,live,rv,regs⟩ := restorePath e written
  refine ⟨u,?_,live,pc,sp,rv.trans ret,regs,?_,?_⟩
  · rw [← r.owner]
    exact (p112.trans (p113.trans (p114.trans (p115.trans (p116.trans (p117.trans (p118))))))).trans last
  · rw [mem]
    exact counters (q:=v118.mem) e f1 f2 f3 (by rw [w1,word_roundtrip])
      (by rw [w2,word_roundtrip]) (by rw [w3,word_roundtrip])

  · rw [mem];exact ⟨r3.keep,r3.cells⟩

theorem endPath (e : Entry base s) (r : Resident base s t) (pc112 : t.pc = base+448)
    (ret : reg t 0 = reg s 19+1944) :
    ∃ u, Path base t (endLog base (reg s 19) (stack s)) u ∧
      u.status = .Running ∧ u.pc = reg s 30 ∧ u.sp = s.sp ∧ reg u 0 = reg s 19+1944 ∧
      (∀ r : Fin 11, reg u (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
      Counters (bottom s) 1824 (pointers base s) t.mem.read8 u.mem.read8 := by
  obtain ⟨u,p,l,ip,sp,rv,regs,counters,_⟩ := endPathRetained e r pc112 ret
  exact ⟨u,p,l,ip,sp,rv,regs,counters⟩

#print axioms endPath
end Quic.KeyUpdate.ARM64
