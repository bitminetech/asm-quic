import Proofs.QuicKeyUpdateARM64ExpandCall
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


def index : Side → Address
  | .client => 0
  | .server => 1

def launchLog (base : Address) : List Event :=
  [⟨base+240,4,[]⟩,
   ⟨base+244,4,[]⟩,
   ⟨base+248,4,[]⟩,
   ⟨base+252,4,[]⟩,
   ⟨base+256,4,[]⟩,
   ⟨base+260,4,[]⟩,
   ⟨base+264,4,[]⟩,
   ⟨base+268,4,[]⟩,
   ⟨base+272,4,[]⟩,
   ⟨base+276,4,[]⟩]

def Launched (base : Address) (s t u : State) (d : Side) :=
  u.mem = t.mem ∧ ReadyExpand base s u d (base+280) ∧
  reg u 21 = reg t 21 ∧ reg u 22 = index d ∧ reg u 23 = KeyUpdate.slot (pointers base s) d

theorem launch (e : Entry base s) (r : Resident base s t)
    (pc60 : t.pc = base+240) (idx : reg t 22 = index d) :
    ∃ u, Path base t (launchLog base) u ∧ Launched base s t u d := by
  have code := r.image e
  let v60 := t
  have p60 := one (s:=v60) (k:=60) code (by decide) pc60 r.live dec60 (op60_eq _ v60)
  let v61 := op60 v60
  have pc61 : v61.pc = base+244 := by
    change v60.pc+(4) = _
    rw [pc60,BitVec.add_assoc];rfl
  have p61 := one (s:=v61) (k:=61) code (by decide) pc61 r.live dec61 (op61_eq _ v61)
  let v62 := op61 v61
  have pc62 : v62.pc = base+248 := by
    change v61.pc+(4) = _
    rw [pc61,BitVec.add_assoc];rfl
  have p62 := one (s:=v62) (k:=62) code (by decide) pc62 r.live dec62 (op62_eq _ v62)
  let v63 := op62 v62
  have pc63 : v63.pc = base+252 := by
    change v62.pc+(4) = _
    rw [pc62,BitVec.add_assoc];rfl
  have p63 := one (s:=v63) (k:=63) code (by decide) pc63 r.live dec63 (op63_eq _ v63)
  let v64 := op63 v63
  have pc64 : v64.pc = base+256 := by
    change v63.pc+(4) = _
    rw [pc63,BitVec.add_assoc];rfl
  have p64 := one (s:=v64) (k:=64) code (by decide) pc64 r.live dec64 (op64_eq _ v64)
  let v65 := op64 v64
  have pc65 : v65.pc = base+260 := by
    change v64.pc+(4) = _
    rw [pc64,BitVec.add_assoc];rfl
  have p65 := one (s:=v65) (k:=65) code (by decide) pc65 r.live dec65 (op65_eq _ v65)
  let v66 := op65 v65
  have pc66 : v66.pc = base+264 := by
    change v65.pc+(4) = _
    rw [pc65,BitVec.add_assoc];rfl
  have p66 := one (s:=v66) (k:=66) code (by decide) pc66 r.live dec66 (op66_eq _ v66)
  let v67 := op66 v66
  have pc67 : v67.pc = base+268 := by
    change v66.pc+(4) = _
    rw [pc66,BitVec.add_assoc];rfl
  have p67 := one (s:=v67) (k:=67) code (by decide) pc67 r.live dec67 (op67_eq _ v67)
  let v68 := op67 v67
  have pc68 : v68.pc = base+272 := by
    change v67.pc+(4) = _
    rw [pc67,BitVec.add_assoc];rfl
  have p68 := one (s:=v68) (k:=68) code (by decide) pc68 r.live dec68 (op68_eq _ v68)
  let v69 := op68 v68
  have pc69 : v69.pc = base+276 := by
    change v68.pc+(4) = _
    rw [pc68,BitVec.add_assoc];rfl
  have p69 := one (s:=v69) (k:=69) code (by decide) pc69 r.live dec69 (op69_eq _ v69)
  let v70 := op69 v69
  have ptr : reg v70 23 = KeyUpdate.slot (pointers base s) d := by
    change reg t 19+1832+(reg t 22 <<< 5) = _
    rw [r.owner,idx,BitVec.add_assoc]
    cases d <;> rfl
  refine ⟨v70,p60.trans (p61.trans (p62.trans (p63.trans (p64.trans (p65.trans (p66.trans (p67.trans (p68.trans (p69))))))))),rfl,⟨r.move rfl rfl rfl rfl,?_,?_,?_⟩,rfl,idx,ptr⟩
  · change v69.pc+(-18932) = _
    rw [pc69,BitVec.add_assoc,expandPC,BitVec.sub_eq_add_neg];rfl
  · change v69.pc+4 = _
    rw [pc69,BitVec.add_assoc];rfl
  · change Quic.ExpandLabel.Args.mk (reg v70 23) (v63.pc+16947) 7 0 0 32 (t.sp+0) = _
    rw [ptr,pc63,show t.sp+0 = t.sp from BitVec.add_zero _,r.sp,BitVec.add_assoc];rfl

def startLog (base a : Address) : List Event :=
  [⟨base+180,4,[(.read,a+136,8)]⟩,
   ⟨base+184,4,[]⟩,
   ⟨base+236,4,[]⟩] ++ launchLog base

theorem startPath (e : Entry base s) (r : Resident base s t) (pc45 : t.pc = base+180) :
    ∃ u, Path base t (startLog base (inner s)) u ∧ Launched base s t u .client := by
  have code := r.image e
  let v45 := t
  have p45 := one (s:=v45) (k:=45) code (by decide) pc45 r.live dec45 (op45_eq _ v45 (r.align e) (r.readCursor e))
  let v46 := op45 v45
  have pc46 : v46.pc = base+184 := by
    change v45.pc+(4) = _
    rw [pc45,BitVec.add_assoc];rfl
  have p46 := one (s:=v46) (k:=46) code (by decide) pc46 r.live dec46 (op46_eq _ v46)
  let v59 := op46 v46
  have pc59 : v59.pc = base+236 := by
    change v46.pc+(52) = _
    rw [pc46,BitVec.add_assoc];rfl
  have p59 := one (s:=v59) (k:=59) code (by decide) pc59 r.live dec59 (op59_eq _ v59)
  let v60 := op59 v59
  have pc : v60.pc = base+240 := by
    change v59.pc+4 = _
    rw [pc59,BitVec.add_assoc];rfl
  have i : reg v60 22 = index .client := rfl
  obtain ⟨u,h,a,b,c,d,f⟩ := launch (t:=v60) e (r.move rfl rfl rfl rfl) pc i
  refine ⟨u,?_,a,b,c,d,f⟩
  rw [← r.sp]
  exact (p45.trans (p46.trans (p59))).trans h

def repeatLog (base a : Address) : List Event :=
  [⟨base+324,4,[(.read,a+136,8)]⟩,
   ⟨base+328,4,[]⟩,
   ⟨base+380,4,[]⟩,
   ⟨base+384,4,[]⟩,
   ⟨base+388,4,[]⟩] ++ launchLog base

theorem repeatPath (e : Entry base s) (r : Resident base s t) (pc81 : t.pc = base+324)
    (idx : reg t 22 = index .client) :
    ∃ u, Path base t (repeatLog base (inner s)) u ∧ Launched base s t u .server := by
  have code := r.image e
  let v81 := t
  have p81 := one (s:=v81) (k:=81) code (by decide) pc81 r.live dec81 (op81_eq _ v81 (r.align e) (r.readCursor e))
  let v82 := op81 v81
  have pc82 : v82.pc = base+328 := by
    change v81.pc+(4) = _
    rw [pc81,BitVec.add_assoc];rfl
  have p82 := one (s:=v82) (k:=82) code (by decide) pc82 r.live dec82 (op82_eq _ v82)
  let v95 := op82 v82
  have pc95 : v95.pc = base+380 := by
    change v82.pc+(52) = _
    rw [pc82,BitVec.add_assoc];rfl
  have p95 := one (s:=v95) (k:=95) code (by decide) pc95 r.live dec95 (op95_eq _ v95)
  let v96 := op95 v95
  have pc96 : v96.pc = base+384 := by
    change v95.pc+(4) = _
    rw [pc95,BitVec.add_assoc];rfl
  have p96 := one (s:=v96) (k:=96) code (by decide) pc96 r.live dec96 (op96_eq _ v96)
  let v97 := op96 v96
  have pc97 : v97.pc = base+388 := by
    change v96.pc+(4) = _
    rw [pc96,BitVec.add_assoc];rfl
  have skip97 : op97 v97 = {v97 with pc := v97.pc+(-148)} := by
    have n : reg v96 22 = 1 := by
      change reg t 22+1 = _
      rw [idx];rfl
    simp only [op97,v97,op96,n]
    rfl
  have p97 := one (s:=v97) (k:=97) code (by decide) pc97 r.live dec97 ((op97_eq _ v97).trans skip97)
  let v98 := {v97 with pc := v97.pc+(-148)}
  have pc : v98.pc = base+240 := by
    change v97.pc+(-148) = _
    rw [pc97,BitVec.add_assoc];rfl
  have i : reg v98 22 = index .server := by
    change reg t 22+1 = _
    rw [idx];rfl
  obtain ⟨u,h,a,b,c,d,f⟩ := launch (t:=v98) e (r.move rfl rfl rfl rfl) pc i
  refine ⟨u,?_,a,b,c,d,f⟩
  rw [← r.sp]
  exact (p81.trans (p82.trans (p95.trans (p96.trans (p97))))).trans h

def doneLog (base a : Address) : List Event :=
  [⟨base+324,4,[(.read,a+136,8)]⟩,
   ⟨base+328,4,[]⟩,
   ⟨base+380,4,[]⟩,
   ⟨base+384,4,[]⟩,
   ⟨base+388,4,[]⟩]

theorem donePath (e : Entry base s) (r : Resident base s t) (pc81 : t.pc = base+324)
    (idx : reg t 22 = index .server) :
    ∃ u, Path base t (doneLog base (inner s)) u ∧ u.pc = base+392 ∧ Resident base s u ∧ u.mem = t.mem ∧ reg u 21 = reg t 21 := by
  have code := r.image e
  let v81 := t
  have p81 := one (s:=v81) (k:=81) code (by decide) pc81 r.live dec81 (op81_eq _ v81 (r.align e) (r.readCursor e))
  let v82 := op81 v81
  have pc82 : v82.pc = base+328 := by
    change v81.pc+(4) = _
    rw [pc81,BitVec.add_assoc];rfl
  have p82 := one (s:=v82) (k:=82) code (by decide) pc82 r.live dec82 (op82_eq _ v82)
  let v95 := op82 v82
  have pc95 : v95.pc = base+380 := by
    change v82.pc+(52) = _
    rw [pc82,BitVec.add_assoc];rfl
  have p95 := one (s:=v95) (k:=95) code (by decide) pc95 r.live dec95 (op95_eq _ v95)
  let v96 := op95 v95
  have pc96 : v96.pc = base+384 := by
    change v95.pc+(4) = _
    rw [pc95,BitVec.add_assoc];rfl
  have p96 := one (s:=v96) (k:=96) code (by decide) pc96 r.live dec96 (op96_eq _ v96)
  let v97 := op96 v96
  have pc97 : v97.pc = base+388 := by
    change v96.pc+(4) = _
    rw [pc96,BitVec.add_assoc];rfl
  have skip97 : op97 v97 = {v97 with pc := v97.pc+4} := by
    have n : reg v96 22 = 2 := by
      change reg t 22+1 = _
      rw [idx];rfl
    simp only [op97,v97,op96,n]
    rfl
  have p97 := one (s:=v97) (k:=97) code (by decide) pc97 r.live dec97 ((op97_eq _ v97).trans skip97)
  let v98 := {v97 with pc := v97.pc+4}
  have pc : v98.pc = base+392 := by
    change v97.pc+4 = _
    rw [pc97,BitVec.add_assoc];rfl
  refine ⟨v98,?_,pc,r.move rfl rfl rfl rfl,rfl,rfl⟩
  rw [← r.sp]
  exact p81.trans (p82.trans (p95.trans (p96.trans (p97))))

end Quic.KeyUpdate.ARM64
