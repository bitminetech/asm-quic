import Proofs.QuicNextRxKeysRISCV64Copy
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



theorem reg5 {a : Address} (h : HasWord t 5 a) : reg t .x5 = a := by
  change t.regs.get? .x5 = some a at h
  simp [reg,h]

def putLog (base b : Address) : List Event :=
  [⟨offset base 96,fetchWidth (offset base 96) 96,[(.write,b,8)]⟩,
    ⟨offset base 100,fetchWidth (offset base 100) 100,[(.write,b+8,8)]⟩]

theorem putPath (e : Entry p base s perm) (a4 : At p base s t 96)
    (sp : HasWord t 2 (stack s)) (ret : HasWord t 10 (dstAt s+48))
    (out : HasWord t 5 (target s))
    (left : HasWord t 6 (mappedBytes (view p t) (hpAt s) 8))
    (right : HasWord t 7 (mappedBytes (view p t) (offset (hpAt s) 8) 8))
    (slots : Slots p s t 13)
    (progress : Derived (bottom s) 1824 (pointers base s) (view p s).byteAt (view p t).byteAt) :
    ∃ u, Path base t (putLog base (target s)) u ∧ Written p base s u := by
  obtain ⟨p5,a5⟩ := a4.store8 e out left (.inr (valid 5 (by decide))) (.inr (valid 6 (by decide)))
    0 site96 (BitVec.add_zero _) (grant0 s) (e.outAlign 0 (by decide))
  let t5 := store p t (offset base 100) (target s) 8 (mappedBytes (view p t) (hpAt s) 8)
  have out' : HasWord t5 5 (target s) := out.stored
  have al' : (offset (target s) 8).toNat % 8 = 0 := by
    rw [target,nested];exact e.outAlign 1 (by decide)
  obtain ⟨p6,a6⟩ := a5.store8 e out' right.stored (.inr (valid 5 (by decide))) (.inr (valid 7 (by decide)))
    8 site100 rfl (grant1 s) al'
  have post := committed e slots progress
  refine ⟨_,?_,a6,sp.stored.stored,post.1,ret.stored.stored,post.2⟩
  have ev : [observe (offset base 96) 96 t,observe (offset base 100) 100 t5] = putLog base (target s) := by
    simp only [observe,putLog,reg5 out,reg5 out'] <;> rfl
  rw [← ev]
  exact p5.trans p6

def getLog (base a : Address) : List Event :=
  [quiet base 80,⟨offset base 84,fetchWidth (offset base 84) 84,[(.read,a,8)]⟩,
    ⟨offset base 88,fetchWidth (offset base 88) 88,[(.read,a+8,8)]⟩,quiet base 92]

def hpLog (base a b : Address) := getLog base a ++ putLog base b

theorem hpPath (e : Entry p base s perm) (h : Returned p base s t) :
    ∃ u, Path base t (hpLog base (hpAt s) (target s)) u ∧ Written p base s u := by
  obtain ⟨p1,a1⟩ := h.pos.addi e h.owner (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 1640 site80
  let t1 := set t (offset base 84) 5 (hpAt s)
  have ptr : HasWord t1 5 (hpAt s) := written a1 (by decide)
  have al : (hpAt s).toNat % 8 = 0 := by
    have w := e.hpAlign 0 (by decide)
    simpa [offset] using w
  have rd : readAt s (hpAt s) 8 := .inr (.inr ⟨rfl,0,by decide,by simp [offset]⟩)
  obtain ⟨p2,a2⟩ := a1.load8 e ptr (.inr (valid 5 (by decide))) 6 (valid 6 (by decide))
    0 site84 (BitVec.add_zero _) rd al
  let t2 := set t1 (offset base 88) 6 (mappedBytes (view p t) (hpAt s) 8)
  have ptr' : HasWord t2 5 (hpAt s) := ptr.keep (by decide)
  obtain ⟨p3,a3⟩ := a2.load8 e ptr' (.inr (valid 5 (by decide))) 7 (valid 7 (by decide))
    8 site88 rfl (.inr (.inr ⟨rfl,1,by decide,rfl⟩)) (e.hpAlign 1 (by decide))
  let t3 := set t2 (offset base 92) 7 (mappedBytes (view p t) (offset (hpAt s) 8) 8)
  have owner : HasWord t3 9 (conn s) := ((h.owner.keep (by decide)).keep (by decide)).keep (by decide)
  obtain ⟨p4,a4⟩ := a3.addi e owner (.inr (valid 9 (by decide))) 5 (valid 5 (by decide)) 1928 site92
  have loc : conn s + sign_extend (m:=64) (1928 : BitVec 12) = target s := by
    change conn s + 1928 = conn s + 1896 + 32
    rw [BitVec.add_assoc];rfl
  rw [loc] at p4 a4
  let t4 := set t3 (offset base 96) 5 (target s)
  have out : HasWord t4 5 (target s) := written a4 (by decide)
  have left := carried a4 (carried a3 (written a2 (by decide)) (by decide)) (by decide)
  have right := carried a4 (written a3 (by decide)) (by decide)
  have events : [observe (offset base 80) 80 t,observe (offset base 84) 84 t1,
      observe (offset base 88) 88 t2,observe (offset base 92) 92 t3] = getLog base (hpAt s) := by
    simp only [observe,getLog,reg5 ptr,reg5 ptr'] <;> rfl
  have sp := carried a4 (carried a3 (carried a2 (carried a1 h.sp (by decide)) (by decide)) (by decide)) (by decide)
  have ret := carried a4 (carried a3 (carried a2 (carried a1 h.result (by decide)) (by decide)) (by decide)) (by decide)
  obtain ⟨u,last,w⟩ := putPath e a4 sp ret out left right h.slots h.progress
  refine ⟨u,?_,w⟩
  rw [hpLog,← events]
  exact (p1.trans (p2.trans (p3.trans p4))).trans last

end Quic.NextRxKeys.RISCV64
