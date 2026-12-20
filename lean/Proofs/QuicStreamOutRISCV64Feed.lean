import Proofs.QuicStreamOutRISCV64FeedSites
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64AfterPut

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {j : Field} {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)


def feedPC (j : Field) := callOffset j.call + 4

def feedLog (b : Buffers) (j : Field) : List Event :=
  [⟨address b.entry (feedPC j),fetchWidth (address b.entry (feedPC j)) (feedPC j),[(.read,Field.out .linuxRV b,8)]⟩,
   ⟨address b.entry (feedPC j+2),fetchWidth (address b.entry (feedPC j+2)) (feedPC j+2),[]⟩]

theorem feedScope (e : Loaded l a) (j : Field) :
    Scoped .linuxRV a.b (feedLog a.b j) := by
  have g := e.geometry
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth;split <;> decide
  have bound (v : Nat) (hv : v ≤ 1000) : v + fetchWidth (address a.b.entry v) v ≤ (a.b.code .linuxRV).size := by
    change _ ≤ 1040
    have := (fw v).2
    omega
  unfold feedLog
  refine Scoped.cons (g.observed (d := feedPC j)
    (bound _ (by cases j <;> decide)) (fw _).1 (singleAccess
      (x := (.read,Field.out .linuxRV a.b,8)) (show reads .linuxRV a.b (Field.out .linuxRV a.b) 8 from
        .inr (.inr (.inr (subinside (Field.outStack g) (includes (by change 8 ≤ 16;decide)))))))) ?_
  refine Scoped.cons (g.observed (d := feedPC j+2)
    (bound _ (by cases j <;> decide)) (fw _).1 noAccess) ?_
  exact .empty

theorem beginField (e : Loaded l a) (res : PutResult l a m n j s)
    (fit : n + (j.encoded a.b.q).length ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (feedLog a.b j) s t ∧
      Moving l a (bytes a s) n j t 0 (j.encoded a.b.q).length := by
  have h : Active l a s (feedPC j) n := res.active
  have g := e.geometry
  have room : inside (a.b.stack .linuxRV) (Field.out .linuxRV a.b) 8 :=
    subinside (Field.outStack g) (includes (by change 8 ≤ 16;decide))
  have valid := subvalid g.stack room
  have len : mappedBytes (mapping a s) (Field.out .linuxRV a.b) 8 =
      BitVec.ofNat 64 (j.encoded a.b.q).length :=
    (mappedWord valid rfl).trans res.current.size
  have entry : progressPC j (j.encoded a.b.q).length = loopPC j := by
    rw [progressPC,if_neg (Nat.ne_of_gt (j.positive _))]
  have filled := Copying.beginCopy res.current fit
  have permit : canRead a.b (Field.out .linuxRV a.b) 8 :=
    ⟨by decide,Field.outAlign g,.inr (.inr (.inr room))⟩
  have p0 := h.atSite
  have de0 : (decodeAt (feedPC j)).run s = .ok (.C_LDSP (16,.Regidx 11)) s := by
    cases j
    · exact inst158 s (e.controls _ p0.frame).2.1
    · exact inst194 s (e.controls _ p0.frame).2.1
    · exact inst230 s (e.controls _ p0.frame).2.1
    · exact inst360 s (e.controls _ p0.frame).2.1
    · exact inst396 s (e.controls _ p0.frame).2.1
    · exact inst538 s (e.controls _ p0.frame).2.1
    · exact inst574 s (e.controls _ p0.frame).2.1
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 2) (dst := 11) (by cases j <;> decide +kernel)
    de0 (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sp 128 rfl (Field.out .linuxRV a.b) rfl permit
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [len,show instructionWidth (feedPC j) = 2 by cases j <;> rfl] at p1
  rw [len] at r0
  let u := regStep l.actualEntry (feedPC j) s 11 (BitVec.ofNat 64 (j.encoded a.b.q).length)
  change At (a := a) l u (feedPC j+2) at p1
  have h1 : Active l a u (feedPC j+2) n := h.regNext p1 (by decide)
  have count : HasWord u 11 (BitVec.ofNat 64 (j.encoded a.b.q).length) := word_set (validReg _ (by decide)) _
  have de1 : (decodeAt (feedPC j+2)).run u = .ok (.C_ADDI4SPN (.Cregidx 4,34)) u := by
    cases j
    · exact inst160 u (e.controls _ p1.frame).2.1
    · exact inst196 u (e.controls _ p1.frame).2.1
    · exact inst232 u (e.controls _ p1.frame).2.1
    · exact inst362 u (e.controls _ p1.frame).2.1
    · exact inst398 u (e.controls _ p1.frame).2.1
    · exact inst540 u (e.controls _ p1.frame).2.1
    · exact inst576 u (e.controls _ p1.frame).2.1
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 2) (dst := 12) (by cases j <;> decide +kernel)
    de1 (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h1.sp 136 rfl
  let t := regStep l.actualEntry (feedPC j+2) u 12 (a.b.fp .linuxRV+136)
  rw [show instructionWidth (feedPC j+2) = 2 by cases j <;> rfl] at p2
  have h2 : Active l a t (feedPC j+4) n := h1.regNext p2 (by decide)
  have src : fieldSource .linuxRV a.b j 0 = a.b.fp .linuxRV+136 := by
    unfold fieldSource Vput.wireAddress Field.out localPtr
    rw [BitVec.add_assoc];rfl
  refine ⟨t,?_,?_,filled,Nat.zero_add _,?_,count.regKeep (by decide)⟩
  · have path := r0.path.append r1.path
    rw [feedLog,e.located.entry]
    have base : reg s .x2 = a.b.fp .linuxRV := reg2 h.sp
    cases j <;> change Path engine .linuxRV a.b
      [⟨_,_,[(.read,reg s .x2+128,8)]⟩,⟨_,_,[]⟩] s t at path <;>
      rw [base] at path <;> exact path
  · rw [entry,show loopPC j = feedPC j+4 by cases j <;> rfl];exact h2
  · rw [src];exact word_set (validReg _ (by decide)) _

end Quic.StreamOut.RISCV64
