import Proofs.QuicAppFramesEcho
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64EchoLoop

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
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


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.Put24.Contract (Profile)
variable {start i n : Nat}



def echoEntryLog (b : Buffers) (n : Nat) : List Event :=
  [⟨address b.entry 198,fetchWidth (address b.entry 198) 198,[]⟩,
   ⟨address b.entry 200,fetchWidth (address b.entry 200) 200,[(.write,b.atByte n,1)]⟩,
   ⟨address b.entry 204,fetchWidth (address b.entry 204) 204,[]⟩,
   ⟨address b.entry 208,fetchWidth (address b.entry 208) 208,[]⟩,
   ⟨address b.entry 212,fetchWidth (address b.entry 212) 212,[]⟩,
   ⟨address b.entry 216,fetchWidth (address b.entry 216) 216,[]⟩]

theorem echoEntry (e : Loaded l a) (h : Active l a s 198 n) (room : n+9 ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (echoEntryLog a.b n) s t ∧
      EchoAt l a t 218 n 0 8 ∧ ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 27 ∧
      Scoped .linuxRV a.b (echoEntryLog a.b n) := by
  have fit : n < a.b.q.room := by omega
  have g := e.geometry
  have write : canWrite a.b (a.b.atByte n) 1 :=
    ⟨by decide,Nat.mod_one _,g.atByteWrite fit⟩
  have p0 : At (a := a) l s 198 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst198 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 27 rfl
  let u := regStep l.actualEntry 198 s 5 27
  change At (a := a) l u 200 at p1
  have dest : HasWord u 19 (a.b.atByte n) := h.cursor.regKeep (by decide)
  have val : HasWord u 5 27 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_store1 e p1 (base := 19) (src := 5) (by decide +kernel)
    (inst200 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ _ dest val 0 rfl (BitVec.add_zero _) write write.2.1
  let y := storeStep l.actualEntry 200 u (a.physical (a.b.atByte n)) 1 ((27 : Address).setWidth 8)
  change At (a := a) l y 204 at p2
  have h1 : Active l a u 200 n := h.regNext p1 (by decide)
  have h2 : Active l a y 204 n := h1.storeNext p2
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 19) (dst := 10) (by decide +kernel)
    (inst204 y (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h2.cursor 1 rfl
  let v := regStep l.actualEntry 204 y 10 (a.b.atByte n+1)
  change At (a := a) l v 208 at p3
  have h3 : Active l a v 208 n := h2.regNext p3 (by decide)
  have ptr : HasWord v 10 (a.b.atByte n+1) := word_set (validReg _ (by decide)) _
  obtain ⟨r3,p4⟩ := one_addi e p3 (src := 9) (dst := 11) (by decide +kernel)
    (inst208 v (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h3.connection 2047 rfl
  let z := regStep l.actualEntry 208 v 11 (a.b.connection+2047)
  change At (a := a) l z 212 at p4
  have h4 : Active l a z 212 n := h3.regNext p4 (by decide)
  have src : HasWord z 11 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  obtain ⟨r4,p5⟩ := one_addi e p4 (src := 11) (dst := 11) (by decide +kernel)
    (inst212 z (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ src 329 rfl
  let q := regStep l.actualEntry 212 z 11 (a.b.connection+2047+329)
  change At (a := a) l q 216 at p5
  have h5 : Active l a q 216 n := h4.regNext p5 (by decide)
  have src5 : HasWord q 11 (a.b.connection+2047+329) := word_set (validReg _ (by decide)) _
  obtain ⟨r5,p6⟩ := one_addi e p5 (src := 0) (dst := 12) (by decide +kernel)
    (inst216 q (e.controls _ p5.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [duringCall,xreg,volatileReg,ScratchRegister]) 0 rfl 8 rfl
  let t := regStep l.actualEntry 216 q 12 8
  change At (a := a) l t 218 at p6
  have h6 : Active l a t 218 n := h5.regNext p6 (by decide)
  have count : HasWord t 12 8 := word_set (validReg _ (by decide)) _
  have wrote : ByteWrite (bytes a s) (bytes a t) (a.b.atByte n) 27 :=
    byteWrite e (stage l.actualEntry 200 u) write 27
  have path := r1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 200,fetchWidth (address l.actualEntry 200) 200,
    [(.write,reg u .x19,1)]⟩] u y at path
  have eq : u.regs.get? .x19 = some (a.b.atByte n) := dest
  rw [show reg u .x19 = a.b.atByte n by simp [reg,eq]] at path
  refine ⟨t,?_,⟨h6,rfl,room,?_,?_,count⟩,wrote,?_⟩
  · rw [echoEntryLog,e.located.entry]
    exact r0.path.append (path.append (r2.path.append (r3.path.append (r4.path.append r5.path))))
  · rw [show echoSource a.b 0 = a.b.connection+2047+329 by
      simp [echoSource,StreamRead.address,BitVec.add_assoc]]
    exact src5.regKeep (by decide)
  · rw [atByte_next] at ptr
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact ptr
  have fw (d : Nat) : 0 < fetchWidth (address a.b.entry d) d ∧ fetchWidth (address a.b.entry d) d ≤ 4 := by
    unfold fetchWidth;split <;> decide
  have bound (d : Nat) (h : d ≤ 216) : d + fetchWidth (address a.b.entry d) d ≤ (a.b.code .linuxRV).size := by
    change _ ≤ 774;have := (fw d).2;omega
  refine Scoped.cons (g.observed (d := 198) (bound _ (by decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 200) (bound _ (by decide)) (fw _).1 (singleAccess (x := (.write,a.b.atByte n,1)) (g.atByteWrite fit))) ?_
  refine Scoped.cons (g.observed (d := 204) (bound _ (by decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 208) (bound _ (by decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 212) (bound _ (by decide)) (fw _).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 216) (bound _ (by decide)) (fw _).1 noAccess) ?_
  exact .empty

end Quic.AppFrames.RISCV64
