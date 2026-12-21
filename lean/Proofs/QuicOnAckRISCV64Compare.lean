import Proofs.QuicOnAckRISCV64ThroughSpace
import Proofs.QuicOnAckRISCV64LargestSites
import Proofs.QuicOnAckMaximum

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt subinside)
variable {m : Bytes} {q : Request} {k : SpaceID}

def compareLog (b : Buffers) (k : SpaceID) : List Event :=
  [⟨address b.entry 80,fetchWidth (address b.entry 80) 80,[(.read,cell .linuxRV b 184,8)]⟩,
   ⟨address b.entry 82,fetchWidth (address b.entry 82) 82,[]⟩,
   ⟨address b.entry 84,fetchWidth (address b.entry 84) 84,[]⟩,
   ⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[(.read,b.ranges+8,8)]⟩,
   ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[(.read,k.ptr b+16,8)]⟩]

theorem compareScope (e : Loaded l a) (k : SpaceID) (fit : 16 ≤ a.b.rangeExtent) : Scoped .linuxRV a.b (compareLog a.b k) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 80)
    (by change 80 + _ ≤ 752;have := (fw 80).2;omega) (fw 80).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 184,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) (g.frameWord (off := 184) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 82)
    (by change 82 + _ ≤ 752;have := (fw 82).2;omega) (fw 82).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 84)
    (by change 84 + _ ≤ 752;have := (fw 84).2;omega) (fw 84).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 86)
    (by change 86 + _ ≤ 752;have := (fw 86).2;omega) (fw 86).1 (singleAccess
      (x := (.read,a.b.ranges+8,8)) (.inr (.inr (.inl (g.rangeHit (d := 8) fit)))))) ?_
  refine Scoped.cons (g.observed (d := 90)
    (by change 90 + _ ≤ 752;have := (fw 90).2;omega) (fw 90).1 (singleAccess
      (x := (.read,k.ptr a.b+16,8)) (.inl (g.priorHit k)))) ?_
  exact .empty


theorem compareInputs (e : Loaded l a) (fit : 16 ≤ a.b.rangeExtent) (act : Active l a q s 80)
    (bank : Installed .linuxRV a.b m (bytes a s) ((184,k.offset)::frozen a q m))
    (batch : HasWord s 23 0) :
    ∃ t, Path engine .linuxRV a.b (compareLog a.b k) s t ∧
      Active l a q t 94 ∧ Installed .linuxRV a.b m (bytes a t) (frozen a q m) ∧
      HasWord t 23 0 ∧ HasWord t 24 (k.ptr a.b) ∧
      HasWord t 5 (largest a.b m) ∧ HasWord t 6 (prior a.b m k) := by
  have g := e.geometry
  have loc := g.frameWord (off := 184) (w := 8) (by decide) (by decide)
  have fit0 := subvalid g.scratch loc
  have hit := g.rangeHit (d := 8) fit
  have fit3 := subvalid g.pairs hit
  have hit4 := g.priorHit k
  have fit4 := subvalid g.state hit4
  let u0 := s
  have p0 : At (a := a) l u0 80 := act.atSite
  have src0 : HasWord u0 2 (a.b.fp .linuxRV) := act.sp
  have base0 : reg u0 .x2 = a.b.fp .linuxRV := by
    change u0.regs.get? .x2 = some (a.b.fp .linuxRV) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (cell .linuxRV a.b 184) 8 := ⟨by decide,g.cellAlign (d := 184) (by decide) (by decide),.inr (.inr (.inr (subinside (Geometry.scratchStack .linuxRV a.b) loc)))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 184) 8 = k.offset :=
    (mappedWord fit0 rfl).trans (bank.value _ _ List.mem_cons_self)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst80 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 184 rfl (cell .linuxRV a.b 184) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 80 u0 10 (k.offset)
  change At (a := a) l u1 82 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 80,
    fetchWidth (address l.actualEntry 80) 80,[(.read,reg u0 .x2+184,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 10 (k.offset) := word_set (validReg _ (by decide)) _
  have conn : HasWord u1 9 a.b.connection := act.connection.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst82 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 conn rfl
  rw [BitVec.add_comm k.offset a.b.connection] at mv1 p2
  let u2 := regStep l.actualEntry 82 u1 10 (k.ptr a.b)
  change At (a := a) l u2 84 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 82,
    fetchWidth (address l.actualEntry 82) 82,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (k.ptr a.b) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 10) (dst := 24) (by decide +kernel)
    (inst84 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h2 rfl
  rw [show (0 : Address)+k.ptr a.b = k.ptr a.b by simp] at mv2 p3
  let u3 := regStep l.actualEntry 84 u2 24 (k.ptr a.b)
  change At (a := a) l u3 86 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 84,
    fetchWidth (address l.actualEntry 84) 84,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 24 (k.ptr a.b) := word_set (validReg _ (by decide)) _
  have src3 : HasWord u3 19 (a.b.ranges) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact act.ranges
  have base3 : reg u3 .x19 = a.b.ranges := by
    change u3.regs.get? .x19 = some (a.b.ranges) at src3
    simp [reg,src3]
  have rd3 : canRead a.b (a.b.ranges+8) 8 := ⟨by decide,g.rangeAligned (d := 8) fit (by decide),.inr (.inr (.inl hit))⟩
  have val3 : mappedBytes (mapping a u3) (a.b.ranges+8) 8 = largest a.b m :=
    (mappedWord fit3 rfl).trans (bank.largest g fit)
  obtain ⟨mv3,p4⟩ := one_load8 e p3 (src := 19) (dst := 5) (by decide +kernel)
    (inst86 u3 (e.controls _ p3.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src3 8 rfl (a.b.ranges+8) rfl rd3 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val3] at mv3 p4
  let u4 := regStep l.actualEntry 86 u3 5 (largest a.b m)
  change At (a := a) l u4 90 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 86,
    fetchWidth (address l.actualEntry 86) 86,[(.read,reg u3 .x19+8,8)]⟩] u3 u4 at r3
  rw [← e.located.entry,base3] at r3
  have h4 : HasWord u4 5 (largest a.b m) := word_set (validReg _ (by decide)) _
  have src4 : HasWord u4 24 (k.ptr a.b) := h3.regKeep (by decide)
  have base4 : reg u4 .x24 = k.ptr a.b := by
    change u4.regs.get? .x24 = some (k.ptr a.b) at src4
    simp [reg,src4]
  have rd4 : canRead a.b (k.ptr a.b+16) 8 := ⟨by decide,g.priorAligned k,.inl hit4⟩
  have val4 : mappedBytes (mapping a u4) (k.ptr a.b+16) 8 = prior a.b m k :=
    (mappedWord fit4 rfl).trans (bank.prior g k)
  obtain ⟨mv4,p5⟩ := one_load8 e p4 (src := 24) (dst := 6) (by decide +kernel)
    (inst90 u4 (e.controls _ p4.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src4 16 rfl (k.ptr a.b+16) rfl rd4 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val4] at mv4 p5
  let u5 := regStep l.actualEntry 90 u4 6 (prior a.b m k)
  change At (a := a) l u5 94 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 90,
    fetchWidth (address l.actualEntry 90) 90,[(.read,reg u4 .x24+16,8)]⟩] u4 u5 at r4
  rw [← e.located.entry,base4] at r4
  have h5 : HasWord u5 6 (prior a.b m k) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨p5,?_,?_,?_,?_,?_,?_,?_⟩,bank.drop,?_,src4.regKeep (by decide),h4.regKeep (by decide),h5⟩
  all_goals iterate 5 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact batch

end Quic.OnAck.RISCV64
