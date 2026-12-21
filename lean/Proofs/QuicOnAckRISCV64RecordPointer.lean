import Proofs.QuicOnAckRISCV64RecordArgs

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

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.StreamFree.Registered (subinside)

def retirePointerLog (b : Buffers) : List Event :=
  [⟨address b.entry 300,fetchWidth (address b.entry 300) 300,[(.read,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[]⟩,
   ⟨address b.entry 304,fetchWidth (address b.entry 304) 304,[]⟩]

theorem retirePointerScope (e : Loaded l a) : Scoped .linuxRV a.b (retirePointerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 300)
    (by change 300 + _ ≤ 752;have := (fw 300).2;omega) (fw 300).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 168,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 168) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 752;have := (fw 302).2;omega) (fw 302).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by change 304 + _ ≤ 752;have := (fw 304).2;omega) (fw 304).1 noAccess) ?_
  exact .empty

theorem retirePointer (e : Loaded l a) (act : Active (origin := origin) l a q s 300)
    (bank : Installed .linuxRV a.b u (bytes a s) ((168,v)::scanSlots a q k m z n))
    (ix : HasWord s 22 n) (batch : HasWord s 23 z.flags) (sel : HasWord s 24 (k.ptr a.b)) :
    ∃ t, Path engine .linuxRV a.b (retirePointerLog a.b) s t ∧
      Indexed (origin := origin) l a q k m u z (n+1) t 306 ∧ HasWord t 10 (a.b.arena+v) := by
  have g := e.geometry
  have hit := g.frameWord (off := 168) (w := 8) (by decide) (by decide)
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 300 := act.atSite
  have src0 : HasWord u0 2 (a.b.fp .linuxRV) := act.sp
  have base0 : reg u0 .x2 = a.b.fp .linuxRV := by
    change u0.regs.get? .x2 = some (a.b.fp .linuxRV) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (cell .linuxRV a.b 168) 8 := ⟨by decide,g.cellAlign (by decide) (by decide),.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) hit)))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 168) 8 = v :=
    (mappedWord (subvalid g.scratch hit) rfl).trans (bank.value _ _ List.mem_cons_self)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst300 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 168 rfl (cell .linuxRV a.b 168) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 300 u0 10 (v)
  change At (origin := origin) (a := a) l u1 302 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 300,
    fetchWidth (address l.actualEntry 300) 300,[(.read,reg u0 .x2+168,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 10 (v) := word_set (validReg _ (by decide)) _
  have ar : HasWord u1 25 a.b.arena := act.arena.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst302 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 ar rfl
  rw [BitVec.add_comm v a.b.arena] at mv1 p2
  let u2 := regStep l.actualEntry 302 u1 10 (a.b.arena+v)
  change At (origin := origin) (a := a) l u2 304 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 302,
    fetchWidth (address l.actualEntry 302) 302,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (a.b.arena+v) := word_set (validReg _ (by decide)) _
  have count : HasWord u2 22 n := (ix.regKeep (by decide)).regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_addi e (off := 304) p2 (src := 22) (dst := 22) (by decide +kernel)
    (inst304 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ count 1 rfl
  let u3 := regStep l.actualEntry 304 u2 22 (n+1)
  change At (origin := origin) (a := a) l u3 306 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 304,
    fetchWidth (address l.actualEntry 304) 304,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 22 (n+1) := word_set (validReg _ (by decide)) _
  refine ⟨u3,r0.append (r1.append r2),⟨⟨⟨p3,?_,?_,?_,?_,?_,?_,?_⟩,bank.drop,?_,?_⟩,h3⟩,h2.regKeep (by decide)⟩
  all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact batch
  · exact sel

def growthPointerLog (b : Buffers) : List Event :=
  [⟨address b.entry 570,fetchWidth (address b.entry 570) 570,[(.read,cell .linuxRV b 168,8)]⟩,
   ⟨address b.entry 572,fetchWidth (address b.entry 572) 572,[]⟩,
   ⟨address b.entry 574,fetchWidth (address b.entry 574) 574,[]⟩]

theorem growthPointerScope (e : Loaded l a) : Scoped .linuxRV a.b (growthPointerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 570)
    (by change 570 + _ ≤ 752;have := (fw 570).2;omega) (fw 570).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 168,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 168) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 572)
    (by change 572 + _ ≤ 752;have := (fw 572).2;omega) (fw 572).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 574)
    (by change 574 + _ ≤ 752;have := (fw 574).2;omega) (fw 574).1 noAccess) ?_
  exact .empty

theorem growthPointer (e : Loaded l a) (act : Active (origin := origin) l a q s 570)
    (bank : Installed .linuxRV a.b u (bytes a s) ((168,v)::scanSlots a q k m z n))
    (ix : HasWord s 22 n) (batch : HasWord s 23 z.flags) (sel : HasWord s 24 (k.ptr a.b)) :
    ∃ t, Path engine .linuxRV a.b (growthPointerLog a.b) s t ∧
      Indexed (origin := origin) l a q k m u z (n+1) t 576 ∧ HasWord t 10 (a.b.arena+v) := by
  have g := e.geometry
  have hit := g.frameWord (off := 168) (w := 8) (by decide) (by decide)
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 570 := act.atSite
  have src0 : HasWord u0 2 (a.b.fp .linuxRV) := act.sp
  have base0 : reg u0 .x2 = a.b.fp .linuxRV := by
    change u0.regs.get? .x2 = some (a.b.fp .linuxRV) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (cell .linuxRV a.b 168) 8 := ⟨by decide,g.cellAlign (by decide) (by decide),.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) hit)))⟩
  have val0 : mappedBytes (mapping a u0) (cell .linuxRV a.b 168) 8 = v :=
    (mappedWord (subvalid g.scratch hit) rfl).trans (bank.value _ _ List.mem_cons_self)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst570 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 168 rfl (cell .linuxRV a.b 168) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 570 u0 10 (v)
  change At (origin := origin) (a := a) l u1 572 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 570,
    fetchWidth (address l.actualEntry 570) 570,[(.read,reg u0 .x2+168,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 10 (v) := word_set (validReg _ (by decide)) _
  have ar : HasWord u1 25 a.b.arena := act.arena.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst572 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 ar rfl
  rw [BitVec.add_comm v a.b.arena] at mv1 p2
  let u2 := regStep l.actualEntry 572 u1 10 (a.b.arena+v)
  change At (origin := origin) (a := a) l u2 574 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 572,
    fetchWidth (address l.actualEntry 572) 572,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (a.b.arena+v) := word_set (validReg _ (by decide)) _
  have count : HasWord u2 22 n := (ix.regKeep (by decide)).regKeep (by decide)
  obtain ⟨mv2,p3⟩ := one_addi e (off := 574) p2 (src := 22) (dst := 22) (by decide +kernel)
    (inst574 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ count 1 rfl
  let u3 := regStep l.actualEntry 574 u2 22 (n+1)
  change At (origin := origin) (a := a) l u3 576 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 574,
    fetchWidth (address l.actualEntry 574) 574,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 22 (n+1) := word_set (validReg _ (by decide)) _
  refine ⟨u3,r0.append (r1.append r2),⟨⟨⟨p3,?_,?_,?_,?_,?_,?_,?_⟩,bank.drop,?_,?_⟩,h3⟩,h2.regKeep (by decide)⟩
  all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact batch
  · exact sel

end Quic.OnAck.RISCV64
