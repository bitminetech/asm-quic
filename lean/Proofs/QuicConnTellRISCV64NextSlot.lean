import Proofs.QuicConnTellRISCV64FindSlot

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def nextSlotLog (b : Buffers) (i : Nat) : List Event :=
  [⟨address b.entry 278,fetchWidth (address b.entry 278) 278,[(.read,scratchAt .linuxRV b 24,8)]⟩,
   ⟨address b.entry 280,fetchWidth (address b.entry 280) 280,[]⟩,
   ⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[(.read,streamPtr b i+24,8)]⟩]

theorem nextSlotScope (e : Loaded l a) {i : Nat} {m : Bytes} {xs : List Stream}
    (data : SlotData a.b m i xs) : Scoped .linuxRV a.b (nextSlotLog a.b i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 278)
    (by change 278 + _ ≤ 536;have := (fw 278).2;omega) (fw 278).1 (singleAccess
      (x := (.read,scratchAt .linuxRV a.b 24,8)) (.inr (.inr (.inr (.inr (g.frameRead (outputFit .linuxRV) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 280)
    (by change 280 + _ ≤ 536;have := (fw 280).2;omega) (fw 280).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 282)
    (by change 282 + _ ≤ 536;have := (fw 282).2;omega) (fw 282).1 (singleAccess
      (x := (.read,streamPtr a.b i+24,8)) (.inl data.read))) ?_
  exact .empty

variable {i : Nat} {xs : List Stream} {m : Bytes} {slots : List (Nat × Address)}

theorem nextSlot (e : Loaded l a) (act : Active l a s 278)
    (bank : Installed .linuxRV a.b m (bytes a s) ((sharedOffset .linuxRV+24,streamWord a.b i)::slots))
    (data : SlotData a.b (bytes a s) i xs) :
    ∃ t, Path engine .linuxRV a.b (nextSlotLog a.b i) s t ∧
      Active l a t 286 ∧ HasWord t 18 (successor xs) ∧ bytes a t = bytes a s := by
  have g := e.geometry
  let u0 := s
  have idx := bank.value _ _ List.mem_cons_self
  have p0 := act.atSite
  have rd : canRead a.b (cell .linuxRV a.b 136) 8 :=
    ⟨by decide,g.cellAligned (outputFit .linuxRV) (by decide),.inr (.inr (.inr (.inr (g.frameRead (outputFit .linuxRV) (by decide)))))⟩
  have val : mappedBytes (mapping a u0) (cell .linuxRV a.b 136) 8 = streamWord a.b i :=
    (mappedWord (g.frameFit (d := 136) (by decide)) rfl).trans idx
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst278 u0 (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ act.sp 136 rfl
    (cell .linuxRV a.b 136) rfl rd (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val] at mv0 p1
  let u1 := regStep l.actualEntry 278 u0 10 (streamWord a.b i)
  change At (a := a) l u1 280 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 278,fetchWidth (address l.actualEntry 278) 278,
    [(.read,reg s .x2+136,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,reg2 act.sp] at r0
  have h1 : HasWord u1 10 (streamWord a.b i) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 25) (dst := 10) (by decide +kernel)
    (inst280 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 (act.arena.regKeep (by decide)) rfl
  rw [BitVec.add_comm (streamWord a.b i) a.b.arena] at mv1 p2
  let u2 := regStep l.actualEntry 280 u1 10 (streamPtr a.b i)
  change At (a := a) l u2 282 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 280,
    fetchWidth (address l.actualEntry 280) 280,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 10 (streamPtr a.b i) := word_set (validReg _ (by decide)) _
  have load : canRead a.b (streamPtr a.b i+24) 8 := ⟨by decide,data.aligned,.inl data.read⟩
  have link : mappedBytes (mapping a u2) (streamPtr a.b i+24) 8 = successor xs :=
    (mappedWord (subvalid g.state data.read) rfl).trans data.link
  obtain ⟨mv2,p3⟩ := one_load8 e p2 (src := 10) (dst := 18) (by decide +kernel)
    (inst282 u2 (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h2 24 rfl
    (streamPtr a.b i+24) rfl load (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [link] at mv2 p3
  let u3 := regStep l.actualEntry 282 u2 18 (successor xs)
  change At (a := a) l u3 286 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 282,fetchWidth (address l.actualEntry 282) 282,
    [(.read,reg u2 .x10+24,8)]⟩] u2 u3 at r2
  have loc : reg u2 .x10 = streamPtr a.b i := by
    change u2.regs.get? .x10 = some (streamPtr a.b i) at h2
    simp [reg,h2]
  rw [← e.located.entry,loc] at r2
  have keep (k : Nat) (v : Address) (src : HasWord s k v)
      (ok : xreg k ≠ .x10 ∧ xreg k ≠ .x18) : HasWord u3 k v := by
    apply HasWord.regKeep _ ok.2
    apply HasWord.regKeep _ ok.1
    exact src.regKeep ok.1
  exact ⟨u3,r0.append (r1.append r2),⟨p3,keep _ _ act.sp (by decide),keep _ _ act.arena (by decide),
    keep _ _ act.actions (by decide),keep _ _ act.reserve (by decide),keep _ _ act.connection (by decide)⟩,
    word_set (validReg _ (by decide)) _,rfl⟩

end Quic.ConnTell.RISCV64
