import Proofs.QuicFramesOutRISCV64KeySites

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat} {flags : Address}

theorem readSpaceCell (e : Loaded l a) : reads .linuxRV a.b (cell .linuxRV a.b 216) 8 :=
  .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
    (e.geometry.frameWord (off := 216) (by decide) (by decide)))))

def appKeyLog (b : Buffers) : List Event :=
  [⟨address b.entry 402,fetchWidth (address b.entry 402) 402,[(.read,cell .linuxRV b 216,8)]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[]⟩,
   ⟨address b.entry 406,fetchWidth (address b.entry 406) 406,[(.read,b.connection+1336,8)]⟩]

theorem appKeyScope (e : Loaded l a) : Scoped .linuxRV a.b (appKeyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 402)
    (by change 402 + _ ≤ 1012;have := (fw 402).2;omega) (fw 402).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 216,8)) (readSpaceCell e))) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by change 404 + _ ≤ 1012;have := (fw 404).2;omega) (fw 404).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 406)
    (by change 406 + _ ≤ 1012;have := (fw 406).2;omega) (fw 406).1 (singleAccess
      (x := (.read,a.b.connection+1336,8)) (show reads .linuxRV a.b (a.b.connection+1336) 8 from .inl (g.connectionRead (i := 1336) (by decide))))) ?_
  exact .empty

theorem appKey (e : Loaded l a) (h : Active l a s 402 n)
    (index : mappedBytes (mapping a s) (cell .linuxRV a.b 216) 8 = 1336)
    (data : mappedBytes (mapping a s) (a.b.connection+1336) 8 = flags) :
    ∃ t, Path engine .linuxRV a.b (appKeyLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t 410 n ∧ HasWord t 5 flags := by
  have g := e.geometry
  have p0 := h.atSite
  have ok : canRead a.b (cell .linuxRV a.b 216) 8 :=
    ⟨by decide,g.cellAlign (by decide) (by decide),readSpaceCell e⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst402 s (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 216 rfl (cell .linuxRV a.b 216) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [index] at r0 p1
  let u := regStep l.actualEntry 402 s 10 1336
  change At (a := a) l u 404 at p1
  have hu : Active l a u 404 n := h.regNext p1 (by decide)
  have val : HasWord u 10 1336 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst404 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ val hu.connection rfl
  rw [BitVec.add_comm (1336 : Address) a.b.connection] at r1 p2
  let v := regStep l.actualEntry 404 u 10 (a.b.connection+1336)
  change At (a := a) l v 406 at p2
  have hv : Active l a v 406 n := hu.regNext p2 (by decide)
  have addr : HasWord v 10 (a.b.connection+1336) := word_set (validReg _ (by decide)) _
  have fit : canRead a.b (a.b.connection+1336) 8 :=
    ⟨by decide,g.connAligned (i := 1336) (by decide) (by decide),.inl (g.connectionRead (i := 1336) (by decide))⟩
  obtain ⟨r2,p3⟩ := one_load8 e p2 (src := 10) (dst := 5) (by decide +kernel)
    (inst406 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ addr 0 rfl (a.b.connection+1336) (BitVec.add_zero _) fit (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have result : mappedBytes (mapping a v) (a.b.connection+1336) 8 = flags := data
  rw [result] at r2 p3
  let t := regStep l.actualEntry 406 v 5 flags
  change At (a := a) l t 410 at p3
  refine ⟨t,?_,rfl,hv.regNext p3 (by decide),word_set (validReg _ (by decide)) _⟩
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 402,fetchWidth (address l.actualEntry 402) 402,
    [(.read,reg s .x2+216,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have last := r2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 406,fetchWidth (address l.actualEntry 406) 406,
    [(.read,reg v .x10,8)]⟩] v t at last
  have ad : reg v .x10 = a.b.connection+1336 := by
    have eq : v.regs.get? .x10 = some (a.b.connection+1336) := addr
    simp [reg,eq]
  rw [ad] at last
  rw [appKeyLog,e.located.entry]
  exact first.append (r1.path.append last)

def hsKeyLog (b : Buffers) : List Event :=
  [⟨address b.entry 436,fetchWidth (address b.entry 436) 436,[(.read,cell .linuxRV b 216,8)]⟩,
   ⟨address b.entry 438,fetchWidth (address b.entry 438) 438,[]⟩,
   ⟨address b.entry 440,fetchWidth (address b.entry 440) 440,[(.read,b.connection+840,8)]⟩]

theorem hsKeyScope (e : Loaded l a) : Scoped .linuxRV a.b (hsKeyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 436)
    (by change 436 + _ ≤ 1012;have := (fw 436).2;omega) (fw 436).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 216,8)) (readSpaceCell e))) ?_
  refine Scoped.cons (g.observed (d := 438)
    (by change 438 + _ ≤ 1012;have := (fw 438).2;omega) (fw 438).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by change 440 + _ ≤ 1012;have := (fw 440).2;omega) (fw 440).1 (singleAccess
      (x := (.read,a.b.connection+840,8)) (show reads .linuxRV a.b (a.b.connection+840) 8 from .inl (g.connectionRead (i := 840) (by decide))))) ?_
  exact .empty

theorem hsKey (e : Loaded l a) (h : Active l a s 436 n)
    (index : mappedBytes (mapping a s) (cell .linuxRV a.b 216) 8 = 840)
    (data : mappedBytes (mapping a s) (a.b.connection+840) 8 = flags) :
    ∃ t, Path engine .linuxRV a.b (hsKeyLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t 444 n ∧ HasWord t 5 flags := by
  have g := e.geometry
  have p0 := h.atSite
  have ok : canRead a.b (cell .linuxRV a.b 216) 8 :=
    ⟨by decide,g.cellAlign (by decide) (by decide),readSpaceCell e⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 2) (dst := 10) (by decide +kernel)
    (inst436 s (e.controls _ p0.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 216 rfl (cell .linuxRV a.b 216) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [index] at r0 p1
  let u := regStep l.actualEntry 436 s 10 840
  change At (a := a) l u 438 at p1
  have hu : Active l a u 438 n := h.regNext p1 (by decide)
  have val : HasWord u 10 840 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 10) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst438 u (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ val hu.connection rfl
  rw [BitVec.add_comm (840 : Address) a.b.connection] at r1 p2
  let v := regStep l.actualEntry 438 u 10 (a.b.connection+840)
  change At (a := a) l v 440 at p2
  have hv : Active l a v 440 n := hu.regNext p2 (by decide)
  have addr : HasWord v 10 (a.b.connection+840) := word_set (validReg _ (by decide)) _
  have fit : canRead a.b (a.b.connection+840) 8 :=
    ⟨by decide,g.connAligned (i := 840) (by decide) (by decide),.inl (g.connectionRead (i := 840) (by decide))⟩
  obtain ⟨r2,p3⟩ := one_load8 e p2 (src := 10) (dst := 5) (by decide +kernel)
    (inst440 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ addr 0 rfl (a.b.connection+840) (BitVec.add_zero _) fit (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have result : mappedBytes (mapping a v) (a.b.connection+840) 8 = flags := data
  rw [result] at r2 p3
  let t := regStep l.actualEntry 440 v 5 flags
  change At (a := a) l t 444 at p3
  refine ⟨t,?_,rfl,hv.regNext p3 (by decide),word_set (validReg _ (by decide)) _⟩
  have first := r0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 436,fetchWidth (address l.actualEntry 436) 436,
    [(.read,reg s .x2+216,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have last := r2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 440,fetchWidth (address l.actualEntry 440) 440,
    [(.read,reg v .x10,8)]⟩] v t at last
  have ad : reg v .x10 = a.b.connection+840 := by
    have eq : v.regs.get? .x10 = some (a.b.connection+840) := addr
    simp [reg,eq]
  rw [ad] at last
  rw [hsKeyLog,e.located.entry]
  exact first.append (r1.path.append last)

end Quic.FramesOut.RISCV64
