import Proofs.QuicOnAckGrowthLink
import Proofs.QuicOnAckRISCV64ClearBatch
import Proofs.QuicOnAckRISCV64GetSlot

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

theorem upper606 (e : Loaded l a) (h : At (origin := origin) (a := a) l s 606) :
    Runs a [observe (address l.actualEntry 606) 606 s] s
        (regStep l.actualEntry 606 s 7 65536) ∧
      At (origin := origin) (a := a) l (regStep l.actualEntry 606 s 7 65536) 608 := by
  apply one_reg e h (by decide +kernel) (inst606 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  change (executeLeaf (.C_LUI (16,r 7))).run _ = _
  unfold executeLeaf
  rw [show Quic.HeapFree.RISCV64.expand (expand (.C_LUI (16,r 7))) = .UTYPE (16,r 7,.LUI) by rfl]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 7 (validReg _ (by decide)) _]
  rfl

def growthValuesLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 604,fetchWidth (address b.entry 604) 604,[(.read,v+8,8)]⟩,
   ⟨address b.entry 606,fetchWidth (address b.entry 606) 606,[]⟩,
   ⟨address b.entry 608,fetchWidth (address b.entry 608) 608,[]⟩,
   ⟨address b.entry 610,fetchWidth (address b.entry 610) 610,[]⟩]

theorem growthValuesScope (e : Loaded l a) (data : RowData a.b u v row) : Scoped .linuxRV a.b (growthValuesLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 604)
    (by change 604 + _ ≤ 752;have := (fw 604).2;omega) (fw 604).1 (singleAccess
      (x := (.read,v+8,8)) (.inl (data.hit g (d := 8) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 606)
    (by change 606 + _ ≤ 752;have := (fw 606).2;omega) (fw 606).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 608)
    (by change 608 + _ ≤ 752;have := (fw 608).2;omega) (fw 608).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 610)
    (by change 610 + _ ≤ 752;have := (fw 610).2;omega) (fw 610).1 noAccess) ?_
  exact .empty

theorem growthValues (e : Loaded l a) (h : Indexed (origin := origin) l a q k m (unmark u v row) z n s 604)
    (ptr : HasWord s 10 v) (info : HasWord s 5 row.info)
    (data : RowData a.b u v row) :
    ∃ t, Path engine .linuxRV a.b (growthValuesLog a.b v) s t ∧
      Indexed (origin := origin) l a q k m (unmark u v row) z n t 614 ∧
      HasWord t 11 row.time ∧ HasWord t 12 (row.info &&& 65535) := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 8) (by decide)
  have fit := subvalid g.state hit
  have val := (h.sweep.bank.stateWord g hit).trans (data.unmarkTime g)
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 10 (v) := ptr
  have base0 : reg u0 .x10 = v := by
    change u0.regs.get? .x10 = some (v) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (v+8) 8 := ⟨by decide,data.align g (d := 8) (by decide) (by decide),.inl hit⟩
  have val0 : mappedBytes (mapping a u0) (v+8) 8 = row.time :=
    (mappedWord fit rfl).trans (val)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 10) (dst := 11) (by decide +kernel)
    (inst604 u0 (e.controls _ p0.frame).2.1) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 8 rfl (v+8) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 604 u0 11 (row.time)
  change At (origin := origin) (a := a) l u1 606 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 604,
    fetchWidth (address l.actualEntry 604) 604,[(.read,reg u0 .x10+8,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 11 (row.time) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := upper606 e p1
  let u2 := regStep l.actualEntry 606 u1 7 65536
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 606,fetchWidth (address l.actualEntry 606) 606,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 7 65536 := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_addi e (off := 608) p2 (src := 7) (dst := 7) (by decide +kernel)
    (inst608 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2 (-1) rfl
  let u3 := regStep l.actualEntry 608 u2 7 (65535)
  change At (origin := origin) (a := a) l u3 610 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 608,
    fetchWidth (address l.actualEntry 608) 608,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 7 (65535) := word_set (validReg _ (by decide)) _
  have src : HasWord u3 5 row.info := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact info
  obtain ⟨mv3,p4⟩ := one_and e p3 (lhs := 5) (rhs := 7) (dst := 12) (by decide +kernel)
    (inst610 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ src h3 rfl
  let u4 := regStep l.actualEntry 610 u3 12 (row.info &&& 65535)
  change At (origin := origin) (a := a) l u4 614 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 610,
    fetchWidth (address l.actualEntry 610) 610,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 12 (row.info &&& 65535) := word_set (validReg _ (by decide)) _
  refine ⟨u4,r0.append (r1.append (r2.append r3)),⟨⟨⟨p4,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩,?_,h4⟩
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.sp
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.arena
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.ranges
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.space
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.count
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.delay
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.connection
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h.sweep.batch
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h.sweep.selected
  · iterate 4 (apply HasWord.regKeep _ (by decide))
    exact h.index
  · iterate 3 (apply HasWord.regKeep _ (by decide))
    exact h1

end Quic.OnAck.RISCV64
