import Proofs.QuicOnAckRISCV64HistoryProbeRead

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


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

namespace HistoryProbe

variable {v : Held} {i : Nat} {row : Range}

def belowLog (b : Buffers) : List Event :=
  [⟨address b.entry 214,fetchWidth (address b.entry 214) 214,[]⟩]

theorem belowScope (e : Loaded l a) : Scoped .linuxRV a.b (belowLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 214)
    (by change 214 + _ ≤ 752;have := (fw 214).2;omega) (fw 214).1 noAccess) ?_
  exact .empty

theorem below (e : Loaded l a) (h : Cursor l a q m v s 214 (i+1))
    (data : PairData a.b m i row) (lower : HasWord s 31 (wordAt m (pair a.b i))) (upper : HasWord s 30 (pair a.b i)) :
    ∃ t, Path engine .linuxRV a.b (belowLog a.b) s t ∧
      Cursor l a q m v t (if v.pn.toNat < row.smallest then 198 else 218) (i+1) ∧
      HasWord t 30 (pair a.b i) := by
  have act := h.active
  let u0 := s
  have br := one_bltu e act.atSite (lhs := 28) (rhs := 31)
    (target := 198) (by decide +kernel)
    (inst214 u0 (e.controls _ act.atSite.frame).2.2)
    (-16) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h.pn lower rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [data.low,decide_eq_true_eq] at br
  by_cases take : v.pn.toNat < row.smallest
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 214 u0 (address l.actualEntry 198)
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 214,
      fetchWidth (address l.actualEntry 214) 214,[]⟩] u0 t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩,jump_keeps upper (by decide) (by decide)⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.pn
    · exact h.ptr
    · exact h.progress
    · exact h.info
    · exact h.flags
    · exact h.selected
    · exact h.index
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 214 u0
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 214,
      fetchWidth (address l.actualEntry 214) 214,[]⟩] u0 t at run
    rw [← e.located.entry] at run
    refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩,skip_keeps upper (by decide) (by decide)⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.pn
    · exact h.ptr
    · exact h.progress
    · exact h.info
    · exact h.flags
    · exact h.selected
    · exact h.index

def aboveLog (b : Buffers) (i : Nat) : List Event :=
  [⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[(.read,pair b i+8,8)]⟩,
   ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[]⟩]

theorem aboveScope (e : Loaded l a) (data : PairData a.b m i row) : Scoped .linuxRV a.b (aboveLog a.b i) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 218)
    (by change 218 + _ ≤ 752;have := (fw 218).2;omega) (fw 218).1 (singleAccess
      (x := (.read,pair a.b i+8,8)) (.inr (.inr (.inl (data.right g)))))) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by change 222 + _ ≤ 752;have := (fw 222).2;omega) (fw 222).1 noAccess) ?_
  exact .empty

theorem above (e : Loaded l a) (h : Cursor l a q m v s 218 (i+1))
    (data : PairData a.b m i row) (upper : HasWord s 30 (pair a.b i)) :
    ∃ t, Path engine .linuxRV a.b (aboveLog a.b i) s t ∧
      Cursor l a q m v t (if row.largest < v.pn.toNat then 198 else 226) (i+1) := by
  have act := h.active
  let u0 := s
  have g := e.geometry
  have p0 := act.atSite
  have fit := subvalid g.pairs (data.right g)
  have same : wordAt (bytes a s) (pair a.b i+8) = wordAt m (pair a.b i+8) := by rw [h.mem]
  have src0 : HasWord u0 30 (pair a.b i) := upper
  have base0 : reg u0 .x30 = pair a.b i := by
    change u0.regs.get? .x30 = some (pair a.b i) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (pair a.b i+8) 8 := ⟨by decide,data.rightAligned g,.inr (.inr (.inl (data.right g)))⟩
  have val0 : mappedBytes (mapping a u0) (pair a.b i+8) 8 = wordAt m (pair a.b i+8) :=
    (mappedWord fit rfl).trans (same)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 30) (dst := 31) (by decide +kernel)
    (inst218 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 8 rfl (pair a.b i+8) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 218 u0 31 (wordAt m (pair a.b i+8))
  change At (a := a) l u1 222 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 218,
    fetchWidth (address l.actualEntry 218) 218,[(.read,reg u0 .x30+8,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 31 (wordAt m (pair a.b i+8)) := word_set (validReg _ (by decide)) _
  have br := one_bltu e p1 (lhs := 31) (rhs := 28)
    (target := 198) (by decide +kernel)
    (inst222 u1 (e.controls _ p1.frame).2.2)
    (-24) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    h1 (h.pn.regKeep (by decide)) rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [data.high,decide_eq_true_eq] at br
  by_cases take : row.largest < v.pn.toNat
  · rw [if_pos take,if_pos take] at br
    rw [if_pos take]
    obtain ⟨mv,pc⟩ := br
    let t := jumpStep l.actualEntry 222 u1 (address l.actualEntry 198)
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 222,
      fetchWidth (address l.actualEntry 222) 222,[]⟩] u1 t at run
    rw [← e.located.entry] at run
    refine ⟨t,r0.append run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals apply jump_keeps _ (by decide) (by decide)
    all_goals apply HasWord.regKeep _ (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.pn
    · exact h.ptr
    · exact h.progress
    · exact h.info
    · exact h.flags
    · exact h.selected
    · exact h.index
  · rw [if_neg take,if_neg take] at br
    rw [if_neg take]
    obtain ⟨mv,pc⟩ := br
    let t := skipStep l.actualEntry 222 u1
    have run := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 222,
      fetchWidth (address l.actualEntry 222) 222,[]⟩] u1 t at run
    rw [← e.located.entry] at run
    refine ⟨t,r0.append run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.mem,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals apply skip_keeps _ (by decide) (by decide)
    all_goals apply HasWord.regKeep _ (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.pn
    · exact h.ptr
    · exact h.progress
    · exact h.info
    · exact h.flags
    · exact h.selected
    · exact h.index


end HistoryProbe
end Quic.OnAck.RISCV64
