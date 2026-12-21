import Proofs.QuicOnAckRISCV64HistoryGuard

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

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def trailerLog (b : Buffers) : List Event :=
  [⟨address b.entry 152,fetchWidth (address b.entry 152) 152,[]⟩,
   ⟨address b.entry 156,fetchWidth (address b.entry 156) 156,[(.read,b.connection+2200,8)]⟩,
   ⟨address b.entry 160,fetchWidth (address b.entry 160) 160,[]⟩,
   ⟨address b.entry 162,fetchWidth (address b.entry 162) 162,[]⟩,
   ⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩]

theorem trailerScope (e : Loaded l a) : Scoped .linuxRV a.b (trailerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 152)
    (by change 152 + _ ≤ 752;have := (fw 152).2;omega) (fw 152).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by change 156 + _ ≤ 752;have := (fw 156).2;omega) (fw 156).1 (singleAccess
      (x := (.read,a.b.connection+2200,8)) (.inl (g.connHit (d := 2200) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by change 160 + _ ≤ 752;have := (fw 160).2;omega) (fw 160).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 162)
    (by change 162 + _ ≤ 752;have := (fw 162).2;omega) (fw 162).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by change 164 + _ ≤ 752;have := (fw 164).2;omega) (fw 164).1 noAccess) ?_
  exact .empty

theorem locateTrailer (e : Loaded l a) (h : Sweep l a q k m u z s 152)
    (sentBase : HasWord s 5 (sent a.b u)) :
    ∃ t, Path engine .linuxRV a.b (trailerLog a.b) s t ∧
      Sweep l a q k m u z t 166 ∧ HasWord t 5 (trailer a.b u) := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2200) (n := 8) (by decide) (by decide)
  have fit := subvalid g.state hit
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 152) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst152 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 152 u0 31 (a.b.connection+2047)
  change At (a := a) l u1 156 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 152,
    fetchWidth (address l.actualEntry 152) 152,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 31 (a.b.connection+2047) := h1
  have base1 : reg u1 .x31 = a.b.connection+2047 := by
    change u1.regs.get? .x31 = some (a.b.connection+2047) at src1
    simp [reg,src1]
  have rd1 : canRead a.b (a.b.connection+2200) 8 := ⟨by decide,g.connAligned (d := 2200) (by decide) (by decide),.inl hit⟩
  have val1 : mappedBytes (mapping a u1) (a.b.connection+2200) 8 = capacity a.b u :=
    (mappedWord fit rfl).trans (h.bank.field g (d := 2200) (by decide))
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 31) (dst := 6) (by decide +kernel)
    (inst156 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 153 rfl (a.b.connection+2200) (by rw [BitVec.add_assoc];rfl) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 156 u1 6 (capacity a.b u)
  change At (a := a) l u2 160 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 156,
    fetchWidth (address l.actualEntry 156) 156,[(.read,reg u1 .x31+153,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,base1,BitVec.add_assoc] at r1
  have h2 : HasWord u2 6 (capacity a.b u) := word_set (validReg _ (by decide)) _
  obtain ⟨mv2,p3⟩ := one_slli e (off := 160) p2 (src := 6) (dst := 6) (by decide +kernel)
    (inst160 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h2 7 rfl
  let u3 := regStep l.actualEntry 160 u2 6 (capacity a.b u <<< 7)
  change At (a := a) l u3 162 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 160,
    fetchWidth (address l.actualEntry 160) 160,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 6 (capacity a.b u <<< 7) := word_set (validReg _ (by decide)) _
  have start : HasWord u3 5 (sent a.b u) := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact sentBase
  obtain ⟨mv3,p4⟩ := one_add e p3 (lhs := 5) (rhs := 6) (dst := 5) (by decide +kernel)
    (inst162 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ start h3 rfl
  let u4 := regStep l.actualEntry 162 u3 5 (sent a.b u + (capacity a.b u <<< 7))
  change At (a := a) l u4 164 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 162,
    fetchWidth (address l.actualEntry 162) 162,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 5 (sent a.b u + (capacity a.b u <<< 7)) := word_set (validReg _ (by decide)) _
  have arena : HasWord u4 25 a.b.arena := by
    iterate 4 (apply HasWord.regKeep _ (by decide))
    exact act.arena
  obtain ⟨mv4,p5⟩ := one_add e p4 (lhs := 5) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst164 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h4 arena rfl
  rw [BitVec.add_comm _ a.b.arena] at mv4 p5
  let u5 := regStep l.actualEntry 164 u4 5 (trailer a.b u)
  change At (a := a) l u5 166 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 164,
    fetchWidth (address l.actualEntry 164) 164,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 5 (trailer a.b u) := word_set (validReg _ (by decide)) _
  refine ⟨u5,r0.append (r1.append (r2.append (r3.append (r4)))),⟨⟨p5,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,h5⟩
  all_goals iterate 5 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

def arrayLog (b : Buffers) (v : Address) : List Event :=
  [⟨address b.entry 166,fetchWidth (address b.entry 166) 166,[(.read,v+16,8)]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[(.read,v,8)]⟩,
   ⟨address b.entry 174,fetchWidth (address b.entry 174) 174,[]⟩]

theorem arrayScope (e : Loaded l a) (layout : Block24 a.b v) : Scoped .linuxRV a.b (arrayLog a.b v) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 166)
    (by change 166 + _ ≤ 752;have := (fw 166).2;omega) (fw 166).1 (singleAccess
      (x := (.read,v+16,8)) (.inl (layout.hit g (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 752;have := (fw 170).2;omega) (fw 170).1 (singleAccess
      (x := (.read,v,8)) (.inl (layout.first g)))) ?_
  refine Scoped.cons (g.observed (d := 174)
    (by change 174 + _ ≤ 752;have := (fw 174).2;omega) (fw 174).1 noAccess) ?_
  exact .empty

theorem locateArray (e : Loaded l a) (h : Sweep l a q k m u z s 166)
    (pointer : HasWord s 5 (trailer a.b u)) (layout : Block24 a.b (trailer a.b u)) :
    ∃ t, Path engine .linuxRV a.b (arrayLog a.b (trailer a.b u)) s t ∧
      Walking l a q k m u z (historyBase a.b u) (historyCount a.b u) t 176 := by
  have g := e.geometry
  have act := h.active
  have hit0 := layout.hit g (d := 16) (by decide)
  have hit1 := layout.first g
  have fit0 := subvalid g.state hit0
  have fit1 := subvalid g.state hit1
  let u0 := s
  have p0 := act.atSite
  have src0 : HasWord u0 5 (trailer a.b u) := pointer
  have base0 : reg u0 .x5 = trailer a.b u := by
    change u0.regs.get? .x5 = some (trailer a.b u) at src0
    simp [reg,src0]
  have rd0 : canRead a.b (trailer a.b u+16) 8 := ⟨by decide,layout.align g (d := 16) (by decide) (by decide),.inl hit0⟩
  have val0 : mappedBytes (mapping a u0) (trailer a.b u+16) 8 = historyCount a.b u :=
    (mappedWord fit0 rfl).trans (h.bank.stateWord g hit0)
  obtain ⟨mv0,p1⟩ := one_load8 e p0 (src := 5) (dst := 6) (by decide +kernel)
    (inst166 u0 (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src0 16 rfl (trailer a.b u+16) rfl rd0 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at mv0 p1
  let u1 := regStep l.actualEntry 166 u0 6 (historyCount a.b u)
  change At (a := a) l u1 170 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 166,
    fetchWidth (address l.actualEntry 166) 166,[(.read,reg u0 .x5+16,8)]⟩] u0 u1 at r0
  rw [← e.located.entry,base0] at r0
  have h1 : HasWord u1 6 (historyCount a.b u) := word_set (validReg _ (by decide)) _
  have src1 : HasWord u1 5 (trailer a.b u) := pointer.regKeep (by decide)
  have base1 : reg u1 .x5 = trailer a.b u := by
    change u1.regs.get? .x5 = some (trailer a.b u) at src1
    simp [reg,src1]
  have rd1 : canRead a.b (trailer a.b u) 8 := ⟨by decide,layout.aligned,.inl hit1⟩
  have val1 : mappedBytes (mapping a u1) (trailer a.b u) 8 = wordAt u (trailer a.b u) :=
    (mappedWord fit1 rfl).trans (h.bank.stateWord g hit1)
  obtain ⟨mv1,p2⟩ := one_load8 e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst170 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ src1 0 rfl (trailer a.b u) (by simp;rfl) rd1 (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at mv1 p2
  let u2 := regStep l.actualEntry 170 u1 5 (wordAt u (trailer a.b u))
  change At (a := a) l u2 174 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 170,
    fetchWidth (address l.actualEntry 170) 170,[(.read,reg u1 .x5,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,base1] at r1
  have h2 : HasWord u2 5 (wordAt u (trailer a.b u)) := word_set (validReg _ (by decide)) _
  have arena : HasWord u2 25 a.b.arena := by
    iterate 2 (apply HasWord.regKeep _ (by decide))
    exact act.arena
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 5) (rhs := 25) (dst := 5) (by decide +kernel)
    (inst174 u2 (e.controls _ p2.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h2 arena rfl
  rw [BitVec.add_comm _ a.b.arena] at mv2 p3
  let u3 := regStep l.actualEntry 174 u2 5 (historyBase a.b u)
  change At (a := a) l u3 176 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 174,
    fetchWidth (address l.actualEntry 174) 174,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 5 (historyBase a.b u) := word_set (validReg _ (by decide)) _
  refine ⟨u3,r0.append (r1.append (r2)),⟨⟨p3,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,h3,
    (h1.regKeep (by decide)).regKeep (by decide)⟩
  all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

end Quic.OnAck.RISCV64
