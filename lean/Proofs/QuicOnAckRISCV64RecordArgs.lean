import Proofs.QuicOnAckRISCV64CountGuard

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

def retireArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 286,fetchWidth (address b.entry 286) 286,[]⟩,
   ⟨address b.entry 288,fetchWidth (address b.entry 288) 288,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[]⟩,
   ⟨address b.entry 292,fetchWidth (address b.entry 292) 292,[]⟩,
   ⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[]⟩]

theorem retireArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (retireArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 286)
    (by change 286 + _ ≤ 752;have := (fw 286).2;omega) (fw 286).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 288)
    (by change 288 + _ ≤ 752;have := (fw 288).2;omega) (fw 288).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) (.inr (g.frameWord (off := 160) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 752;have := (fw 290).2;omega) (fw 290).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 292)
    (by change 292 + _ ≤ 752;have := (fw 292).2;omega) (fw 292).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 752;have := (fw 294).2;omega) (fw 294).1 noAccess) ?_
  exact .empty

theorem retireArgs (e : Loaded l a) (img : RecordImage a) (rest : Children RAMMachine)
    (h : Indexed (origin := origin) l a q k m u z n s 286)
    (scan : Scannable a.b u n) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a rest))
      ((retireArgsLog a.b).map Observation.step ++ recordRoute rest.Log a .retire) s t ∧
      Active (origin := origin) l a q t 300 ∧
      Installed .linuxRV a.b u (bytes a t) ((168,(recordInput a.b u n).word)::scanSlots a q k m z n) ∧
      HasWord t 22 n ∧ HasWord t 23 z.flags ∧ HasWord t 24 (k.ptr a.b) := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 286 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 22) (dst := 10) (by decide +kernel)
    (inst286 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.index rfl
  rw [show (0 : Address)+n = n by simp] at mv0 p1
  let u1 := regStep l.actualEntry 286 u0 10 (n)
  change At (origin := origin) (a := a) l u1 288 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 286,
    fetchWidth (address l.actualEntry 286) 286,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (n) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have ok1 := wordSlot (a := a) g (d := 160) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 288 u1 (a.physical (cell .linuxRV a.b 160)) 8
    ((n).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 10) (by decide +kernel)
    (inst288 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (n) (cell .linuxRV a.b 160) sp1 h1 160 rfl rfl ok1.1 ok1.1.2.1
  change At (origin := origin) (a := a) l u2 290 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 288) (w := n) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 288,
    fetchWidth (address l.actualEntry 288) 288,[(.write,reg u1 .x2 + 160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank := (h.bank e).push g (i := 160) (w := n) (by decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) m1
  have c : HasWord u2 9 a.b.connection := (act.connection.regKeep (by decide)).storeKeep
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst290 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl c rfl
  rw [show (0 : Address)+a.b.connection = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 290 u2 10 (a.b.connection)
  change At (origin := origin) (a := a) l u3 292 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 290,
    fetchWidth (address l.actualEntry 290) 290,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  obtain ⟨mv3,p4⟩ := one_addi e (off := 292) p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst292 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp3 160 rfl
  let u4 := regStep l.actualEntry 292 u3 11 (recordIn .linuxRV a.b)
  change At (origin := origin) (a := a) l u4 294 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 292,
    fetchWidth (address l.actualEntry 292) 292,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 11 (recordIn .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  obtain ⟨mv4,p5⟩ := one_addi e (off := 294) p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst294 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 168 rfl
  let u5 := regStep l.actualEntry 294 u4 12 (recordOut .linuxRV a.b)
  change At (origin := origin) (a := a) l u5 296 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 294,
    fetchWidth (address l.actualEntry 294) 294,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 12 (recordOut .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have ready : Active (origin := origin) l a q u5 296 ∧ HasWord u5 22 n ∧ HasWord u5 23 z.flags ∧ HasWord u5 24 (k.ptr a.b) := by
    refine ⟨⟨p5,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
    all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
    all_goals apply HasWord.storeKeep
    all_goals apply HasWord.regKeep _ (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.index
    · exact h.sweep.batch
    · exact h.sweep.selected
  obtain ⟨t,call,back,slots,pos,batch,sel⟩ := lookupRecord e img rest (slots := scanSlots a q k m z n)
    .retire scan ready.1 bank (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved])
    ((h3.regKeep (by decide)).regKeep (by decide)) (h4.regKeep (by decide)) h5
  exact ⟨t,.append (.block (r0.append (r1.append (r2.append (r3.append (r4))))) (retireArgsScope e)) call,back,slots,
    pos _ ready.2.1,batch _ ready.2.2.1,sel _ ready.2.2.2⟩

def growthArgsLog (b : Buffers) : List Event :=
  [⟨address b.entry 556,fetchWidth (address b.entry 556) 556,[]⟩,
   ⟨address b.entry 558,fetchWidth (address b.entry 558) 558,[(.write,cell .linuxRV b 160,8)]⟩,
   ⟨address b.entry 560,fetchWidth (address b.entry 560) 560,[]⟩,
   ⟨address b.entry 562,fetchWidth (address b.entry 562) 562,[]⟩,
   ⟨address b.entry 564,fetchWidth (address b.entry 564) 564,[]⟩]

theorem growthArgsScope (e : Loaded l a) : Scoped .linuxRV a.b (growthArgsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 556)
    (by change 556 + _ ≤ 752;have := (fw 556).2;omega) (fw 556).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 558)
    (by change 558 + _ ≤ 752;have := (fw 558).2;omega) (fw 558).1 (singleAccess
      (x := (.write,cell .linuxRV a.b 160,8)) (.inr (g.frameWord (off := 160) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 560)
    (by change 560 + _ ≤ 752;have := (fw 560).2;omega) (fw 560).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 562)
    (by change 562 + _ ≤ 752;have := (fw 562).2;omega) (fw 562).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 564)
    (by change 564 + _ ≤ 752;have := (fw 564).2;omega) (fw 564).1 noAccess) ?_
  exact .empty

theorem growthArgs (e : Loaded l a) (img : RecordImage a) (rest : Children RAMMachine)
    (h : Indexed (origin := origin) l a q k m u z n s 556)
    (scan : Scannable a.b u n) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a (recordChildren a rest))
      ((growthArgsLog a.b).map Observation.step ++ recordRoute rest.Log a .growth) s t ∧
      Active (origin := origin) l a q t 570 ∧
      Installed .linuxRV a.b u (bytes a t) ((168,(recordInput a.b u n).word)::scanSlots a q k m z n) ∧
      HasWord t 22 n ∧ HasWord t 23 z.flags ∧ HasWord t 24 (k.ptr a.b) := by
  have g := e.geometry
  have act := h.sweep.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 556 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 22) (dst := 10) (by decide +kernel)
    (inst556 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.index rfl
  rw [show (0 : Address)+n = n by simp] at mv0 p1
  let u1 := regStep l.actualEntry 556 u0 10 (n)
  change At (origin := origin) (a := a) l u1 558 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 556,
    fetchWidth (address l.actualEntry 556) 556,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (n) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := act.sp.regKeep (by decide)
  have ok1 := wordSlot (a := a) g (d := 160) (by decide) (by decide)
  let u2 := storeStep l.actualEntry 558 u1 (a.physical (cell .linuxRV a.b 160)) 8
    ((n).setWidth (8*8))
  obtain ⟨mv1,p2⟩ := one_store8 e p1 (base := 2) (src := 10) (by decide +kernel)
    (inst558 u1 (e.controls _ p1.frame).2.1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ (n) (cell .linuxRV a.b 160) sp1 h1 160 rfl rfl ok1.1 ok1.1.2.1
  change At (origin := origin) (a := a) l u2 560 at p2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.storeKeep
  have m1 := slot_store (off := 558) (w := n) (s := u1) e ok1
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 558,
    fetchWidth (address l.actualEntry 558) 558,[(.write,reg u1 .x2 + 160,8)]⟩] u1 u2 at r1
  rw [← e.located.entry,reg2 sp1] at r1
  have bank := (h.bank e).push g (i := 160) (w := n) (by decide) (by decide) (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved]) m1
  have c : HasWord u2 9 a.b.connection := (act.connection.regKeep (by decide)).storeKeep
  obtain ⟨mv2,p3⟩ := one_add e p2 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst560 u2 (e.controls _ p2.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl c rfl
  rw [show (0 : Address)+a.b.connection = a.b.connection by simp] at mv2 p3
  let u3 := regStep l.actualEntry 560 u2 10 (a.b.connection)
  change At (origin := origin) (a := a) l u3 562 at p3
  have r2 := mv2.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 560,
    fetchWidth (address l.actualEntry 560) 560,[]⟩] u2 u3 at r2
  rw [← e.located.entry] at r2
  have h3 : HasWord u3 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  obtain ⟨mv3,p4⟩ := one_addi e (off := 562) p3 (src := 2) (dst := 11) (by decide +kernel)
    (inst562 u3 (e.controls _ p3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp3 160 rfl
  let u4 := regStep l.actualEntry 562 u3 11 (recordIn .linuxRV a.b)
  change At (origin := origin) (a := a) l u4 564 at p4
  have r3 := mv3.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 562,
    fetchWidth (address l.actualEntry 562) 562,[]⟩] u3 u4 at r3
  rw [← e.located.entry] at r3
  have h4 : HasWord u4 11 (recordIn .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  obtain ⟨mv4,p5⟩ := one_addi e (off := 564) p4 (src := 2) (dst := 12) (by decide +kernel)
    (inst564 u4 (e.controls _ p4.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp4 168 rfl
  let u5 := regStep l.actualEntry 564 u4 12 (recordOut .linuxRV a.b)
  change At (origin := origin) (a := a) l u5 566 at p5
  have r4 := mv4.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 564,
    fetchWidth (address l.actualEntry 564) 564,[]⟩] u4 u5 at r4
  rw [← e.located.entry] at r4
  have h5 : HasWord u5 12 (recordOut .linuxRV a.b) := word_set (validReg _ (by decide)) _
  have ready : Active (origin := origin) l a q u5 566 ∧ HasWord u5 22 n ∧ HasWord u5 23 z.flags ∧ HasWord u5 24 (k.ptr a.b) := by
    refine ⟨⟨p5,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
    all_goals iterate 3 (apply HasWord.regKeep _ (by decide))
    all_goals apply HasWord.storeKeep
    all_goals apply HasWord.regKeep _ (by decide)
    · exact act.sp
    · exact act.arena
    · exact act.ranges
    · exact act.space
    · exact act.count
    · exact act.delay
    · exact act.connection
    · exact h.index
    · exact h.sweep.batch
    · exact h.sweep.selected
  obtain ⟨t,call,back,slots,pos,batch,sel⟩ := lookupRecord e img rest (slots := scanSlots a q k m z n)
    .growth scan ready.1 bank (by unfold scanSlots localSlots;split <;> simp [stageSlots,frozen,saved])
    ((h3.regKeep (by decide)).regKeep (by decide)) (h4.regKeep (by decide)) h5
  exact ⟨t,.append (.block (r0.append (r1.append (r2.append (r3.append (r4))))) (growthArgsScope e)) call,back,slots,
    pos _ ready.2.1,batch _ ready.2.2.1,sel _ ready.2.2.2⟩

end Quic.OnAck.RISCV64
