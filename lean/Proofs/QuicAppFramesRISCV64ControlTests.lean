import Proofs.QuicAppFramesRISCV64GateSites
import Proofs.QuicAppFramesRISCV64GuardSites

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
set_option maxHeartbeats 12000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}

def guardWord (b : Buffers) (s : RAMMachine) (a : Invocation) :=
  mappedBytes (mapping a s) (b.connection+72) 8

theorem flagRange {p : Quic.Put24.Contract.Profile} {b : Buffers} (g : Geometry p b) :
    Quic.HeapFree.Registered.inside b.state (b.connection+72) 8 ∧ (b.connection+72).toNat%8 = 0 :=
  ⟨g.connectionRead (i := 72) (by decide),g.connectionAligned (d := 72) (by decide) (by decide)⟩

def flagDoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 68,fetchWidth (address b.entry 68) 68,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 72,fetchWidth (address b.entry 72) 72,[]⟩,
   ⟨address b.entry 76,fetchWidth (address b.entry 76) 76,[]⟩]

theorem flagDoneScope (e : Loaded l a) : Scoped .linuxRV a.b (flagDoneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 68)
    (by change 68 + _ ≤ 774;have := (fw 68).2;omega) (fw 68).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 72)
    (by change 72 + _ ≤ 774;have := (fw 72).2;omega) (fw 72).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 76)
    (by change 76 + _ ≤ 774;have := (fw 76).2;omega) (fw 76).1 noAccess) ?_
  exact .empty

theorem flagDone (e : Loaded l a) (h : Active l a s 68 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagDoneLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 64 = 0 then 150 else 80) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst68 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 68 s 5 (flags)
  change At (a := a) l u1 72 at p1
  have a1 : Active l a u1 72 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst72 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 64 rfl
  let u2 := regStep l.actualEntry 72 u1 5 (flags &&& 64)
  change At (a := a) l u2 76 at p2
  have a2 : Active l a u2 76 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 64) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 150) (by decide +kernel)
    (inst76 u2 (e.controls _ p2.frame).2.2) .eq 74 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 68,fetchWidth (address l.actualEntry 68) 68,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 72,fetchWidth (address l.actualEntry 72) 72,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 68,fetchWidth (address l.actualEntry 68) 68,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 64) 0 =
      decide (flags &&& 64 = 0) := by rfl
  simp only [test] at branch
  rw [flagDoneLog,e.located.entry]
  by_cases take : flags &&& 64 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def roomResponseLog (b : Buffers) : List Event :=
  [⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩,
   ⟨address b.entry 168,fetchWidth (address b.entry 168) 168,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩]

theorem roomResponseScope (e : Loaded l a) : Scoped .linuxRV a.b (roomResponseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 164)
    (by change 164 + _ ≤ 774;have := (fw 164).2;omega) (fw 164).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by change 168 + _ ≤ 774;have := (fw 168).2;omega) (fw 168).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 774;have := (fw 170).2;omega) (fw 170).1 noAccess) ?_
  exact .empty

theorem roomResponse (e : Loaded l a) (h : Active l a s 164 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (roomResponseLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.q.room - n < 9 then 260 else 174) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 6) (by decide +kernel)
    (inst164 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 164 s 6 (a.b.atByte a.b.q.room - a.b.atByte n)
  change At (a := a) l u1 168 at p1
  have a1 : Active l a u1 168 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (a.b.atByte a.b.q.room - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst168 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 9 rfl
  let u2 := regStep l.actualEntry 168 u1 7 (9)
  change At (a := a) l u2 170 at p2
  have a2 : Active l a u2 170 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 7 (9) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 6 (a.b.atByte a.b.q.room - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 260) (by decide +kernel)
    (inst170 u2 (e.controls _ p2.frame).2.2) 90 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 164,fetchWidth (address l.actualEntry 164) 164,[]⟩,
       ⟨address l.actualEntry 168,fetchWidth (address l.actualEntry 168) 168,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.atByte a.b.q.room - a.b.atByte n).toNat < (9 : Address).toNat) =
      decide (a.b.q.room - n < 9) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomResponseLog,e.located.entry]
  by_cases take : a.b.q.room - n < 9
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def roomRetireLog (b : Buffers) : List Event :=
  [⟨address b.entry 270,fetchWidth (address b.entry 270) 270,[]⟩,
   ⟨address b.entry 274,fetchWidth (address b.entry 274) 274,[]⟩,
   ⟨address b.entry 276,fetchWidth (address b.entry 276) 276,[]⟩]

theorem roomRetireScope (e : Loaded l a) : Scoped .linuxRV a.b (roomRetireLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 270)
    (by change 270 + _ ≤ 774;have := (fw 270).2;omega) (fw 270).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 274)
    (by change 274 + _ ≤ 774;have := (fw 274).2;omega) (fw 274).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 276)
    (by change 276 + _ ≤ 774;have := (fw 276).2;omega) (fw 276).1 noAccess) ?_
  exact .empty

theorem roomRetire (e : Loaded l a) (h : Active l a s 270 n) (fit : n ≤ a.b.q.room) {seq : Address} (seqAt : HasWord s 22 seq) :
    ∃ t, Path engine .linuxRV a.b (roomRetireLog a.b) s t ∧ t.mem = s.mem ∧ HasWord t 22 seq ∧
      Active l a t (if a.b.q.room - n < 9 then 376 else 280) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 6) (by decide +kernel)
    (inst270 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 270 s 6 (a.b.atByte a.b.q.room - a.b.atByte n)
  change At (a := a) l u1 274 at p1
  have a1 : Active l a u1 274 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (a.b.atByte a.b.q.room - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst274 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 9 rfl
  let u2 := regStep l.actualEntry 274 u1 7 (9)
  change At (a := a) l u2 276 at p2
  have a2 : Active l a u2 276 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 7 (9) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 6 (a.b.atByte a.b.q.room - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 376) (by decide +kernel)
    (inst276 u2 (e.controls _ p2.frame).2.2) 100 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 270,fetchWidth (address l.actualEntry 270) 270,[]⟩,
       ⟨address l.actualEntry 274,fetchWidth (address l.actualEntry 274) 274,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.atByte a.b.q.room - a.b.atByte n).toNat < (9 : Address).toNat) =
      decide (a.b.q.room - n < 9) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomRetireLog,e.located.entry]
  have seqAt2 : HasWord u2 22 seq := (seqAt.regKeep (by decide)).regKeep (by decide)
  by_cases take : a.b.q.room - n < 9
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,jump_keeps seqAt2 (by decide) (by decide),a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,skip_keeps seqAt2 (by decide) (by decide),a2.skipNext branch.2⟩

def flagDataLog (b : Buffers) : List Event :=
  [⟨address b.entry 376,fetchWidth (address b.entry 376) 376,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 380,fetchWidth (address b.entry 380) 380,[]⟩,
   ⟨address b.entry 384,fetchWidth (address b.entry 384) 384,[]⟩]

theorem flagDataScope (e : Loaded l a) : Scoped .linuxRV a.b (flagDataLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 376)
    (by change 376 + _ ≤ 774;have := (fw 376).2;omega) (fw 376).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 380)
    (by change 380 + _ ≤ 774;have := (fw 380).2;omega) (fw 380).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 384)
    (by change 384 + _ ≤ 774;have := (fw 384).2;omega) (fw 384).1 noAccess) ?_
  exact .empty

theorem flagData (e : Loaded l a) (h : Active l a s 376 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagDataLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 128 = 0 then 504 else 388) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst376 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 376 s 5 (flags)
  change At (a := a) l u1 380 at p1
  have a1 : Active l a u1 380 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst380 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 128 rfl
  let u2 := regStep l.actualEntry 380 u1 5 (flags &&& 128)
  change At (a := a) l u2 384 at p2
  have a2 : Active l a u2 384 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 128) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 504) (by decide +kernel)
    (inst384 u2 (e.controls _ p2.frame).2.2) .eq 120 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 376,fetchWidth (address l.actualEntry 376) 376,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 380,fetchWidth (address l.actualEntry 380) 380,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 376,fetchWidth (address l.actualEntry 376) 376,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 128) 0 =
      decide (flags &&& 128 = 0) := by rfl
  simp only [test] at branch
  rw [flagDataLog,e.located.entry]
  by_cases take : flags &&& 128 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def roomDataLog (b : Buffers) : List Event :=
  [⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[]⟩,
   ⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[]⟩,
   ⟨address b.entry 394,fetchWidth (address b.entry 394) 394,[]⟩]

theorem roomDataScope (e : Loaded l a) : Scoped .linuxRV a.b (roomDataLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 388)
    (by change 388 + _ ≤ 774;have := (fw 388).2;omega) (fw 388).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 774;have := (fw 392).2;omega) (fw 392).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by change 394 + _ ≤ 774;have := (fw 394).2;omega) (fw 394).1 noAccess) ?_
  exact .empty

theorem roomData (e : Loaded l a) (h : Active l a s 388 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (roomDataLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.q.room - n < 9 then 504 else 398) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 6) (by decide +kernel)
    (inst388 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 388 s 6 (a.b.atByte a.b.q.room - a.b.atByte n)
  change At (a := a) l u1 392 at p1
  have a1 : Active l a u1 392 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (a.b.atByte a.b.q.room - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst392 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 9 rfl
  let u2 := regStep l.actualEntry 392 u1 7 (9)
  change At (a := a) l u2 394 at p2
  have a2 : Active l a u2 394 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 7 (9) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 6 (a.b.atByte a.b.q.room - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 504) (by decide +kernel)
    (inst394 u2 (e.controls _ p2.frame).2.2) 110 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 388,fetchWidth (address l.actualEntry 388) 388,[]⟩,
       ⟨address l.actualEntry 392,fetchWidth (address l.actualEntry 392) 392,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.atByte a.b.q.room - a.b.atByte n).toNat < (9 : Address).toNat) =
      decide (a.b.q.room - n < 9) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomDataLog,e.located.entry]
  by_cases take : a.b.q.room - n < 9
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def flagStreamsLog (b : Buffers) : List Event :=
  [⟨address b.entry 504,fetchWidth (address b.entry 504) 504,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 508,fetchWidth (address b.entry 508) 508,[]⟩,
   ⟨address b.entry 512,fetchWidth (address b.entry 512) 512,[]⟩]

theorem flagStreamsScope (e : Loaded l a) : Scoped .linuxRV a.b (flagStreamsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 504)
    (by change 504 + _ ≤ 774;have := (fw 504).2;omega) (fw 504).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 508)
    (by change 508 + _ ≤ 774;have := (fw 508).2;omega) (fw 508).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by change 512 + _ ≤ 774;have := (fw 512).2;omega) (fw 512).1 noAccess) ?_
  exact .empty

theorem flagStreams (e : Loaded l a) (h : Active l a s 504 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagStreamsLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 256 = 0 then 632 else 516) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst504 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 504 s 5 (flags)
  change At (a := a) l u1 508 at p1
  have a1 : Active l a u1 508 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst508 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 256 rfl
  let u2 := regStep l.actualEntry 508 u1 5 (flags &&& 256)
  change At (a := a) l u2 512 at p2
  have a2 : Active l a u2 512 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 256) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 632) (by decide +kernel)
    (inst512 u2 (e.controls _ p2.frame).2.2) .eq 120 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 504,fetchWidth (address l.actualEntry 504) 504,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 508,fetchWidth (address l.actualEntry 508) 508,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 504,fetchWidth (address l.actualEntry 504) 504,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 256) 0 =
      decide (flags &&& 256 = 0) := by rfl
  simp only [test] at branch
  rw [flagStreamsLog,e.located.entry]
  by_cases take : flags &&& 256 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def roomStreamsLog (b : Buffers) : List Event :=
  [⟨address b.entry 516,fetchWidth (address b.entry 516) 516,[]⟩,
   ⟨address b.entry 520,fetchWidth (address b.entry 520) 520,[]⟩,
   ⟨address b.entry 522,fetchWidth (address b.entry 522) 522,[]⟩]

theorem roomStreamsScope (e : Loaded l a) : Scoped .linuxRV a.b (roomStreamsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 516)
    (by change 516 + _ ≤ 774;have := (fw 516).2;omega) (fw 516).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 520)
    (by change 520 + _ ≤ 774;have := (fw 520).2;omega) (fw 520).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 522)
    (by change 522 + _ ≤ 774;have := (fw 522).2;omega) (fw 522).1 noAccess) ?_
  exact .empty

theorem roomStreams (e : Loaded l a) (h : Active l a s 516 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (roomStreamsLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.q.room - n < 9 then 632 else 526) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 6) (by decide +kernel)
    (inst516 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 516 s 6 (a.b.atByte a.b.q.room - a.b.atByte n)
  change At (a := a) l u1 520 at p1
  have a1 : Active l a u1 520 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (a.b.atByte a.b.q.room - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst520 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 9 rfl
  let u2 := regStep l.actualEntry 520 u1 7 (9)
  change At (a := a) l u2 522 at p2
  have a2 : Active l a u2 522 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 7 (9) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 6 (a.b.atByte a.b.q.room - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 632) (by decide +kernel)
    (inst522 u2 (e.controls _ p2.frame).2.2) 110 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 516,fetchWidth (address l.actualEntry 516) 516,[]⟩,
       ⟨address l.actualEntry 520,fetchWidth (address l.actualEntry 520) 520,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.atByte a.b.q.room - a.b.atByte n).toNat < (9 : Address).toNat) =
      decide (a.b.q.room - n < 9) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomStreamsLog,e.located.entry]
  by_cases take : a.b.q.room - n < 9
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

end Quic.AppFrames.RISCV64
