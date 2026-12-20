import Proofs.QuicStreamOutRISCV64Active

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}

def flagResetLog (b : Buffers) : List Event :=
  [⟨address b.entry 88,fetchWidth (address b.entry 88) 88,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 92,fetchWidth (address b.entry 92) 92,[]⟩,
   ⟨address b.entry 96,fetchWidth (address b.entry 96) 96,[]⟩]

theorem flagResetScope (e : Loaded l a) : Scoped .linuxRV a.b (flagResetLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 88)
    (by change 88 + _ ≤ 1040;have := (fw 88).2;omega) (fw 88).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 92)
    (by change 92 + _ ≤ 1040;have := (fw 92).2;omega) (fw 92).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 96)
    (by change 96 + _ ≤ 1040;have := (fw 96).2;omega) (fw 96).1 noAccess) ?_
  exact .empty

theorem flagReset (e : Loaded l a) (h : Active l a s 88 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagResetLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 512 = 0 then 290 else 100) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,e.geometry.flagRange.2,.inl e.geometry.flagRange.1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst88 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 88 s 5 (flags)
  change At (a := a) l u1 92 at p1
  have a1 : Active l a u1 92 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst92 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 512 rfl
  let u2 := regStep l.actualEntry 92 u1 5 (flags &&& 512)
  change At (a := a) l u2 96 at p2
  have a2 : Active l a u2 96 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 512) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 290) (by decide +kernel)
    (inst96 u2 (e.controls _ p2.frame).2.2) .eq 194 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 88,fetchWidth (address l.actualEntry 88) 88,[(.read,a.b.stream+48,8)]⟩,
       ⟨address l.actualEntry 92,fetchWidth (address l.actualEntry 92) 92,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 88,fetchWidth (address l.actualEntry 88) 88,
      [(.read,reg s .x18+48,8)]⟩] s u1 at first
    have base : reg s .x18 = a.b.stream := by
      have start : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 512) 0 =
      decide (flags &&& 512 = 0) := by rfl
  simp only [test] at branch
  rw [flagResetLog,e.located.entry]
  by_cases take : flags &&& 512 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def roomResetLog (b : Buffers) : List Event :=
  [⟨address b.entry 100,fetchWidth (address b.entry 100) 100,[]⟩,
   ⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[]⟩,
   ⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[]⟩]

theorem roomResetScope (e : Loaded l a) : Scoped .linuxRV a.b (roomResetLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 100)
    (by change 100 + _ ≤ 1040;have := (fw 100).2;omega) (fw 100).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 104)
    (by change 104 + _ ≤ 1040;have := (fw 104).2;omega) (fw 104).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 106)
    (by change 106 + _ ≤ 1040;have := (fw 106).2;omega) (fw 106).1 noAccess) ?_
  exact .empty

theorem roomReset (e : Loaded l a) (h : Active l a s 100 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (roomResetLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.q.room - n < 25 then 290 else 110) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 6) (by decide +kernel)
    (inst100 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 100 s 6 (a.b.limit - a.b.atByte n)
  change At (a := a) l u1 104 at p1
  have a1 : Active l a u1 104 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (a.b.limit - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst104 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 25 rfl
  let u2 := regStep l.actualEntry 104 u1 7 (25)
  change At (a := a) l u2 106 at p2
  have a2 : Active l a u2 106 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 7 (25) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 6 (a.b.limit - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 290) (by decide +kernel)
    (inst106 u2 (e.controls _ p2.frame).2.2) 184 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 100,fetchWidth (address l.actualEntry 100) 100,[]⟩,
       ⟨address l.actualEntry 104,fetchWidth (address l.actualEntry 104) 104,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.limit - a.b.atByte n).toNat < (25 : Address).toNat) =
      decide (a.b.q.room - n < 25) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomResetLog,e.located.entry]
  by_cases take : a.b.q.room - n < 25
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def flagStopLog (b : Buffers) : List Event :=
  [⟨address b.entry 290,fetchWidth (address b.entry 290) 290,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 294,fetchWidth (address b.entry 294) 294,[]⟩,
   ⟨address b.entry 298,fetchWidth (address b.entry 298) 298,[]⟩]

theorem flagStopScope (e : Loaded l a) : Scoped .linuxRV a.b (flagStopLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 290)
    (by change 290 + _ ≤ 1040;have := (fw 290).2;omega) (fw 290).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 294)
    (by change 294 + _ ≤ 1040;have := (fw 294).2;omega) (fw 294).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 298)
    (by change 298 + _ ≤ 1040;have := (fw 298).2;omega) (fw 298).1 noAccess) ?_
  exact .empty

theorem flagStop (e : Loaded l a) (h : Active l a s 290 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagStopLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 1024 = 0 then 456 else 302) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,e.geometry.flagRange.2,.inl e.geometry.flagRange.1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst290 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 290 s 5 (flags)
  change At (a := a) l u1 294 at p1
  have a1 : Active l a u1 294 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst294 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 1024 rfl
  let u2 := regStep l.actualEntry 294 u1 5 (flags &&& 1024)
  change At (a := a) l u2 298 at p2
  have a2 : Active l a u2 298 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 1024) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 456) (by decide +kernel)
    (inst298 u2 (e.controls _ p2.frame).2.2) .eq 158 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 290,fetchWidth (address l.actualEntry 290) 290,[(.read,a.b.stream+48,8)]⟩,
       ⟨address l.actualEntry 294,fetchWidth (address l.actualEntry 294) 294,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 290,fetchWidth (address l.actualEntry 290) 290,
      [(.read,reg s .x18+48,8)]⟩] s u1 at first
    have base : reg s .x18 = a.b.stream := by
      have start : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 1024) 0 =
      decide (flags &&& 1024 = 0) := by rfl
  simp only [test] at branch
  rw [flagStopLog,e.located.entry]
  by_cases take : flags &&& 1024 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def roomStopLog (b : Buffers) : List Event :=
  [⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[]⟩,
   ⟨address b.entry 306,fetchWidth (address b.entry 306) 306,[]⟩,
   ⟨address b.entry 308,fetchWidth (address b.entry 308) 308,[]⟩]

theorem roomStopScope (e : Loaded l a) : Scoped .linuxRV a.b (roomStopLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 1040;have := (fw 302).2;omega) (fw 302).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 306)
    (by change 306 + _ ≤ 1040;have := (fw 306).2;omega) (fw 306).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 308)
    (by change 308 + _ ≤ 1040;have := (fw 308).2;omega) (fw 308).1 noAccess) ?_
  exact .empty

theorem roomStop (e : Loaded l a) (h : Active l a s 302 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (roomStopLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.q.room - n < 17 then 456 else 312) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 6) (by decide +kernel)
    (inst302 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 302 s 6 (a.b.limit - a.b.atByte n)
  change At (a := a) l u1 306 at p1
  have a1 : Active l a u1 306 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (a.b.limit - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst306 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 17 rfl
  let u2 := regStep l.actualEntry 306 u1 7 (17)
  change At (a := a) l u2 308 at p2
  have a2 : Active l a u2 308 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 7 (17) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 6 (a.b.limit - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 456) (by decide +kernel)
    (inst308 u2 (e.controls _ p2.frame).2.2) 148 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 302,fetchWidth (address l.actualEntry 302) 302,[]⟩,
       ⟨address l.actualEntry 306,fetchWidth (address l.actualEntry 306) 306,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.limit - a.b.atByte n).toNat < (17 : Address).toNat) =
      decide (a.b.q.room - n < 17) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomStopLog,e.located.entry]
  by_cases take : a.b.q.room - n < 17
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def flagCreditLog (b : Buffers) : List Event :=
  [⟨address b.entry 456,fetchWidth (address b.entry 456) 456,[(.read,b.stream+48,8)]⟩,
   ⟨address b.entry 460,fetchWidth (address b.entry 460) 460,[]⟩,
   ⟨address b.entry 462,fetchWidth (address b.entry 462) 462,[]⟩,
   ⟨address b.entry 464,fetchWidth (address b.entry 464) 464,[]⟩,
   ⟨address b.entry 468,fetchWidth (address b.entry 468) 468,[]⟩]

theorem flagCreditScope (e : Loaded l a) : Scoped .linuxRV a.b (flagCreditLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 456)
    (by change 456 + _ ≤ 1040;have := (fw 456).2;omega) (fw 456).1 (singleAccess
      (x := (.read,a.b.stream+48,8)) (show reads .linuxRV a.b (a.b.stream+48) 8 from .inl g.flagRange.1))) ?_
  refine Scoped.cons (g.observed (d := 460)
    (by change 460 + _ ≤ 1040;have := (fw 460).2;omega) (fw 460).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 462)
    (by change 462 + _ ≤ 1040;have := (fw 462).2;omega) (fw 462).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by change 464 + _ ≤ 1040;have := (fw 464).2;omega) (fw 464).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 468)
    (by change 468 + _ ≤ 1040;have := (fw 468).2;omega) (fw 468).1 noAccess) ?_
  exact .empty

theorem flagCredit (e : Loaded l a) (h : Active l a s 456 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 4096 = 0 then 638 else 472) n ∧ HasWord t 5 flags := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.stream+48) 8 :=
    ⟨by decide,e.geometry.flagRange.2,.inl e.geometry.flagRange.1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 18) (dst := 5) (by decide +kernel)
    (inst456 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.stream 48 rfl (a.b.stream+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 456 s 5 (flags)
  change At (a := a) l u1 460 at p1
  have a1 : Active l a u1 460 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 5) (dst := 6) (by decide +kernel)
    (inst460 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl val1 rfl
  rw [show (0 : Address) + flags = flags by simp] at r1 p2
  let u2 := regStep l.actualEntry 460 u1 6 (flags)
  change At (a := a) l u2 462 at p2
  have a2 : Active l a u2 462 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 6 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := upperBit e p2
  let u3 := regStep l.actualEntry 462 u2 31 (4096)
  change At (a := a) l u3 464 at p3
  have a3 : Active l a u3 464 n := a2.regNext p3 (by decide)
  have val3 : HasWord u3 31 (4096) := word_set (validReg _ (by decide)) _
  have left : HasWord u3 6 flags := val2.regKeep (by decide)
  obtain ⟨r3,p4⟩ := one_and e p3 (lhs := 6) (rhs := 31) (dst := 6) (by decide +kernel)
    (inst464 u3 (e.controls _ p3.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ left val3 rfl
  let u4 := regStep l.actualEntry 464 u3 6 (flags &&& 4096)
  change At (a := a) l u4 468 at p4
  have a4 : Active l a u4 468 n := a3.regNext p4 (by decide)
  have val4 : HasWord u4 6 (flags &&& 4096) := word_set (validReg _ (by decide)) _
  have savedFlags : HasWord u4 5 flags := by
    iterate 3 (apply HasWord.regKeep _ (by decide))
    exact val1
  have branch := one_branch e p4 (lhs := 6) (rhs := 0) (target := 638) (by decide +kernel)
    (inst468 u4 (e.controls _ p4.frame).2.2) .eq 170 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val4 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 456,fetchWidth (address l.actualEntry 456) 456,[(.read,a.b.stream+48,8)]⟩,
       ⟨address l.actualEntry 460,fetchWidth (address l.actualEntry 460) 460,[]⟩,
       ⟨address l.actualEntry 462,fetchWidth (address l.actualEntry 462) 462,[]⟩,
       ⟨address l.actualEntry 464,fetchWidth (address l.actualEntry 464) 464,[]⟩] s u4 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 456,fetchWidth (address l.actualEntry 456) 456,
      [(.read,reg s .x18+48,8)]⟩] s u1 at first
    have base : reg s .x18 = a.b.stream := by
      have start : s.regs.get? .x18 = some a.b.stream := h.stream
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path.append (r2.path.append (r3.path)))
  have test : Condition.eq.holds (flags &&& 4096) 0 =
      decide (flags &&& 4096 = 0) := by rfl
  simp only [test] at branch
  rw [flagCreditLog,e.located.entry]
  by_cases take : flags &&& 4096 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a4.jumpNext branch.2,jump_keeps savedFlags (by decide) (by decide)⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a4.skipNext branch.2,skip_keeps savedFlags (by decide) (by decide)⟩

def rxCreditLog (b : Buffers) : List Event :=
  [⟨address b.entry 472,fetchWidth (address b.entry 472) 472,[]⟩,
   ⟨address b.entry 476,fetchWidth (address b.entry 476) 476,[]⟩]

theorem rxCreditScope (e : Loaded l a) : Scoped .linuxRV a.b (rxCreditLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 472)
    (by change 472 + _ ≤ 1040;have := (fw 472).2;omega) (fw 472).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 476)
    (by change 476 + _ ≤ 1040;have := (fw 476).2;omega) (fw 476).1 noAccess) ?_
  exact .empty

theorem rxCredit (e : Loaded l a) (h : Active l a s 472 n) {flags : Address}
    (data : HasWord s 5 flags) :
    ∃ t, Path engine .linuxRV a.b (rxCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 256 ≠ 0 then 622 else 480) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_andi e p0 (src := 5) (dst := 6) (by decide +kernel)
    (inst472 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ data 256 rfl
  let u1 := regStep l.actualEntry 472 s 6 (flags &&& 256)
  change At (a := a) l u1 476 at p1
  have a1 : Active l a u1 476 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (flags &&& 256) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 6) (rhs := 0) (target := 622) (by decide +kernel)
    (inst476 u1 (e.controls _ p1.frame).2.2) .ne 146 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val1 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 472,fetchWidth (address l.actualEntry 472) 472,[]⟩] s u1 := by
    exact r0.path
  have test : Condition.ne.holds (flags &&& 256) 0 =
      decide (flags &&& 256 ≠ 0) := by rfl
  simp only [test] at branch
  rw [rxCreditLog,e.located.entry]
  by_cases take : flags &&& 256 ≠ 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a1.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a1.skipNext branch.2⟩

def roomCreditLog (b : Buffers) : List Event :=
  [⟨address b.entry 480,fetchWidth (address b.entry 480) 480,[]⟩,
   ⟨address b.entry 484,fetchWidth (address b.entry 484) 484,[]⟩,
   ⟨address b.entry 486,fetchWidth (address b.entry 486) 486,[]⟩]

theorem roomCreditScope (e : Loaded l a) : Scoped .linuxRV a.b (roomCreditLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 480)
    (by change 480 + _ ≤ 1040;have := (fw 480).2;omega) (fw 480).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 484)
    (by change 484 + _ ≤ 1040;have := (fw 484).2;omega) (fw 484).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 486)
    (by change 486 + _ ≤ 1040;have := (fw 486).2;omega) (fw 486).1 noAccess) ?_
  exact .empty

theorem roomCredit (e : Loaded l a) (h : Active l a s 480 n) (fit : n ≤ a.b.q.room) :
    ∃ t, Path engine .linuxRV a.b (roomCreditLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.q.room - n < 17 then 638 else 490) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 6) (by decide +kernel)
    (inst480 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 480 s 6 (a.b.limit - a.b.atByte n)
  change At (a := a) l u1 484 at p1
  have a1 : Active l a u1 484 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (a.b.limit - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 7) (by decide +kernel)
    (inst484 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 17 rfl
  let u2 := regStep l.actualEntry 484 u1 7 (17)
  change At (a := a) l u2 486 at p2
  have a2 : Active l a u2 486 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 7 (17) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 6 (a.b.limit - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 6) (rhs := 7) (target := 638) (by decide +kernel)
    (inst486 u2 (e.controls _ p2.frame).2.2) 152 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 480,fetchWidth (address l.actualEntry 480) 480,[]⟩,
       ⟨address l.actualEntry 484,fetchWidth (address l.actualEntry 484) 484,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.limit - a.b.atByte n).toNat < (17 : Address).toNat) =
      decide (a.b.q.room - n < 17) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomCreditLog,e.located.entry]
  by_cases take : a.b.q.room - n < 17
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

end Quic.StreamOut.RISCV64
