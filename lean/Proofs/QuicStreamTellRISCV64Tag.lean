import Proofs.QuicStreamTellArguments
import Proofs.QuicStreamTellRISCV64PublishAction

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {kind : Address} {count n : Nat}

def tagPC : NoticeSite → Nat
  | .opened => 104
  | .data => 256
  | .fin => 468
  | .reset => 558
  | .ack => 658

def tagWord : NoticeSite → Address
  | .opened => 6
  | .data => 7
  | .fin => 8
  | .reset => 9
  | .ack => 10

def tagSize : NoticeSite → Nat
  | .opened => 40
  | .data => 0
  | .fin => 24
  | .reset => 32
  | .ack => 32

def tagLog (b : Buffers) : NoticeSite → List Event
  | .opened => [⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[]⟩,
    ⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[]⟩]
  | .data => [⟨address b.entry 256,fetchWidth (address b.entry 256) 256,[]⟩]
  | .fin => [⟨address b.entry 468,fetchWidth (address b.entry 468) 468,[]⟩,
    ⟨address b.entry 470,fetchWidth (address b.entry 470) 470,[]⟩]
  | .reset => [⟨address b.entry 558,fetchWidth (address b.entry 558) 558,[]⟩,
    ⟨address b.entry 560,fetchWidth (address b.entry 560) 560,[]⟩]
  | .ack => [⟨address b.entry 658,fetchWidth (address b.entry 658) 658,[]⟩,
    ⟨address b.entry 660,fetchWidth (address b.entry 660) 660,[]⟩]

theorem tagScope (e : Loaded l a) (j : NoticeSite) : Scoped .linuxRV a.b (tagLog a.b j) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  cases j
  · refine Scoped.cons (g.observed (d := 104) (w := fetchWidth (address a.b.entry 104) 104)
      (by change 104+_ ≤ 900;have := (fw 104).2;omega) (fw 104).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 106) (w := fetchWidth (address a.b.entry 106) 106)
      (by change 106+_ ≤ 900;have := (fw 106).2;omega) (fw 106).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 256) (w := fetchWidth (address a.b.entry 256) 256)
      (by change 256+_ ≤ 900;have := (fw 256).2;omega) (fw 256).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 468) (w := fetchWidth (address a.b.entry 468) 468)
      (by change 468+_ ≤ 900;have := (fw 468).2;omega) (fw 468).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 470) (w := fetchWidth (address a.b.entry 470) 470)
      (by change 470+_ ≤ 900;have := (fw 470).2;omega) (fw 470).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 558) (w := fetchWidth (address a.b.entry 558) 558)
      (by change 558+_ ≤ 900;have := (fw 558).2;omega) (fw 558).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 560) (w := fetchWidth (address a.b.entry 560) 560)
      (by change 560+_ ≤ 900;have := (fw 560).2;omega) (fw 560).1 noAccess) ?_
    exact .empty
  · refine Scoped.cons (g.observed (d := 658) (w := fetchWidth (address a.b.entry 658) 658)
      (by change 658+_ ≤ 900;have := (fw 658).2;omega) (fw 658).1 noAccess) ?_
    refine Scoped.cons (g.observed (d := 660) (w := fetchWidth (address a.b.entry 660) 660)
      (by change 660+_ ≤ 900;have := (fw 660).2;omega) (fw 660).1 noAccess) ?_
    exact .empty

theorem loadTag (e : Loaded l a) (act : Active l a s (tagPC j))
    (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (length : if j.index.val = 1 then HasWord s 11 (BitVec.ofNat 64 n) else n = tagSize j) :
    ∃ t, Path engine .linuxRV a.b (tagLog a.b j) s t ∧ Active l a t (fillStart j) ∧
      Installed .linuxRV a.b m (bytes a t) slots ∧
      HasWord t 10 (tagWord j) ∧
      HasWord t 11 (BitVec.ofNat 64 n) ∧
      (∀ v, HasWord s 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord s 20 v → HasWord t 20 v) ∧
      (∀ v, HasWord s 21 v → HasWord t 21 v) ∧
      (∀ v, HasWord s 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord s 23 v → HasWord t 23 v) := by
  cases j
  · change n = 40 at length
    subst n
    have p0 : At (a := a) l s 104 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst104 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 6 rfl
    let u1 := regStep l.actualEntry 104 s 10 6
    change At (a := a) l u1 106 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 104,fetchWidth (address l.actualEntry 104) 104,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have h0 : HasWord u1 10 6 := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
      (inst106 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 40 rfl
    let u2 := regStep l.actualEntry 106 u1 11 40
    change At (a := a) l u2 110 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 106,fetchWidth (address l.actualEntry 106) 106,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u2 11 40 := word_set (validReg _ (by decide)) _
    exact ⟨u2,r0.append r1,⟨p2,
      (act.sp.regKeep (by decide)).regKeep (by decide),
      (act.arena.regKeep (by decide)).regKeep (by decide),
      (act.actions.regKeep (by decide)).regKeep (by decide),
      (act.stream.regKeep (by decide)).regKeep (by decide),
      (act.connection.regKeep (by decide)).regKeep (by decide),
      (act.freed.regKeep (by decide)).regKeep (by decide)⟩,
      bank,h0.regKeep (by decide),h1,
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide)⟩
  · change HasWord s 11 (BitVec.ofNat 64 n) at length
    have p0 : At (a := a) l s 256 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst256 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 7 rfl
    let u1 := regStep l.actualEntry 256 s 10 7
    change At (a := a) l u1 258 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 256,fetchWidth (address l.actualEntry 256) 256,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have h0 : HasWord u1 10 7 := word_set (validReg _ (by decide)) _
    exact ⟨u1,r0,⟨p1,
      act.sp.regKeep (by decide),
      act.arena.regKeep (by decide),
      act.actions.regKeep (by decide),
      act.stream.regKeep (by decide),
      act.connection.regKeep (by decide),
      act.freed.regKeep (by decide)⟩,
      bank,h0,length.regKeep (by decide),
      fun _ h => h.regKeep (by decide),
      fun _ h => h.regKeep (by decide),
      fun _ h => h.regKeep (by decide),
      fun _ h => h.regKeep (by decide),
      fun _ h => h.regKeep (by decide)⟩
  · change n = 24 at length
    subst n
    have p0 : At (a := a) l s 468 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst468 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 8 rfl
    let u1 := regStep l.actualEntry 468 s 10 8
    change At (a := a) l u1 470 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 468,fetchWidth (address l.actualEntry 468) 468,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have h0 : HasWord u1 10 8 := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
      (inst470 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 24 rfl
    let u2 := regStep l.actualEntry 470 u1 11 24
    change At (a := a) l u2 472 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 470,fetchWidth (address l.actualEntry 470) 470,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u2 11 24 := word_set (validReg _ (by decide)) _
    exact ⟨u2,r0.append r1,⟨p2,
      (act.sp.regKeep (by decide)).regKeep (by decide),
      (act.arena.regKeep (by decide)).regKeep (by decide),
      (act.actions.regKeep (by decide)).regKeep (by decide),
      (act.stream.regKeep (by decide)).regKeep (by decide),
      (act.connection.regKeep (by decide)).regKeep (by decide),
      (act.freed.regKeep (by decide)).regKeep (by decide)⟩,
      bank,h0.regKeep (by decide),h1,
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide)⟩
  · change n = 32 at length
    subst n
    have p0 : At (a := a) l s 558 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst558 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 9 rfl
    let u1 := regStep l.actualEntry 558 s 10 9
    change At (a := a) l u1 560 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 558,fetchWidth (address l.actualEntry 558) 558,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have h0 : HasWord u1 10 9 := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
      (inst560 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 32 rfl
    let u2 := regStep l.actualEntry 560 u1 11 32
    change At (a := a) l u2 564 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 560,fetchWidth (address l.actualEntry 560) 560,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u2 11 32 := word_set (validReg _ (by decide)) _
    exact ⟨u2,r0.append r1,⟨p2,
      (act.sp.regKeep (by decide)).regKeep (by decide),
      (act.arena.regKeep (by decide)).regKeep (by decide),
      (act.actions.regKeep (by decide)).regKeep (by decide),
      (act.stream.regKeep (by decide)).regKeep (by decide),
      (act.connection.regKeep (by decide)).regKeep (by decide),
      (act.freed.regKeep (by decide)).regKeep (by decide)⟩,
      bank,h0.regKeep (by decide),h1,
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide)⟩
  · change n = 32 at length
    subst n
    have p0 : At (a := a) l s 658 := act.atSite
    obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 10) (by decide +kernel)
      (inst658 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 10 rfl
    let u1 := regStep l.actualEntry 658 s 10 10
    change At (a := a) l u1 660 at p1
    have r0 := mv0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 658,fetchWidth (address l.actualEntry 658) 658,[]⟩] s u1 at r0
    rw [← e.located.entry] at r0
    have h0 : HasWord u1 10 10 := word_set (validReg _ (by decide)) _
    obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
      (inst660 u1 (e.controls _ p1.frame).2.2) (.inl rfl) (validReg _ (by decide))
      (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 32 rfl
    let u2 := regStep l.actualEntry 660 u1 11 32
    change At (a := a) l u2 664 at p2
    have r1 := mv1.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 660,fetchWidth (address l.actualEntry 660) 660,[]⟩] u1 u2 at r1
    rw [← e.located.entry] at r1
    have h1 : HasWord u2 11 32 := word_set (validReg _ (by decide)) _
    exact ⟨u2,r0.append r1,⟨p2,
      (act.sp.regKeep (by decide)).regKeep (by decide),
      (act.arena.regKeep (by decide)).regKeep (by decide),
      (act.actions.regKeep (by decide)).regKeep (by decide),
      (act.stream.regKeep (by decide)).regKeep (by decide),
      (act.connection.regKeep (by decide)).regKeep (by decide),
      (act.freed.regKeep (by decide)).regKeep (by decide)⟩,
      bank,h0.regKeep (by decide),h1,
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide),
      fun _ h => (h.regKeep (by decide)).regKeep (by decide)⟩

end Quic.StreamTell.RISCV64
