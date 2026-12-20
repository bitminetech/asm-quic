import Proofs.QuicAppFramesRISCV64FlagResponse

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

def flagRetireLog (b : Buffers) : List Event :=
  [⟨address b.entry 260,fetchWidth (address b.entry 260) 260,[(.read,b.connection+224,8)]⟩,
   ⟨address b.entry 264,fetchWidth (address b.entry 264) 264,[]⟩,
   ⟨address b.entry 266,fetchWidth (address b.entry 266) 266,[]⟩]

theorem flagRetireScope (e : Loaded l a) : Scoped .linuxRV a.b (flagRetireLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 260)
    (by change 260 + _ ≤ 774;have := (fw 260).2;omega) (fw 260).1 (singleAccess
      (x := (.read,a.b.connection+224,8)) (show reads .linuxRV a.b (a.b.connection+224) 8 from .inl (g.connectionRead (i := 224) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 264)
    (by change 264 + _ ≤ 774;have := (fw 264).2;omega) (fw 264).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 266)
    (by change 266 + _ ≤ 774;have := (fw 266).2;omega) (fw 266).1 noAccess) ?_
  exact .empty

theorem flagRetire (e : Loaded l a) (h : Active l a s 260 n) {flags : Address}
    (data : mappedBytes (mapping a s) (a.b.connection+224) 8 = flags) :
    ∃ t, Path engine .linuxRV a.b (flagRetireLog a.b) s t ∧ t.mem = s.mem ∧ HasWord t 22 flags ∧
      Active l a t (if flags = 0xffffffffffffffff then 376 else 270) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+224) 8 :=
    ⟨by decide,e.geometry.connectionAligned (d := 224) (by decide) (by decide),.inl (e.geometry.connectionRead (i := 224) (by decide))⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 22) (by decide +kernel)
    (inst260 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 224 rfl (a.b.connection+224) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 260 s 22 (flags)
  change At (a := a) l u1 264 at p1
  have a1 : Active l a u1 264 n := ⟨p1,h.sp.regKeep (by decide),
    h.arena.regKeep (by decide),
    h.packet.regKeep (by decide),
    h.connection.regKeep (by decide),
    h.cursor.regKeep (by decide),
    h.limit.regKeep (by decide),
    h.report.regKeep (by decide),
    h.space.regKeep (by decide),
    h.start.regKeep (by decide)⟩
  have val1 : HasWord u1 22 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 5) (by decide +kernel)
    (inst264 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0xffffffffffffffff rfl
  let u2 := regStep l.actualEntry 264 u1 5 0xffffffffffffffff
  change At (a := a) l u2 266 at p2
  have a2 : Active l a u2 266 n := a1.regNext p2 (by decide)
  have seqAt : HasWord u2 22 flags := val1.regKeep (by decide)
  have val2 : HasWord u2 5 0xffffffffffffffff := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 22) (rhs := 5) (target := 376) (by decide +kernel)
    (inst266 u2 (e.controls _ p2.frame).2.2) .eq 110 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) seqAt val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 260,fetchWidth (address l.actualEntry 260) 260,[(.read,a.b.connection+224,8)]⟩,
       ⟨address l.actualEntry 264,fetchWidth (address l.actualEntry 264) 264,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 260,fetchWidth (address l.actualEntry 260) 260,
      [(.read,reg s .x9+224,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds flags 0xffffffffffffffff =
      decide (flags = 0xffffffffffffffff) := by rfl
  simp only [test] at branch
  rw [flagRetireLog,e.located.entry]
  by_cases take : flags = 0xffffffffffffffff
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,jump_keeps seqAt (by decide) (by decide),a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,skip_keeps seqAt (by decide) (by decide),a2.skipNext branch.2⟩

end Quic.AppFrames.RISCV64
