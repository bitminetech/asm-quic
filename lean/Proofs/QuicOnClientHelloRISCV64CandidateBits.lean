import Proofs.QuicOnClientHelloRISCV64Candidate

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

variable {groupId : Nat}

def x25519GateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1374,fetchWidth (address b.entry 1374) 1374,[]⟩,
   ⟨address b.entry 1378,fetchWidth (address b.entry 1378) 1378,[]⟩]

theorem x25519GateScope (e : Loaded l a) : Scoped .linuxRV a.b (x25519GateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1374)
    (by change 1374 + _ ≤ 1482;have := (fw 1374).2;omega) (fw 1374).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1378)
    (by change 1378 + _ ≤ 1482;have := (fw 1378).2;omega) (fw 1378).1 noAccess) ?_
  exact .empty

theorem x25519Gate (e : Loaded l a) (c : Children RAMMachine)
    (h : Candidate l a s mark payload q 1374 groupId) :
    ∃ t, Route engine .linuxRV a.b c ((x25519GateLog a.b).map Observation.step) s t ∧
      Candidate l a t mark payload q (if q.x25519 then 1388 else 1380) groupId := by
  have g := h
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1374 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 32 rfl
  let u := regStep l.actualEntry 1374 s 10 (indicators q &&& 32)
  change At (a := a) l u 1378 at p1
  have bit : HasWord u 10 (indicators q &&& 32) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1388)
    (by decide +kernel) (inst1378 u (e.controls _ p1.frame).2.1) .ne 10 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1374) 1374 s,observe (address l.actualEntry 1378) 1378 u] =
      x25519GateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (x25519GateScope e)
  have carry {j val} (live : j ∈ [2,9,18,21,22,23,24]) (old : HasWord s j val) :
      HasWord u j val := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact old.regKeep (by decide)
  have flag : (indicators q &&& 32) ≠ 0 ↔ q.x25519 = true := by
    rw [mask_x25519]
    cases q.x25519 <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.x25519
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨br.2,(carry (by decide) f.sp).skip,f.bank⟩,g.outside,g.data,
      (carry (by decide) g.conn).skip,(carry (by decide) g.tls).skip,(carry (by decide) g.key).skip,
      (carry (by decide) g.group).skip,(carry (by decide) g.length).skip,
      (carry (by decide) g.flags).skip,g.params⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨br.2,(carry (by decide) f.sp).jump,f.bank⟩,g.outside,g.data,
      (carry (by decide) g.conn).jump,(carry (by decide) g.tls).jump,(carry (by decide) g.key).jump,
      (carry (by decide) g.group).jump,(carry (by decide) g.length).jump,
      (carry (by decide) g.flags).jump,g.params⟩

def p256GateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1382,fetchWidth (address b.entry 1382) 1382,[]⟩,
   ⟨address b.entry 1386,fetchWidth (address b.entry 1386) 1386,[]⟩]

theorem p256GateScope (e : Loaded l a) : Scoped .linuxRV a.b (p256GateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1382)
    (by change 1382 + _ ≤ 1482;have := (fw 1382).2;omega) (fw 1382).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1386)
    (by change 1386 + _ ≤ 1482;have := (fw 1386).2;omega) (fw 1386).1 noAccess) ?_
  exact .empty

theorem p256Gate (e : Loaded l a) (c : Children RAMMachine)
    (h : Candidate l a s mark payload q 1382 groupId) :
    ∃ t, Route engine .linuxRV a.b c ((p256GateLog a.b).map Observation.step) s t ∧
      Candidate l a t mark payload q (if q.p256 then 1388 else 1430) groupId := by
  have g := h
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1382 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 64 rfl
  let u := regStep l.actualEntry 1382 s 10 (indicators q &&& 64)
  change At (a := a) l u 1386 at p1
  have bit : HasWord u 10 (indicators q &&& 64) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1430)
    (by decide +kernel) (inst1386 u (e.controls _ p1.frame).2.1) .eq 44 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1382) 1382 s,observe (address l.actualEntry 1386) 1386 u] =
      p256GateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (p256GateScope e)
  have carry {j val} (live : j ∈ [2,9,18,21,22,23,24]) (old : HasWord s j val) :
      HasWord u j val := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at live
    rcases live with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact old.regKeep (by decide)
  have flag : (indicators q &&& 64) = 0 ↔ q.p256 = false := by
    rw [mask_p256]
    cases q.p256 <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.p256
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨br.2,(carry (by decide) f.sp).jump,f.bank⟩,g.outside,g.data,
      (carry (by decide) g.conn).jump,(carry (by decide) g.tls).jump,(carry (by decide) g.key).jump,
      (carry (by decide) g.group).jump,(carry (by decide) g.length).jump,
      (carry (by decide) g.flags).jump,g.params⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨br.2,(carry (by decide) f.sp).skip,f.bank⟩,g.outside,g.data,
      (carry (by decide) g.conn).skip,(carry (by decide) g.tls).skip,(carry (by decide) g.key).skip,
      (carry (by decide) g.group).skip,(carry (by decide) g.length).skip,
      (carry (by decide) g.flags).skip,g.params⟩

end Quic.OnClientHello.RISCV64
