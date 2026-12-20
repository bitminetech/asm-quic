import Proofs.QuicOnEETag
import Proofs.QuicOnEERISCV64DispatchSites

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {payload xs : Wire} {tag : Nat}

theorem PayloadAt.temporary {off next : Nat} {v : Address}
    (h : PayloadAt l a s off cur payload xs q mark tag)
    (pc : At (a := a) l (regStep l.actualEntry off s 5 v) next) :
    PayloadAt l a (regStep l.actualEntry off s 5 v) next cur payload xs q mark tag :=
  ⟨⟨h.loop.scan.afterReg pc (by decide),h.loop.input,h.loop.cursor.regKeep (by decide)⟩,
    h.input,h.start.regKeep (by decide),h.last.regKeep (by decide),h.size.regKeep (by decide),
    HasWord.regKeep h.key (by decide),h.bound⟩

theorem PayloadAt.skip {off next : Nat}
    (h : PayloadAt l a s off cur payload xs q mark tag)
    (pc : At (a := a) l (skipStep l.actualEntry off s) next) :
    PayloadAt l a (skipStep l.actualEntry off s) next cur payload xs q mark tag := by
  have g := h.loop.scan
  refine ⟨⟨⟨⟨pc,g.exit.sp.skip,g.exit.bank⟩,g.outside,g.deferred,g.conn.skip,g.limit.skip,
    g.work.skip,g.flags.skip,?_⟩,h.loop.input,h.loop.cursor.skip⟩,
    h.input,h.start.skip,h.last.skip,h.size.skip,HasWord.skip h.key,h.bound⟩
  intro data eq
  obtain ⟨lo,hi⟩ := g.params data eq
  exact ⟨lo.skip,hi.skip⟩

theorem PayloadAt.jump {off next : Nat}
    (h : PayloadAt l a s off cur payload xs q mark tag)
    (pc : At (a := a) l (jumpStep l.actualEntry off s (address l.actualEntry next)) next) :
    PayloadAt l a (jumpStep l.actualEntry off s (address l.actualEntry next)) next cur payload xs q mark tag := by
  have g := h.loop.scan
  refine ⟨⟨⟨⟨pc,g.exit.sp.jump,g.exit.bank⟩,g.outside,g.deferred,g.conn.jump,g.limit.jump,
    g.work.jump,g.flags.jump,?_⟩,h.loop.input,h.loop.cursor.jump⟩,
    h.input,h.start.jump,h.last.jump,h.size.jump,HasWord.jump h.key,h.bound⟩
  intro data eq
  obtain ⟨lo,hi⟩ := g.params data eq
  exact ⟨lo.jump,hi.jump⟩

def protocolTagLog (b : Buffers) : List Event :=
  [⟨address b.entry 226,fetchWidth (address b.entry 226) 226,[]⟩,
   ⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[]⟩]

theorem protocolTagScope (e : Loaded l a) : Scoped .linuxRV a.b (protocolTagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 226)
    (by change 226 + _ ≤ 388;have := (fw 226).2;omega) (fw 226).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by change 228 + _ ≤ 388;have := (fw 228).2;omega) (fw 228).1 noAccess) ?_
  exact .empty

theorem protocolTag (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 226 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((protocolTagLog a.b).map Observation.step) s t ∧
      PayloadAt l a t (if tag ≠ 16 then 296 else 232) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 16 ↔ tag = 16 :=
    smallEq (b := 16) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 5) (by decide +kernel)
    (inst226 s (e.controls _ f.pc.frame).2.1) (validReg _ (by decide)) 16
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 226 s 5 16
  change At (a := a) l u 228 at p1
  have temp := h.temporary p1
  have test : HasWord u 22 (BitVec.ofNat 64 tag) := temp.key
  have cmp := one_branch e p1 (lhs := 22) (rhs := 5) (target := 296)
    (by decide +kernel) (inst228 u (e.controls _ p1.frame).2.2) .ne (68) _ 16
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 226) 226 s,observe (address l.actualEntry 228) 228 u] =
      protocolTagLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (protocolTagScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases other : tag ≠ 16
  · simp only [if_pos other] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2⟩
  · simp only [if_neg other] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2⟩

def protocolSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 232,fetchWidth (address b.entry 232) 232,[]⟩,
   ⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩]

theorem protocolSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (protocolSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 232)
    (by change 232 + _ ≤ 388;have := (fw 232).2;omega) (fw 232).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 388;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  exact .empty

theorem protocolSize (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 232 cur payload xs q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((protocolSizeLog a.b).map Observation.step) s t ∧
      PayloadAt l a t (if payload.length ≠ 9 then 346 else 238) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 payload.length = 9 ↔ payload.length = 9 :=
    smallEq (b := 9) h.bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 5) (by decide +kernel)
    (inst232 s (e.controls _ f.pc.frame).2.1) (validReg _ (by decide)) 9
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 232 s 5 9
  change At (a := a) l u 234 at p1
  have temp := h.temporary p1
  have test : HasWord u 11 (BitVec.ofNat 64 payload.length) := temp.size
  have cmp := one_branch e p1 (lhs := 11) (rhs := 5) (target := 346)
    (by decide +kernel) (inst234 u (e.controls _ p1.frame).2.2) .ne (112) _ 9
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 232) 232 s,observe (address l.actualEntry 234) 234 u] =
      protocolSizeLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (protocolSizeScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases other : payload.length ≠ 9
  · simp only [if_pos other] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2⟩
  · simp only [if_neg other] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2⟩

def parametersTagLog (b : Buffers) : List Event :=
  [⟨address b.entry 296,fetchWidth (address b.entry 296) 296,[]⟩,
   ⟨address b.entry 300,fetchWidth (address b.entry 300) 300,[]⟩]

theorem parametersTagScope (e : Loaded l a) : Scoped .linuxRV a.b (parametersTagLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 296)
    (by change 296 + _ ≤ 388;have := (fw 296).2;omega) (fw 296).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 300)
    (by change 300 + _ ≤ 388;have := (fw 300).2;omega) (fw 300).1 noAccess) ?_
  exact .empty

theorem parametersTag (e : Loaded l a) (c : Children RAMMachine)
    (h : PayloadAt l a s 296 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((parametersTagLog a.b).map Observation.step) s t ∧
      PayloadAt l a t (if tag ≠ 57 then 96 else 304) cur payload xs q mark tag := by
  have g := h.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 57 ↔ tag = 57 :=
    smallEq (b := 57) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 5) (by decide +kernel)
    (inst296 s (e.controls _ f.pc.frame).2.2) (validReg _ (by decide)) 57
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 296 s 5 57
  change At (a := a) l u 300 at p1
  have temp := h.temporary p1
  have test : HasWord u 22 (BitVec.ofNat 64 tag) := temp.key
  have cmp := one_branch e p1 (lhs := 22) (rhs := 5) (target := 96)
    (by decide +kernel) (inst300 u (e.controls _ p1.frame).2.2) .ne (-204) _ 57
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 296) 296 s,observe (address l.actualEntry 300) 300 u] =
      parametersTagLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (parametersTagScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases other : tag ≠ 57
  · simp only [if_pos other] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2⟩
  · simp only [if_neg other] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2⟩

end Quic.OnEE.RISCV64
