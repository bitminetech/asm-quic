import Proofs.QuicOnClientHelloRISCV64TagLoad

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
variable {q : Offers} {mark cur : Address} {payload xs : Wire} {tag : Nat}

theorem PayloadAt.temporary {off next : Nat} {v : Address}
    (h : PayloadAt l a s off cur payload xs q mark tag)
    (pc : At (a := a) l (regStep l.actualEntry off s 7 v) next) :
    PayloadAt l a (regStep l.actualEntry off s 7 v) next cur payload xs q mark tag :=
  ⟨⟨h.loop.scan.afterReg pc (by decide),h.loop.input,h.loop.cursor.regKeep (by decide)⟩,
    h.input,h.start.regKeep (by decide),h.last.regKeep (by decide),h.size.regKeep (by decide),
    h.key,h.bound⟩

theorem PayloadAt.skip {off next : Nat}
    (h : PayloadAt l a s off cur payload xs q mark tag)
    (pc : At (a := a) l (skipStep l.actualEntry off s) next) :
    PayloadAt l a (skipStep l.actualEntry off s) next cur payload xs q mark tag := by
  have g := h.loop.scan
  refine ⟨⟨⟨⟨pc,g.exit.sp.skip,g.exit.bank⟩,g.outside,g.deferred,g.conn.skip,g.limit.skip,
    g.work.skip,g.tls.skip,g.base.skip,g.key.skip,g.group.skip,g.flags.skip,g.params⟩,h.loop.input,h.loop.cursor.skip⟩,
    h.input,h.start.skip,h.last.skip,h.size.skip,h.key,h.bound⟩

theorem PayloadAt.jump {off next : Nat}
    (h : PayloadAt l a s off cur payload xs q mark tag)
    (pc : At (a := a) l (jumpStep l.actualEntry off s (address l.actualEntry next)) next) :
    PayloadAt l a (jumpStep l.actualEntry off s (address l.actualEntry next)) next cur payload xs q mark tag := by
  have g := h.loop.scan
  refine ⟨⟨⟨⟨pc,g.exit.sp.jump,g.exit.bank⟩,g.outside,g.deferred,g.conn.jump,g.limit.jump,
    g.work.jump,g.tls.jump,g.base.jump,g.key.jump,g.group.jump,g.flags.jump,g.params⟩,h.loop.input,h.loop.cursor.jump⟩,
    h.input,h.start.jump,h.last.jump,h.size.jump,h.key,h.bound⟩

def tag43Log (b : Buffers) : List Event :=
  [⟨address b.entry 594,fetchWidth (address b.entry 594) 594,[]⟩,
   ⟨address b.entry 598,fetchWidth (address b.entry 598) 598,[]⟩]

theorem tag43Scope (e : Loaded l a) : Scoped .linuxRV a.b (tag43Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 594)
    (by change 594 + _ ≤ 1482;have := (fw 594).2;omega) (fw 594).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 598)
    (by change 598 + _ ≤ 1482;have := (fw 598).2;omega) (fw 598).1 noAccess) ?_
  exact .empty

theorem tag43 (e : Loaded l a) (c : Children RAMMachine)
    (h : Tagged l a s 594 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((tag43Log a.b).map Observation.step) s t ∧
      Tagged l a t (if tag = 43 then 638 else 602) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 43 ↔ tag = 43 :=
    smallEq (b := 43) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 7) (by decide +kernel)
    (inst594 s (e.controls _ f.pc.frame).2.2) (validReg _ (by decide)) 43
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 594 s 7 43
  change At (a := a) l u 598 at p1
  have temp := v.temporary p1
  have test : HasWord u 6 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 6) (rhs := 7) (target := 638)
    (by decide +kernel) (inst598 u (e.controls _ p1.frame).2.2) .eq 40 _ 43
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 594) 594 s,observe (address l.actualEntry 598) 598 u] =
      tag43Log a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (tag43Scope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at cmp run
  by_cases same : tag = 43
  · simp only [if_pos same] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2,test.jump⟩
  · simp only [if_neg same] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2,test.skip⟩

def tag10Log (b : Buffers) : List Event :=
  [⟨address b.entry 602,fetchWidth (address b.entry 602) 602,[]⟩,
   ⟨address b.entry 604,fetchWidth (address b.entry 604) 604,[]⟩]

theorem tag10Scope (e : Loaded l a) : Scoped .linuxRV a.b (tag10Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 602)
    (by change 602 + _ ≤ 1482;have := (fw 602).2;omega) (fw 602).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 604)
    (by change 604 + _ ≤ 1482;have := (fw 604).2;omega) (fw 604).1 noAccess) ?_
  exact .empty

theorem tag10 (e : Loaded l a) (c : Children RAMMachine)
    (h : Tagged l a s 602 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((tag10Log a.b).map Observation.step) s t ∧
      Tagged l a t (if tag = 10 then 760 else 608) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 10 ↔ tag = 10 :=
    smallEq (b := 10) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 7) (by decide +kernel)
    (inst602 s (e.controls _ f.pc.frame).2.1) (validReg _ (by decide)) 10
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 602 s 7 10
  change At (a := a) l u 604 at p1
  have temp := v.temporary p1
  have test : HasWord u 6 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 6) (rhs := 7) (target := 760)
    (by decide +kernel) (inst604 u (e.controls _ p1.frame).2.2) .eq 156 _ 10
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 602) 602 s,observe (address l.actualEntry 604) 604 u] =
      tag10Log a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (tag10Scope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at cmp run
  by_cases same : tag = 10
  · simp only [if_pos same] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2,test.jump⟩
  · simp only [if_neg same] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2,test.skip⟩

def tag51Log (b : Buffers) : List Event :=
  [⟨address b.entry 608,fetchWidth (address b.entry 608) 608,[]⟩,
   ⟨address b.entry 612,fetchWidth (address b.entry 612) 612,[]⟩]

theorem tag51Scope (e : Loaded l a) : Scoped .linuxRV a.b (tag51Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 608)
    (by change 608 + _ ≤ 1482;have := (fw 608).2;omega) (fw 608).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 612)
    (by change 612 + _ ≤ 1482;have := (fw 612).2;omega) (fw 612).1 noAccess) ?_
  exact .empty

theorem tag51 (e : Loaded l a) (c : Children RAMMachine)
    (h : Tagged l a s 608 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((tag51Log a.b).map Observation.step) s t ∧
      Tagged l a t (if tag = 51 then 906 else 616) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 51 ↔ tag = 51 :=
    smallEq (b := 51) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 7) (by decide +kernel)
    (inst608 s (e.controls _ f.pc.frame).2.2) (validReg _ (by decide)) 51
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 608 s 7 51
  change At (a := a) l u 612 at p1
  have temp := v.temporary p1
  have test : HasWord u 6 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 6) (rhs := 7) (target := 906)
    (by decide +kernel) (inst612 u (e.controls _ p1.frame).2.2) .eq 294 _ 51
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 608) 608 s,observe (address l.actualEntry 612) 612 u] =
      tag51Log a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (tag51Scope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at cmp run
  by_cases same : tag = 51
  · simp only [if_pos same] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2,test.jump⟩
  · simp only [if_neg same] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2,test.skip⟩

def tag13Log (b : Buffers) : List Event :=
  [⟨address b.entry 616,fetchWidth (address b.entry 616) 616,[]⟩,
   ⟨address b.entry 618,fetchWidth (address b.entry 618) 618,[]⟩]

theorem tag13Scope (e : Loaded l a) : Scoped .linuxRV a.b (tag13Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 616)
    (by change 616 + _ ≤ 1482;have := (fw 616).2;omega) (fw 616).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 618)
    (by change 618 + _ ≤ 1482;have := (fw 618).2;omega) (fw 618).1 noAccess) ?_
  exact .empty

theorem tag13 (e : Loaded l a) (c : Children RAMMachine)
    (h : Tagged l a s 616 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((tag13Log a.b).map Observation.step) s t ∧
      Tagged l a t (if tag = 13 then 1156 else 622) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 13 ↔ tag = 13 :=
    smallEq (b := 13) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 7) (by decide +kernel)
    (inst616 s (e.controls _ f.pc.frame).2.1) (validReg _ (by decide)) 13
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 616 s 7 13
  change At (a := a) l u 618 at p1
  have temp := v.temporary p1
  have test : HasWord u 6 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 6) (rhs := 7) (target := 1156)
    (by decide +kernel) (inst618 u (e.controls _ p1.frame).2.2) .eq 538 _ 13
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 616) 616 s,observe (address l.actualEntry 618) 618 u] =
      tag13Log a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (tag13Scope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at cmp run
  by_cases same : tag = 13
  · simp only [if_pos same] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2,test.jump⟩
  · simp only [if_neg same] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2,test.skip⟩

def tag16Log (b : Buffers) : List Event :=
  [⟨address b.entry 622,fetchWidth (address b.entry 622) 622,[]⟩,
   ⟨address b.entry 624,fetchWidth (address b.entry 624) 624,[]⟩]

theorem tag16Scope (e : Loaded l a) : Scoped .linuxRV a.b (tag16Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 622)
    (by change 622 + _ ≤ 1482;have := (fw 622).2;omega) (fw 622).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 624)
    (by change 624 + _ ≤ 1482;have := (fw 624).2;omega) (fw 624).1 noAccess) ?_
  exact .empty

theorem tag16 (e : Loaded l a) (c : Children RAMMachine)
    (h : Tagged l a s 622 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((tag16Log a.b).map Observation.step) s t ∧
      Tagged l a t (if tag = 16 then 1226 else 628) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 16 ↔ tag = 16 :=
    smallEq (b := 16) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 7) (by decide +kernel)
    (inst622 s (e.controls _ f.pc.frame).2.1) (validReg _ (by decide)) 16
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 622 s 7 16
  change At (a := a) l u 624 at p1
  have temp := v.temporary p1
  have test : HasWord u 6 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 6) (rhs := 7) (target := 1226)
    (by decide +kernel) (inst624 u (e.controls _ p1.frame).2.2) .eq 602 _ 16
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 622) 622 s,observe (address l.actualEntry 624) 624 u] =
      tag16Log a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (tag16Scope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at cmp run
  by_cases same : tag = 16
  · simp only [if_pos same] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2,test.jump⟩
  · simp only [if_neg same] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2,test.skip⟩

def tag57Log (b : Buffers) : List Event :=
  [⟨address b.entry 628,fetchWidth (address b.entry 628) 628,[]⟩,
   ⟨address b.entry 632,fetchWidth (address b.entry 632) 632,[]⟩]

theorem tag57Scope (e : Loaded l a) : Scoped .linuxRV a.b (tag57Log a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 628)
    (by change 628 + _ ≤ 1482;have := (fw 628).2;omega) (fw 628).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 632)
    (by change 632 + _ ≤ 1482;have := (fw 632).2;omega) (fw 632).1 noAccess) ?_
  exact .empty

theorem tag57 (e : Loaded l a) (c : Children RAMMachine)
    (h : Tagged l a s 628 cur payload xs q mark tag) (bound : tag < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((tag57Log a.b).map Observation.step) s t ∧
      Tagged l a t (if tag = 57 then 1292 else 636) cur payload xs q mark tag := by
  have v := h.data
  have g := v.loop.scan
  have f := g.exit
  have eq : BitVec.ofNat 64 tag = 57 ↔ tag = 57 :=
    smallEq (b := 57) bound (by decide)
  obtain ⟨r0,p1⟩ := one_reg e f.pc (n := 7) (by decide +kernel)
    (inst628 s (e.controls _ f.pc.frame).2.2) (validReg _ (by decide)) 57
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 628 s 7 57
  change At (a := a) l u 632 at p1
  have temp := v.temporary p1
  have test : HasWord u 6 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have cmp := one_branch e p1 (lhs := 6) (rhs := 7) (target := 1292)
    (by decide +kernel) (inst632 u (e.controls _ p1.frame).2.2) .eq 660 _ 57
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    test (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 628) 628 s,observe (address l.actualEntry 632) 632 u] =
      tag57Log a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (tag57Scope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at cmp run
  by_cases same : tag = 57
  · simp only [if_pos same] at cmp run ⊢
    exact ⟨_,run,temp.jump cmp.2,test.jump⟩
  · simp only [if_neg same] at cmp run ⊢
    exact ⟨_,run,temp.skip cmp.2,test.skip⟩

end Quic.OnClientHello.RISCV64
