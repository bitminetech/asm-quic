import Proofs.QuicOnClientHelloRISCV64KeyCompareSites

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Quic.Put24.Contract (Profile)
variable {payload : Wire} {tag : Nat}

def isFirstLog (p : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 1100,fetchWidth (address b.entry 1100) 1100,[]⟩,
   ⟨address b.entry 1102,fetchWidth (address b.entry 1102) 1102,[]⟩]

theorem isFirstScope (e : Loaded l a) : Scoped .linuxRV a.b (isFirstLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1100)
    (by change 1100 + _ ≤ 1482;have := (fw 1100).2;omega) (fw 1100).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1102)
    (by change 1102 + _ ≤ 1482;have := (fw 1102).2;omega) (fw 1102).1 noAccess) ?_
  exact .empty

theorem isFirst (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1100 cur last payload xs ys q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((isFirstLog .linuxRV a.b).map Observation.step) s t ∧
      GroupAt l a t (if tag = 29 then 1106 else 1124) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := h.code
  have eq : BitVec.ofNat 64 tag = 29 ↔ tag = 29 :=
    smallEq (b := 29) h.small (by decide)
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 7) (by decide +kernel)
    (inst1100 s (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 29
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1100 s 7 29
  change At (a := a) l u 1102 at p1
  have ref : HasWord u 7 29 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 5) (rhs := 7) (target := 1124)
    (by decide +kernel) (inst1102 u (e.controls _ p1.frame).2.2) .ne 22 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1100) 1100 s,observe (address l.actualEntry 1102) 1102 u] =
      isFirstLog .linuxRV a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (isFirstScope e)
  have gu : ScanAt l a u 1102 q mark := g.afterReg p1 (by decide)
  have w5 : HasWord u 5 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have w6 : HasWord u 6 (endOf cur payload) := data.next.regKeep (by decide)
  have w10 : HasWord u 10 cur := data.start.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 payload.length) := data.size.regKeep (by decide)
  have w19 : HasWord u 19 last := data.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := data.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : tag = 29
  · simp only [if_pos same,if_neg (show ¬ tag ≠ 29 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,data.input,w10.skip,w11.skip,w19.skip,w23.skip,w6.skip,data.bound⟩,
      w5.skip,h.small⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,data.input,w10.jump,w11.jump,w19.jump,w23.jump,w6.jump,data.bound⟩,
      w5.jump,h.small⟩

def firstSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 1106,fetchWidth (address b.entry 1106) 1106,[]⟩,
   ⟨address b.entry 1110,fetchWidth (address b.entry 1110) 1110,[]⟩]

theorem firstSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (firstSizeLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1106)
    (by change 1106 + _ ≤ 1482;have := (fw 1106).2;omega) (fw 1106).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1110)
    (by change 1110 + _ ≤ 1482;have := (fw 1110).2;omega) (fw 1110).1 noAccess) ?_
  exact .empty

theorem firstSize (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1106 cur last payload xs ys q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((firstSizeLog .linuxRV a.b).map Observation.step) s t ∧
      GroupAt l a t (if payload.length = 32 then 1114 else 1152) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := data.size
  have eq : BitVec.ofNat 64 payload.length = 32 ↔ payload.length = 32 :=
    smallEq (b := 32) data.bound (by decide)
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 7) (by decide +kernel)
    (inst1106 s (e.controls _ p0.frame).2.2) (validReg _ (by decide)) 32
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1106 s 7 32
  change At (a := a) l u 1110 at p1
  have ref : HasWord u 7 32 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 11) (rhs := 7) (target := 1152)
    (by decide +kernel) (inst1110 u (e.controls _ p1.frame).2.2) .ne 42 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1106) 1106 s,observe (address l.actualEntry 1110) 1110 u] =
      firstSizeLog .linuxRV a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (firstSizeScope e)
  have gu : ScanAt l a u 1110 q mark := g.afterReg p1 (by decide)
  have w5 : HasWord u 5 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have w6 : HasWord u 6 (endOf cur payload) := data.next.regKeep (by decide)
  have w10 : HasWord u 10 cur := data.start.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 payload.length) := data.size.regKeep (by decide)
  have w19 : HasWord u 19 last := data.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := data.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : payload.length = 32
  · simp only [if_pos same,if_neg (show ¬ payload.length ≠ 32 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,data.input,w10.skip,w11.skip,w19.skip,w23.skip,w6.skip,data.bound⟩,
      w5.skip,h.small⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,data.input,w10.jump,w11.jump,w19.jump,w23.jump,w6.jump,data.bound⟩,
      w5.jump,h.small⟩

def isSecondLog (p : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 1124,fetchWidth (address b.entry 1124) 1124,[]⟩,
   ⟨address b.entry 1126,fetchWidth (address b.entry 1126) 1126,[]⟩]

theorem isSecondScope (e : Loaded l a) : Scoped .linuxRV a.b (isSecondLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1124)
    (by change 1124 + _ ≤ 1482;have := (fw 1124).2;omega) (fw 1124).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1126)
    (by change 1126 + _ ≤ 1482;have := (fw 1126).2;omega) (fw 1126).1 noAccess) ?_
  exact .empty

theorem isSecond (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1124 cur last payload xs ys q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((isSecondLog .linuxRV a.b).map Observation.step) s t ∧
      GroupAt l a t (if tag = 23 then 1130 else 1152) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := h.code
  have eq : BitVec.ofNat 64 tag = 23 ↔ tag = 23 :=
    smallEq (b := 23) h.small (by decide)
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 7) (by decide +kernel)
    (inst1124 s (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 23
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1124 s 7 23
  change At (a := a) l u 1126 at p1
  have ref : HasWord u 7 23 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 5) (rhs := 7) (target := 1152)
    (by decide +kernel) (inst1126 u (e.controls _ p1.frame).2.2) .ne 26 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1124) 1124 s,observe (address l.actualEntry 1126) 1126 u] =
      isSecondLog .linuxRV a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (isSecondScope e)
  have gu : ScanAt l a u 1126 q mark := g.afterReg p1 (by decide)
  have w5 : HasWord u 5 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have w6 : HasWord u 6 (endOf cur payload) := data.next.regKeep (by decide)
  have w10 : HasWord u 10 cur := data.start.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 payload.length) := data.size.regKeep (by decide)
  have w19 : HasWord u 19 last := data.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := data.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : tag = 23
  · simp only [if_pos same,if_neg (show ¬ tag ≠ 23 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,data.input,w10.skip,w11.skip,w19.skip,w23.skip,w6.skip,data.bound⟩,
      w5.skip,h.small⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,data.input,w10.jump,w11.jump,w19.jump,w23.jump,w6.jump,data.bound⟩,
      w5.jump,h.small⟩

def preferFirstLog (p : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 1130,fetchWidth (address b.entry 1130) 1130,[]⟩,
   ⟨address b.entry 1132,fetchWidth (address b.entry 1132) 1132,[]⟩]

theorem preferFirstScope (e : Loaded l a) : Scoped .linuxRV a.b (preferFirstLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1130)
    (by change 1130 + _ ≤ 1482;have := (fw 1130).2;omega) (fw 1130).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1132)
    (by change 1132 + _ ≤ 1482;have := (fw 1132).2;omega) (fw 1132).1 noAccess) ?_
  exact .empty

theorem preferFirst (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1130 cur last payload xs ys q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((preferFirstLog .linuxRV a.b).map Observation.step) s t ∧
      GroupAt l a t (if chosenGroup q = 29 then 1152 else 1136) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := g.group
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 7) (by decide +kernel)
    (inst1130 s (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 29
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1130 s 7 29
  change At (a := a) l u 1132 at p1
  have ref : HasWord u 7 29 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 24) (rhs := 7) (target := 1152)
    (by decide +kernel) (inst1132 u (e.controls _ p1.frame).2.2) .eq 20 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1130) 1130 s,observe (address l.actualEntry 1132) 1132 u] =
      preferFirstLog .linuxRV a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (preferFirstScope e)
  have gu : ScanAt l a u 1132 q mark := g.afterReg p1 (by decide)
  have w5 : HasWord u 5 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have w6 : HasWord u 6 (endOf cur payload) := data.next.regKeep (by decide)
  have w10 : HasWord u 10 cur := data.start.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 payload.length) := data.size.regKeep (by decide)
  have w19 : HasWord u 19 last := data.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := data.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at cmp run
  by_cases same : ¬  chosenGroup q = 29
  · simp only [if_neg same] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,data.input,w10.skip,w11.skip,w19.skip,w23.skip,w6.skip,data.bound⟩,
      w5.skip,h.small⟩
  · simp only [if_pos (Classical.byContradiction same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,data.input,w10.jump,w11.jump,w19.jump,w23.jump,w6.jump,data.bound⟩,
      w5.jump,h.small⟩

def secondSizeLog (p : Profile) (b : Buffers) : List Event :=
  [⟨address b.entry 1136,fetchWidth (address b.entry 1136) 1136,[]⟩,
   ⟨address b.entry 1140,fetchWidth (address b.entry 1140) 1140,[]⟩]

theorem secondSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (secondSizeLog .linuxRV a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1136)
    (by change 1136 + _ ≤ 1482;have := (fw 1136).2;omega) (fw 1136).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1140)
    (by change 1140 + _ ≤ 1482;have := (fw 1140).2;omega) (fw 1140).1 noAccess) ?_
  exact .empty

theorem secondSize (e : Loaded l a) (c : Children RAMMachine)
    (h : GroupAt l a s 1136 cur last payload xs ys q mark tag) :
    ∃ t, Route engine .linuxRV a.b c ((secondSizeLog .linuxRV a.b).map Observation.step) s t ∧
      GroupAt l a t (if payload.length = 65 then 1144 else 1152) cur last payload xs ys q mark tag := by
  have data := h.data
  have g := data.scan
  have f := g.exit
  have value := data.size
  have eq : BitVec.ofNat 64 payload.length = 65 ↔ payload.length = 65 :=
    smallEq (b := 65) data.bound (by decide)
  have p0 := f.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 7) (by decide +kernel)
    (inst1136 s (e.controls _ p0.frame).2.2) (validReg _ (by decide)) 65
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1136 s 7 65
  change At (a := a) l u 1140 at p1
  have ref : HasWord u 7 65 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 11) (rhs := 7) (target := 1152)
    (by decide +kernel) (inst1140 u (e.controls _ p1.frame).2.2) .ne 12 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1136) 1136 s,observe (address l.actualEntry 1140) 1140 u] =
      secondSizeLog .linuxRV a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (secondSizeScope e)
  have gu : ScanAt l a u 1140 q mark := g.afterReg p1 (by decide)
  have w5 : HasWord u 5 (BitVec.ofNat 64 tag) := h.code.regKeep (by decide)
  have w6 : HasWord u 6 (endOf cur payload) := data.next.regKeep (by decide)
  have w10 : HasWord u 10 cur := data.start.regKeep (by decide)
  have w11 : HasWord u 11 (BitVec.ofNat 64 payload.length) := data.size.regKeep (by decide)
  have w19 : HasWord u 19 last := data.limit.regKeep (by decide)
  have w23 : HasWord u 23 last := data.endPtr.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : payload.length = 65
  · simp only [if_pos same,if_neg (show ¬ payload.length ≠ 65 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨gu.skip cmp.2,data.input,w10.skip,w11.skip,w19.skip,w23.skip,w6.skip,data.bound⟩,
      w5.skip,h.small⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨gu.jump cmp.2,data.input,w10.jump,w11.jump,w19.jump,w23.jump,w6.jump,data.bound⟩,
      w5.jump,h.small⟩

end Quic.OnClientHello.RISCV64.Inner
