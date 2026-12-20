import Proofs.QuicOnClientHelloRISCV64ChoiceSites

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

structure FlagsAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine)
    (pc : Nat) (q : Offers) (mark : Address) : Prop where
  scan : ScanAt l a s pc q mark

def tls13GateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1308,fetchWidth (address b.entry 1308) 1308,[]⟩,
   ⟨address b.entry 1312,fetchWidth (address b.entry 1312) 1312,[]⟩]

theorem tls13GateScope (e : Loaded l a) : Scoped .linuxRV a.b (tls13GateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1308)
    (by change 1308 + _ ≤ 1482;have := (fw 1308).2;omega) (fw 1308).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1312)
    (by change 1312 + _ ≤ 1482;have := (fw 1312).2;omega) (fw 1312).1 noAccess) ?_
  exact .empty

theorem tls13Gate (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1308 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((tls13GateLog a.b).map Observation.step) s t ∧
      FlagsAt l a t (if q.tls13 then 1314 else 1424) q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1308 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 1 rfl
  let u := regStep l.actualEntry 1308 s 10 (indicators q &&& 1)
  change At (a := a) l u 1312 at p1
  have g1 : ScanAt l a u 1312 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (indicators q &&& 1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1424)
    (by decide +kernel) (inst1312 u (e.controls _ p1.frame).2.1) .eq 112 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1308) 1308 s,observe (address l.actualEntry 1312) 1312 u] =
      tls13GateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (tls13GateScope e)
  have flag : (indicators q &&& 1) = 0 ↔ q.tls13 = false := by
    rw [mask_tls13]
    cases q.tls13 <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.tls13
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.jump br.2⟩⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.skip br.2⟩⟩

def cipherGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1314,fetchWidth (address b.entry 1314) 1314,[]⟩,
   ⟨address b.entry 1318,fetchWidth (address b.entry 1318) 1318,[]⟩]

theorem cipherGateScope (e : Loaded l a) : Scoped .linuxRV a.b (cipherGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1314)
    (by change 1314 + _ ≤ 1482;have := (fw 1314).2;omega) (fw 1314).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1318)
    (by change 1318 + _ ≤ 1482;have := (fw 1318).2;omega) (fw 1318).1 noAccess) ?_
  exact .empty

theorem cipherGate (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1314 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((cipherGateLog a.b).map Observation.step) s t ∧
      FlagsAt l a t (if q.cipher then 1320 else 1430) q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1314 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 2 rfl
  let u := regStep l.actualEntry 1314 s 10 (indicators q &&& 2)
  change At (a := a) l u 1318 at p1
  have g1 : ScanAt l a u 1318 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (indicators q &&& 2) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1430)
    (by decide +kernel) (inst1318 u (e.controls _ p1.frame).2.1) .eq 112 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1314) 1314 s,observe (address l.actualEntry 1318) 1318 u] =
      cipherGateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (cipherGateScope e)
  have flag : (indicators q &&& 2) = 0 ↔ q.cipher = false := by
    rw [mask_cipher]
    cases q.cipher <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.cipher
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.jump br.2⟩⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.skip br.2⟩⟩

def signatureGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1320,fetchWidth (address b.entry 1320) 1320,[]⟩,
   ⟨address b.entry 1324,fetchWidth (address b.entry 1324) 1324,[]⟩]

theorem signatureGateScope (e : Loaded l a) : Scoped .linuxRV a.b (signatureGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1320)
    (by change 1320 + _ ≤ 1482;have := (fw 1320).2;omega) (fw 1320).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1324)
    (by change 1324 + _ ≤ 1482;have := (fw 1324).2;omega) (fw 1324).1 noAccess) ?_
  exact .empty

theorem signatureGate (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1320 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((signatureGateLog a.b).map Observation.step) s t ∧
      FlagsAt l a t (if q.signature then 1326 else 1430) q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1320 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 4 rfl
  let u := regStep l.actualEntry 1320 s 10 (indicators q &&& 4)
  change At (a := a) l u 1324 at p1
  have g1 : ScanAt l a u 1324 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (indicators q &&& 4) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1430)
    (by decide +kernel) (inst1324 u (e.controls _ p1.frame).2.1) .eq 106 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1320) 1320 s,observe (address l.actualEntry 1324) 1324 u] =
      signatureGateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (signatureGateScope e)
  have flag : (indicators q &&& 4) = 0 ↔ q.signature = false := by
    rw [mask_signature]
    cases q.signature <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.signature
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.jump br.2⟩⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.skip br.2⟩⟩

def alpnGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1326,fetchWidth (address b.entry 1326) 1326,[]⟩,
   ⟨address b.entry 1330,fetchWidth (address b.entry 1330) 1330,[]⟩]

theorem alpnGateScope (e : Loaded l a) : Scoped .linuxRV a.b (alpnGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1326)
    (by change 1326 + _ ≤ 1482;have := (fw 1326).2;omega) (fw 1326).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1330)
    (by change 1330 + _ ≤ 1482;have := (fw 1330).2;omega) (fw 1330).1 noAccess) ?_
  exact .empty

theorem alpnGate (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1326 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((alpnGateLog a.b).map Observation.step) s t ∧
      FlagsAt l a t (if q.alpn then 1332 else 1436) q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1326 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 8 rfl
  let u := regStep l.actualEntry 1326 s 10 (indicators q &&& 8)
  change At (a := a) l u 1330 at p1
  have g1 : ScanAt l a u 1330 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (indicators q &&& 8) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1436)
    (by decide +kernel) (inst1330 u (e.controls _ p1.frame).2.1) .eq 106 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1326) 1326 s,observe (address l.actualEntry 1330) 1330 u] =
      alpnGateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (alpnGateScope e)
  have flag : (indicators q &&& 8) = 0 ↔ q.alpn = false := by
    rw [mask_alpn]
    cases q.alpn <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.alpn
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.jump br.2⟩⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.skip br.2⟩⟩

def paramsGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1332,fetchWidth (address b.entry 1332) 1332,[]⟩,
   ⟨address b.entry 1336,fetchWidth (address b.entry 1336) 1336,[]⟩]

theorem paramsGateScope (e : Loaded l a) : Scoped .linuxRV a.b (paramsGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1332)
    (by change 1332 + _ ≤ 1482;have := (fw 1332).2;omega) (fw 1332).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1336)
    (by change 1336 + _ ≤ 1482;have := (fw 1336).2;omega) (fw 1336).1 noAccess) ?_
  exact .empty

theorem paramsGate (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1332 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((paramsGateLog a.b).map Observation.step) s t ∧
      FlagsAt l a t (if q.params.isSome then 1338 else 1446) q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1332 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 16 rfl
  let u := regStep l.actualEntry 1332 s 10 (indicators q &&& 16)
  change At (a := a) l u 1336 at p1
  have g1 : ScanAt l a u 1336 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (indicators q &&& 16) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1446)
    (by decide +kernel) (inst1336 u (e.controls _ p1.frame).2.1) .eq 110 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1332) 1332 s,observe (address l.actualEntry 1336) 1336 u] =
      paramsGateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (paramsGateScope e)
  have flag : (indicators q &&& 16) = 0 ↔ q.params.isSome = false := by
    rw [mask_params]
    cases q.params.isSome <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.params.isSome
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.jump br.2⟩⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.skip br.2⟩⟩

def shareGateLog (b : Buffers) : List Event :=
  [⟨address b.entry 1338,fetchWidth (address b.entry 1338) 1338,[]⟩,
   ⟨address b.entry 1342,fetchWidth (address b.entry 1342) 1342,[]⟩]

theorem shareGateScope (e : Loaded l a) : Scoped .linuxRV a.b (shareGateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1338)
    (by change 1338 + _ ≤ 1482;have := (fw 1338).2;omega) (fw 1338).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1342)
    (by change 1342 + _ ≤ 1482;have := (fw 1342).2;omega) (fw 1342).1 noAccess) ?_
  exact .empty

theorem shareGate (e : Loaded l a) (c : Children RAMMachine)
    (h : FlagsAt l a s 1338 q mark) :
    ∃ t, Route engine .linuxRV a.b c ((shareGateLog a.b).map Observation.step) s t ∧
      FlagsAt l a t (if q.share.isSome then 1344 else 1364) q mark := by
  have g := h.scan
  have f := g.exit
  obtain ⟨r0,p1⟩ := one_andi e f.pc (src := 21) (dst := 10)
    (by decide +kernel) (inst1338 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ g.flags 128 rfl
  let u := regStep l.actualEntry 1338 s 10 (indicators q &&& 128)
  change At (a := a) l u 1342 at p1
  have g1 : ScanAt l a u 1342 q mark := g.afterReg p1 (by decide)
  have bit : HasWord u 10 (indicators q &&& 128) := word_set (validReg _ (by decide)) _
  have br := one_branch e p1 (lhs := 10) (rhs := 0) (target := 1364)
    (by decide +kernel) (inst1342 u (e.controls _ p1.frame).2.1) .eq 22 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) bit rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1338) 1338 s,observe (address l.actualEntry 1342) 1342 u] =
      shareGateLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append br.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (shareGateScope e)
  have flag : (indicators q &&& 128) = 0 ↔ q.share.isSome = false := by
    rw [mask_share]
    cases q.share.isSome <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,flag] at br run
  cases same : q.share.isSome
  · simp only [same,Bool.false_eq_true,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.jump br.2⟩⟩
  · simp only [same,Bool.true_eq_false,if_true,if_false] at br run ⊢
    exact ⟨_,run,⟨g1.skip br.2⟩⟩

end Quic.OnClientHello.RISCV64
