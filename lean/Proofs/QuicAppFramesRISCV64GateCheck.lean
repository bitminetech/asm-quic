import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesRISCV64GateImage
import Proofs.QuicAppFramesRISCV64GateCheckSites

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
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)


variable {n : Nat} {gate : MayElicit.Input}

def permits (gate : MayElicit.Input) (c : Control) := MayElicit.allowed {gate with needsReference := c.need}

def checkDoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[]⟩]

theorem checkDoneScope (e : Loaded l a) : Scoped .linuxRV a.b (checkDoneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 104)
    (by change 104 + _ ≤ 774;have := (fw 104).2;omega) (fw 104).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 106)
    (by change 106 + _ ≤ 774;have := (fw 106).2;omega) (fw 106).1 noAccess) ?_
  exact .empty

theorem checkDone (e : Loaded l a) (h : Active l a s 104 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate .done) :
    ∃ t, Path engine .linuxRV a.b (checkDoneLog a.b) s t ∧
      t.mem = s.mem ∧ (Control.done = .retire → HasWord t 22 a.b.q.sequence.toBitVec) ∧ Active l a t (if permits gate .done then 108 else 150) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate .done :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst104 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 104 s 10 (decision gate .done)
  change At (a := a) l u 106 at pc
  have f : Active l a u 106 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate .done) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 150) (by decide +kernel)
    (inst106 u (e.controls _ pc.frame).2.1) .eq 44 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 104,fetchWidth (address l.actualEntry 104) 104,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate .done) 0 = !permits gate .done := by
    rw [decision_eq,← show permits gate .done = MayElicit.allowed {gate with needsReference := Control.need .done} from rfl];cases permits gate .done <;> decide
  simp only [test] at branch
  rw [checkDoneLog,e.located.entry]
  cases allow : permits gate .done
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.skipNext branch.2⟩

def checkResponseLog (b : Buffers) : List Event :=
  [⟨address b.entry 194,fetchWidth (address b.entry 194) 194,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 196,fetchWidth (address b.entry 196) 196,[]⟩]

theorem checkResponseScope (e : Loaded l a) : Scoped .linuxRV a.b (checkResponseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 194)
    (by change 194 + _ ≤ 774;have := (fw 194).2;omega) (fw 194).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 196)
    (by change 196 + _ ≤ 774;have := (fw 196).2;omega) (fw 196).1 noAccess) ?_
  exact .empty

theorem checkResponse (e : Loaded l a) (h : Active l a s 194 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate .response) :
    ∃ t, Path engine .linuxRV a.b (checkResponseLog a.b) s t ∧
      t.mem = s.mem ∧ (Control.response = .retire → HasWord t 22 a.b.q.sequence.toBitVec) ∧ Active l a t (if permits gate .response then 198 else 260) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate .response :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst194 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 194 s 10 (decision gate .response)
  change At (a := a) l u 196 at pc
  have f : Active l a u 196 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate .response) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 260) (by decide +kernel)
    (inst196 u (e.controls _ pc.frame).2.1) .eq 64 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 194,fetchWidth (address l.actualEntry 194) 194,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate .response) 0 = !permits gate .response := by
    rw [decision_eq,← show permits gate .response = MayElicit.allowed {gate with needsReference := Control.need .response} from rfl];cases permits gate .response <;> decide
  simp only [test] at branch
  rw [checkResponseLog,e.located.entry]
  cases allow : permits gate .response
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.skipNext branch.2⟩

def checkRetireLog (b : Buffers) : List Event :=
  [⟨address b.entry 300,fetchWidth (address b.entry 300) 300,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[]⟩]

theorem checkRetireScope (e : Loaded l a) : Scoped .linuxRV a.b (checkRetireLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 300)
    (by change 300 + _ ≤ 774;have := (fw 300).2;omega) (fw 300).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 774;have := (fw 302).2;omega) (fw 302).1 noAccess) ?_
  exact .empty

theorem checkRetire (e : Loaded l a) (h : Active l a s 300 n)
    (seqAt : Control.retire = .retire → HasWord s 22 a.b.q.sequence.toBitVec)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate .retire) :
    ∃ t, Path engine .linuxRV a.b (checkRetireLog a.b) s t ∧
      t.mem = s.mem ∧ (Control.retire = .retire → HasWord t 22 a.b.q.sequence.toBitVec) ∧ Active l a t (if permits gate .retire then 304 else 376) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate .retire :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst300 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 300 s 10 (decision gate .retire)
  change At (a := a) l u 302 at pc
  have f : Active l a u 302 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate .retire) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 376) (by decide +kernel)
    (inst302 u (e.controls _ pc.frame).2.1) .eq 74 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 300,fetchWidth (address l.actualEntry 300) 300,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate .retire) 0 = !permits gate .retire := by
    rw [decision_eq,← show permits gate .retire = MayElicit.allowed {gate with needsReference := Control.need .retire} from rfl];cases permits gate .retire <;> decide
  simp only [test] at branch
  rw [checkRetireLog,e.located.entry]
  cases allow : permits gate .retire
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,fun eq => jump_keeps ((seqAt eq).regKeep (by decide)) (by decide) (by decide),f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,fun eq => skip_keeps ((seqAt eq).regKeep (by decide)) (by decide) (by decide),f.skipNext branch.2⟩

def checkDataLog (b : Buffers) : List Event :=
  [⟨address b.entry 418,fetchWidth (address b.entry 418) 418,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 420,fetchWidth (address b.entry 420) 420,[]⟩]

theorem checkDataScope (e : Loaded l a) : Scoped .linuxRV a.b (checkDataLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 418)
    (by change 418 + _ ≤ 774;have := (fw 418).2;omega) (fw 418).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by change 420 + _ ≤ 774;have := (fw 420).2;omega) (fw 420).1 noAccess) ?_
  exact .empty

theorem checkData (e : Loaded l a) (h : Active l a s 418 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate .data) :
    ∃ t, Path engine .linuxRV a.b (checkDataLog a.b) s t ∧
      t.mem = s.mem ∧ (Control.data = .retire → HasWord t 22 a.b.q.sequence.toBitVec) ∧ Active l a t (if permits gate .data then 422 else 504) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate .data :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst418 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 418 s 10 (decision gate .data)
  change At (a := a) l u 420 at pc
  have f : Active l a u 420 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate .data) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 504) (by decide +kernel)
    (inst420 u (e.controls _ pc.frame).2.1) .eq 84 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 418,fetchWidth (address l.actualEntry 418) 418,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate .data) 0 = !permits gate .data := by
    rw [decision_eq,← show permits gate .data = MayElicit.allowed {gate with needsReference := Control.need .data} from rfl];cases permits gate .data <;> decide
  simp only [test] at branch
  rw [checkDataLog,e.located.entry]
  cases allow : permits gate .data
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.skipNext branch.2⟩

def checkStreamsLog (b : Buffers) : List Event :=
  [⟨address b.entry 546,fetchWidth (address b.entry 546) 546,[(.read,localPtr .linuxRV b 56,8)]⟩,
   ⟨address b.entry 548,fetchWidth (address b.entry 548) 548,[]⟩]

theorem checkStreamsScope (e : Loaded l a) : Scoped .linuxRV a.b (checkStreamsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 546)
    (by change 546 + _ ≤ 774;have := (fw 546).2;omega) (fw 546).1 (singleAccess
      (x := (.read,localPtr .linuxRV a.b 56,8)) (show reads .linuxRV a.b (localPtr .linuxRV a.b 56) 8 from
        .inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 548)
    (by change 548 + _ ≤ 774;have := (fw 548).2;omega) (fw 548).1 noAccess) ?_
  exact .empty

theorem checkStreams (e : Loaded l a) (h : Active l a s 546 n)
    (result : Quic.StreamFree.Registered.wordAt (bytes a s) (localPtr .linuxRV a.b 56) = decision gate .streams) :
    ∃ t, Path engine .linuxRV a.b (checkStreamsLog a.b) s t ∧
      t.mem = s.mem ∧ (Control.streams = .retire → HasWord t 22 a.b.q.sequence.toBitVec) ∧ Active l a t (if permits gate .streams then 550 else 632) n := by
  have g := e.geometry
  have hit := g.localInside (off := 56) (n := 8) (by decide) (by decide)
  have valid : (localPtr .linuxRV a.b 56).toNat+8 ≤ 2^64 := subvalid g.stack hit
  have access : canRead a.b (localPtr .linuxRV a.b 56) 8 :=
    ⟨by decide,g.localAlign (off := 56) (by decide) (by decide),
      .inr (.inr (.inr hit))⟩
  have data : mappedBytes (mapping a s) (localPtr .linuxRV a.b 56) 8 = decision gate .streams :=
    (mappedWord valid rfl).trans result
  obtain ⟨read,pc⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst546 s (e.controls _ h.atSite.frame).2.1) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) _ h.sp 168 rfl (localPtr .linuxRV a.b 56) rfl access
    (.inl (by simp [duringCall,xreg,volatileReg,ScratchRegister]))
  rw [data] at read pc
  let u := regStep l.actualEntry 546 s 10 (decision gate .streams)
  change At (a := a) l u 548 at pc
  have f : Active l a u 548 n := h.regNext pc (by decide)
  have value : HasWord u 10 (decision gate .streams) := word_set (validReg _ (by decide)) _
  have branch := one_branch e pc (lhs := 10) (rhs := 0) (target := 632) (by decide +kernel)
    (inst548 u (e.controls _ pc.frame).2.1) .eq 84 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    value rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have first := read.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 546,fetchWidth (address l.actualEntry 546) 546,
    [(.read,reg s .x2+168,8)]⟩] s u at first
  rw [reg2 h.sp] at first
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (decision gate .streams) 0 = !permits gate .streams := by
    rw [decision_eq,← show permits gate .streams = MayElicit.allowed {gate with needsReference := Control.need .streams} from rfl];cases permits gate .streams <;> decide
  simp only [test] at branch
  rw [checkStreamsLog,e.located.entry]
  cases allow : permits gate .streams
  · simp only [allow,Bool.not_false,if_true] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.jumpNext branch.2⟩
  · simp only [allow,Bool.not_true,Bool.false_eq_true,if_false] at branch
    exact ⟨_,first.append branch.1.path,rfl,(fun eq => nomatch eq),f.skipNext branch.2⟩

def resultLog (b : Buffers) : Control → List Event
  | .done => checkDoneLog b
  | .response => checkResponseLog b
  | .retire => checkRetireLog b
  | .data => checkDataLog b
  | .streams => checkStreamsLog b

def emitAt : Control → Nat
  | .done => 108
  | .response => 198
  | .retire => 304
  | .data => 422
  | .streams => 550

def controlEnd : Control → Nat
  | .done => 150
  | .response => 260
  | .retire => 376
  | .data => 504
  | .streams => 632

theorem checkGate (e : Loaded l a) (ctx : GateContext) (h : AfterGate l a s ctx) :
    ∃ t, Path engine .linuxRV a.b (resultLog a.b ctx.c) s t ∧
      t.mem = s.mem ∧ (ctx.c = .retire → HasWord t 22 a.b.q.sequence.toBitVec) ∧ Active l a t
        (if permits ctx.gate ctx.c then emitAt ctx.c else controlEnd ctx.c) ctx.n := by
  obtain ⟨c,gate,m,n⟩ := ctx
  cases c
  · exact checkDone e h.active h.result
  · exact checkResponse e h.active h.result
  · exact checkRetire e h.active h.sequence h.result
  · exact checkData e h.active h.result
  · exact checkStreams e h.active h.result

theorem resultScope (e : Loaded l a) (c : Control) :
    Scoped .linuxRV a.b (resultLog a.b c) := by
  cases c
  · exact checkDoneScope e
  · exact checkResponseScope e
  · exact checkRetireScope e
  · exact checkDataScope e
  · exact checkStreamsScope e

end Quic.AppFrames.RISCV64
