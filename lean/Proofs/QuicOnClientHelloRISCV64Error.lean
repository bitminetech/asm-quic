import Proofs.QuicOnClientHelloRISCV64GuardSites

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

structure ExitAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : At (a := a) l s off
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def decodeErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 1412,fetchWidth (address b.entry 1412) 1412,[]⟩,
   ⟨address b.entry 1416,fetchWidth (address b.entry 1416) 1416,[]⟩]

theorem decodeErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (decodeErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1412)
    (by change 1412 + _ ≤ 1482;have := (fw 1412).2;omega) (fw 1412).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1416)
    (by change 1416 + _ ≤ 1482;have := (fw 1416).2;omega) (fw 1416).1 noAccess) ?_
  exact .empty

theorem decodeError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 1412) :
    ∃ t, Route engine .linuxRV a.b c ((decodeErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 306 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst1412 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 306
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1412 s 10 306
  change At (a := a) l u 1416 at p
  have status : HasWord u 10 306 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 1450) (by decide +kernel)
    (inst1416 u (e.controls _ p.frame).2.1) 34 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1412) 1412 s, observe (address l.actualEntry 1416) 1416 u] =
      decodeErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (decodeErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def illegalErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 1418,fetchWidth (address b.entry 1418) 1418,[]⟩,
   ⟨address b.entry 1422,fetchWidth (address b.entry 1422) 1422,[]⟩]

theorem illegalErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (illegalErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1418)
    (by change 1418 + _ ≤ 1482;have := (fw 1418).2;omega) (fw 1418).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1422)
    (by change 1422 + _ ≤ 1482;have := (fw 1422).2;omega) (fw 1422).1 noAccess) ?_
  exact .empty

theorem illegalError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 1418) :
    ∃ t, Route engine .linuxRV a.b c ((illegalErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 303 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst1418 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 303
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1418 s 10 303
  change At (a := a) l u 1422 at p
  have status : HasWord u 10 303 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 1450) (by decide +kernel)
    (inst1422 u (e.controls _ p.frame).2.1) 28 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1418) 1418 s, observe (address l.actualEntry 1422) 1422 u] =
      illegalErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (illegalErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def versionErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 1424,fetchWidth (address b.entry 1424) 1424,[]⟩,
   ⟨address b.entry 1428,fetchWidth (address b.entry 1428) 1428,[]⟩]

theorem versionErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (versionErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1424)
    (by change 1424 + _ ≤ 1482;have := (fw 1424).2;omega) (fw 1424).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1428)
    (by change 1428 + _ ≤ 1482;have := (fw 1428).2;omega) (fw 1428).1 noAccess) ?_
  exact .empty

theorem versionError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 1424) :
    ∃ t, Route engine .linuxRV a.b c ((versionErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 326 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst1424 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 326
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1424 s 10 326
  change At (a := a) l u 1428 at p
  have status : HasWord u 10 326 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 1450) (by decide +kernel)
    (inst1428 u (e.controls _ p.frame).2.1) 22 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1424) 1424 s, observe (address l.actualEntry 1428) 1428 u] =
      versionErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (versionErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def handshakeErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 1430,fetchWidth (address b.entry 1430) 1430,[]⟩,
   ⟨address b.entry 1434,fetchWidth (address b.entry 1434) 1434,[]⟩]

theorem handshakeErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (handshakeErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1430)
    (by change 1430 + _ ≤ 1482;have := (fw 1430).2;omega) (fw 1430).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1434)
    (by change 1434 + _ ≤ 1482;have := (fw 1434).2;omega) (fw 1434).1 noAccess) ?_
  exact .empty

theorem handshakeError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 1430) :
    ∃ t, Route engine .linuxRV a.b c ((handshakeErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 296 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst1430 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 296
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1430 s 10 296
  change At (a := a) l u 1434 at p
  have status : HasWord u 10 296 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 1450) (by decide +kernel)
    (inst1434 u (e.controls _ p.frame).2.1) 16 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1430) 1430 s, observe (address l.actualEntry 1434) 1434 u] =
      handshakeErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (handshakeErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def alpnErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 1436,fetchWidth (address b.entry 1436) 1436,[]⟩,
   ⟨address b.entry 1440,fetchWidth (address b.entry 1440) 1440,[]⟩]

theorem alpnErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (alpnErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1436)
    (by change 1436 + _ ≤ 1482;have := (fw 1436).2;omega) (fw 1436).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1440)
    (by change 1440 + _ ≤ 1482;have := (fw 1440).2;omega) (fw 1440).1 noAccess) ?_
  exact .empty

theorem alpnError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 1436) :
    ∃ t, Route engine .linuxRV a.b c ((alpnErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 376 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst1436 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 376
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1436 s 10 376
  change At (a := a) l u 1440 at p
  have status : HasWord u 10 376 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 1450) (by decide +kernel)
    (inst1440 u (e.controls _ p.frame).2.1) 10 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1436) 1436 s, observe (address l.actualEntry 1440) 1440 u] =
      alpnErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (alpnErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def protocolErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 1442,fetchWidth (address b.entry 1442) 1442,[]⟩,
   ⟨address b.entry 1444,fetchWidth (address b.entry 1444) 1444,[]⟩]

theorem protocolErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (protocolErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1442)
    (by change 1442 + _ ≤ 1482;have := (fw 1442).2;omega) (fw 1442).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 1444)
    (by change 1444 + _ ≤ 1482;have := (fw 1444).2;omega) (fw 1444).1 noAccess) ?_
  exact .empty

theorem protocolError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 1442) :
    ∃ t, Route engine .linuxRV a.b c ((protocolErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 10 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst1442 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 10
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1442 s 10 10
  change At (a := a) l u 1444 at p
  have status : HasWord u 10 10 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 1450) (by decide +kernel)
    (inst1444 u (e.controls _ p.frame).2.1) 6 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 1442) 1442 s, observe (address l.actualEntry 1444) 1444 u] =
      protocolErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (protocolErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def missingErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 1446,fetchWidth (address b.entry 1446) 1446,[]⟩]

theorem missingErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (missingErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1446)
    (by change 1446 + _ ≤ 1482;have := (fw 1446).2;omega) (fw 1446).1 noAccess) ?_
  exact .empty

theorem missingError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 1446) :
    ∃ t, Route engine .linuxRV a.b c ((missingErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 365 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst1446 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 365
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 1446 s 10 365
  change At (a := a) l u 1450 at p
  have status : HasWord u 10 365 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have events : [observe (address l.actualEntry 1446) 1446 s] =
      missingErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path
  change Path engine .linuxRV a.b [_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (missingErrorScope e),⟨p,sp,h.bank⟩,status,rfl⟩

end Quic.OnClientHello.RISCV64
