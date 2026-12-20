import Proofs.QuicOnEERISCV64GuardSites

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

structure ExitAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  pc : At (a := a) l s off
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def decodeErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 340,fetchWidth (address b.entry 340) 340,[]⟩,
   ⟨address b.entry 344,fetchWidth (address b.entry 344) 344,[]⟩]

theorem decodeErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (decodeErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 340)
    (by change 340 + _ ≤ 388;have := (fw 340).2;omega) (fw 340).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by change 344 + _ ≤ 388;have := (fw 344).2;omega) (fw 344).1 noAccess) ?_
  exact .empty

theorem decodeError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 340) :
    ∃ t, Route engine .linuxRV a.b c ((decodeErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 306 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst340 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 306
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 340 s 10 306
  change At (a := a) l u 344 at p
  have status : HasWord u 10 306 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 356) (by decide +kernel)
    (inst344 u (e.controls _ p.frame).2.1) 12 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 340) 340 s, observe (address l.actualEntry 344) 344 u] =
      decodeErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (decodeErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def alpnErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 346,fetchWidth (address b.entry 346) 346,[]⟩,
   ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[]⟩]

theorem alpnErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (alpnErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 346)
    (by change 346 + _ ≤ 388;have := (fw 346).2;omega) (fw 346).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 388;have := (fw 350).2;omega) (fw 350).1 noAccess) ?_
  exact .empty

theorem alpnError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 346) :
    ∃ t, Route engine .linuxRV a.b c ((alpnErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 376 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst346 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 376
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 346 s 10 376
  change At (a := a) l u 350 at p
  have status : HasWord u 10 376 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  obtain ⟨jump,finish⟩ := one_jal e p (dest := 356) (by decide +kernel)
    (inst350 u (e.controls _ p.frame).2.1) 6 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 346) 346 s, observe (address l.actualEntry 350) 350 u] =
      alpnErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path.append jump.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (alpnErrorScope e),⟨finish,sp.jump,h.bank⟩,status.jump,rfl⟩

def missingErrorLog (b : Buffers) : List Event :=
  [⟨address b.entry 352,fetchWidth (address b.entry 352) 352,[]⟩]

theorem missingErrorScope (e : Loaded l a) : Scoped .linuxRV a.b (missingErrorLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 352)
    (by change 352 + _ ≤ 388;have := (fw 352).2;omega) (fw 352).1 noAccess) ?_
  exact .empty

theorem missingError (e : Loaded l a) (c : Children RAMMachine) (h : ExitAt l a s 352) :
    ∃ t, Route engine .linuxRV a.b c ((missingErrorLog a.b).map Observation.step) s t ∧
      Ready l a t ∧ HasWord t 10 365 ∧ bytes a t = bytes a s := by
  obtain ⟨r,p⟩ := one_reg e h.pc (n := 10) (by decide +kernel)
    (inst352 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 365
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 352 s 10 365
  change At (a := a) l u 356 at p
  have status : HasWord u 10 365 := word_set (validReg _ (by decide)) _
  have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have events : [observe (address l.actualEntry 352) 352 s] =
      missingErrorLog a.b := by rw [← e.located.entry];rfl
  have path := r.path
  change Path engine .linuxRV a.b [_] s _ at path
  rw [events] at path
  exact ⟨_,.block path (missingErrorScope e),⟨p,sp,h.bank⟩,status,rfl⟩

end Quic.OnEE.RISCV64
