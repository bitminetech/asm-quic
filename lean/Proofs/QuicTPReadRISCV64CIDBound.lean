import Proofs.QuicTPReadRISCV64CIDBoundSites
import Proofs.QuicTPReadIdentity

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def originalSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 552,fetchWidth (address b.entry 552) 552,[]⟩,
   ⟨address b.entry 554,fetchWidth (address b.entry 554) 554,[]⟩]

theorem originalSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (originalSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 552)
    (by change 552 + _ ≤ 1088;have := (fw 552).2;omega) (fw 552).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 554)
    (by change 554 + _ ≤ 1088;have := (fw 554).2;omega) (fw 554).1 noAccess) ?_
  exact .empty

theorem originalSizeCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 552 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 23 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((originalSizeLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 20 < n.val then 1054 else 558) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 23 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (cidOpDecode0 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 20
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 552 s 5 20
  change At (a := a) l u 554 at p1
  have factor : HasWord u 5 20 := word_set (validReg _ (by decide)) _
  have data : HasWord u 23 (BitVec.ofNat 64 n.val) := val.regKeep (by decide)
  have finish : HasWord u 24 last := next.regKeep (by decide)
  have stage : LoopAt l a u 554 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 5) (rhs := 23) (target := 1054)
    (by decide +kernel) (cidOpDecode1 u (e.controls _ stage.pc.frame).2.2) 500 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) factor data rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 552) 552 s,
      observe (address l.actualEntry 554) 554 u] = originalSizeLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (originalSizeScope e)
  rw [number_nat,show (20 : Address).toNat = 20 by rfl] at branch run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩


def initialSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 724,fetchWidth (address b.entry 724) 724,[]⟩,
   ⟨address b.entry 726,fetchWidth (address b.entry 726) 726,[]⟩]

theorem initialSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (initialSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 724)
    (by change 724 + _ ≤ 1088;have := (fw 724).2;omega) (fw 724).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 726)
    (by change 726 + _ ≤ 1088;have := (fw 726).2;omega) (fw 726).1 noAccess) ?_
  exact .empty

theorem initialSizeCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 724 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 23 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((initialSizeLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 20 < n.val then 1054 else 730) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 23 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (cidOpDecode2 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 20
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 724 s 5 20
  change At (a := a) l u 726 at p1
  have factor : HasWord u 5 20 := word_set (validReg _ (by decide)) _
  have data : HasWord u 23 (BitVec.ofNat 64 n.val) := val.regKeep (by decide)
  have finish : HasWord u 24 last := next.regKeep (by decide)
  have stage : LoopAt l a u 726 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 5) (rhs := 23) (target := 1054)
    (by decide +kernel) (cidOpDecode3 u (e.controls _ stage.pc.frame).2.2) 328 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) factor data rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 724) 724 s,
      observe (address l.actualEntry 726) 726 u] = initialSizeLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (initialSizeScope e)
  rw [number_nat,show (20 : Address).toNat = 20 by rfl] at branch run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩


def retrySizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 812,fetchWidth (address b.entry 812) 812,[]⟩,
   ⟨address b.entry 814,fetchWidth (address b.entry 814) 814,[]⟩]

theorem retrySizeScope (e : Loaded l a) : Scoped .linuxRV a.b (retrySizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 812)
    (by change 812 + _ ≤ 1088;have := (fw 812).2;omega) (fw 812).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 814)
    (by change 814 + _ ≤ 1088;have := (fw 814).2;omega) (fw 814).1 noAccess) ?_
  exact .empty

theorem retrySizeCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 812 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 23 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((retrySizeLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 20 < n.val then 1054 else 818) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 23 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (cidOpDecode4 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 20
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 812 s 5 20
  change At (a := a) l u 814 at p1
  have factor : HasWord u 5 20 := word_set (validReg _ (by decide)) _
  have data : HasWord u 23 (BitVec.ofNat 64 n.val) := val.regKeep (by decide)
  have finish : HasWord u 24 last := next.regKeep (by decide)
  have stage : LoopAt l a u 814 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 5) (rhs := 23) (target := 1054)
    (by decide +kernel) (cidOpDecode5 u (e.controls _ stage.pc.frame).2.2) 240 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) factor data rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 812) 812 s,
      observe (address l.actualEntry 814) 814 u] = retrySizeLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (retrySizeScope e)
  rw [number_nat,show (20 : Address).toNat = 20 by rfl] at branch run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩

end Quic.TPRead.RISCV64
