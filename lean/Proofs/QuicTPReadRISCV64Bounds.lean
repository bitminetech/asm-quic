import Proofs.QuicTPReadRISCV64Scale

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

def udpBoundLog (b : Buffers) : List Event :=
  [⟨address b.entry 412,fetchWidth (address b.entry 412) 412,[]⟩,
   ⟨address b.entry 416,fetchWidth (address b.entry 416) 416,[]⟩]

theorem udpBoundScope (e : Loaded l a) : Scoped .linuxRV a.b (udpBoundLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 412)
    (by change 412 + _ ≤ 1088;have := (fw 412).2;omega) (fw 412).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by change 416 + _ ≤ 1088;have := (fw 416).2;omega) (fw 416).1 noAccess) ?_
  exact .empty

theorem checkUdpBound (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 412 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 11 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((udpBoundLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if n.val < 1200 then 1054 else 420) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 11 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (boundOpDecode0 s (e.controls _ h.pc.frame).2.2) (validReg _ (by decide)) 1200
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 412 s 5 1200
  change At (a := a) l u 416 at p1
  have factor : HasWord u 5 1200 := word_set (validReg _ (by decide)) _
  have data : HasWord u 11 (BitVec.ofNat 64 n.val) := val.regKeep (by decide)
  have finish : HasWord u 24 last := next.regKeep (by decide)
  have stage : LoopAt l a u 416 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 11) (rhs := 5) (target := 1054)
    (by decide +kernel) (boundOpDecode1 u (e.controls _ stage.pc.frame).2.2) 638 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) data factor rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 412) 412 s,
      observe (address l.actualEntry 416) 416 u] = udpBoundLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (udpBoundScope e)
  rw [number_nat,show (1200 : Address).toNat = 1200 by rfl] at branch run
  by_cases reject : n.val < 1200
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩

def streamsBoundLog (b : Buffers) : List Event :=
  [⟨address b.entry 460,fetchWidth (address b.entry 460) 460,[]⟩,
   ⟨address b.entry 462,fetchWidth (address b.entry 462) 462,[]⟩,
   ⟨address b.entry 464,fetchWidth (address b.entry 464) 464,[]⟩]

theorem streamsBoundScope (e : Loaded l a) : Scoped .linuxRV a.b (streamsBoundLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 460)
    (by change 460 + _ ≤ 1088;have := (fw 460).2;omega) (fw 460).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 462)
    (by change 462 + _ ≤ 1088;have := (fw 462).2;omega) (fw 462).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 464)
    (by change 464 + _ ≤ 1088;have := (fw 464).2;omega) (fw 464).1 noAccess) ?_
  exact .empty

theorem checkStreamsBound (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 460 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 11 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((streamsBoundLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 2^60 < n.val then 1054 else 468) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 11 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (boundOpDecode2 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 460 s 5 1
  change At (a := a) l u 462 at p1
  have one : HasWord u 5 1 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_slli e p1 (src := 5) (dst := 5) (by decide +kernel)
    (boundOpDecode3 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 1 one 60 rfl
  let v := regStep l.actualEntry 462 u 5 1152921504606846976
  change At (a := a) l v 464 at p2
  have factor : HasWord v 5 1152921504606846976 := word_set (validReg _ (by decide)) _
  have data : HasWord v 11 (BitVec.ofNat 64 n.val) := (val.regKeep (by decide)).regKeep (by decide)
  have finish : HasWord v 24 last := (next.regKeep (by decide)).regKeep (by decide)
  have stage : LoopAt l a v 464 cur wire q :=
    ⟨p2,(h.sp.regKeep (by decide)).regKeep (by decide),(h.conn.regKeep (by decide)).regKeep (by decide),
      (h.cursor.regKeep (by decide)).regKeep (by decide),(h.stop.regKeep (by decide)).regKeep (by decide),
      (h.seen.regKeep (by decide)).regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 5) (rhs := 11) (target := 1054)
    (by decide +kernel) (boundOpDecode4 v (e.controls _ stage.pc.frame).2.2) 590 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) factor data rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 460) 460 s,
      observe (address l.actualEntry 462) 462 u,
      observe (address l.actualEntry 464) 464 v] = streamsBoundLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append branch.1.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (streamsBoundScope e)
  rw [number_nat,show (1152921504606846976 : Address).toNat = 2^60 by rfl] at branch run
  by_cases reject : 2^60 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩

def uniStreamsBoundLog (b : Buffers) : List Event :=
  [⟨address b.entry 478,fetchWidth (address b.entry 478) 478,[]⟩,
   ⟨address b.entry 480,fetchWidth (address b.entry 480) 480,[]⟩,
   ⟨address b.entry 482,fetchWidth (address b.entry 482) 482,[]⟩]

theorem uniStreamsBoundScope (e : Loaded l a) : Scoped .linuxRV a.b (uniStreamsBoundLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 478)
    (by change 478 + _ ≤ 1088;have := (fw 478).2;omega) (fw 478).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 480)
    (by change 480 + _ ≤ 1088;have := (fw 480).2;omega) (fw 480).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 482)
    (by change 482 + _ ≤ 1088;have := (fw 482).2;omega) (fw 482).1 noAccess) ?_
  exact .empty

theorem checkUniStreamsBound (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 478 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 11 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((uniStreamsBoundLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 2^60 < n.val then 1054 else 486) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 11 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (boundOpDecode5 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 478 s 5 1
  change At (a := a) l u 480 at p1
  have one : HasWord u 5 1 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_slli e p1 (src := 5) (dst := 5) (by decide +kernel)
    (boundOpDecode6 u (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 1 one 60 rfl
  let v := regStep l.actualEntry 480 u 5 1152921504606846976
  change At (a := a) l v 482 at p2
  have factor : HasWord v 5 1152921504606846976 := word_set (validReg _ (by decide)) _
  have data : HasWord v 11 (BitVec.ofNat 64 n.val) := (val.regKeep (by decide)).regKeep (by decide)
  have finish : HasWord v 24 last := (next.regKeep (by decide)).regKeep (by decide)
  have stage : LoopAt l a v 482 cur wire q :=
    ⟨p2,(h.sp.regKeep (by decide)).regKeep (by decide),(h.conn.regKeep (by decide)).regKeep (by decide),
      (h.cursor.regKeep (by decide)).regKeep (by decide),(h.stop.regKeep (by decide)).regKeep (by decide),
      (h.seen.regKeep (by decide)).regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 5) (rhs := 11) (target := 1054)
    (by decide +kernel) (boundOpDecode7 v (e.controls _ stage.pc.frame).2.2) 572 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) factor data rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 478) 478 s,
      observe (address l.actualEntry 480) 480 u,
      observe (address l.actualEntry 482) 482 v] = uniStreamsBoundLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append branch.1.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (uniStreamsBoundScope e)
  rw [number_nat,show (1152921504606846976 : Address).toNat = 2^60 by rfl] at branch run
  by_cases reject : 2^60 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩

def exponentBoundLog (b : Buffers) : List Event :=
  [⟨address b.entry 494,fetchWidth (address b.entry 494) 494,[]⟩,
   ⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[]⟩]

theorem exponentBoundScope (e : Loaded l a) : Scoped .linuxRV a.b (exponentBoundLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 494)
    (by change 494 + _ ≤ 1088;have := (fw 494).2;omega) (fw 494).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 496)
    (by change 496 + _ ≤ 1088;have := (fw 496).2;omega) (fw 496).1 noAccess) ?_
  exact .empty

theorem checkExponentBound (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 494 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 11 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((exponentBoundLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 20 < n.val then 1054 else 500) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 11 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (boundOpDecode8 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 20
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 494 s 5 20
  change At (a := a) l u 496 at p1
  have factor : HasWord u 5 20 := word_set (validReg _ (by decide)) _
  have data : HasWord u 11 (BitVec.ofNat 64 n.val) := val.regKeep (by decide)
  have finish : HasWord u 24 last := next.regKeep (by decide)
  have stage : LoopAt l a u 496 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 5) (rhs := 11) (target := 1054)
    (by decide +kernel) (boundOpDecode9 u (e.controls _ stage.pc.frame).2.2) 558 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) factor data rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 494) 494 s,
      observe (address l.actualEntry 496) 496 u] = exponentBoundLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (exponentBoundScope e)
  rw [number_nat,show (20 : Address).toNat = 20 by rfl] at branch run
  by_cases reject : 20 < n.val
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩

def delayBoundLog (b : Buffers) : List Event :=
  [⟨address b.entry 510,fetchWidth (address b.entry 510) 510,[]⟩,
   ⟨address b.entry 512,fetchWidth (address b.entry 512) 512,[]⟩]

theorem delayBoundScope (e : Loaded l a) : Scoped .linuxRV a.b (delayBoundLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 510)
    (by change 510 + _ ≤ 1088;have := (fw 510).2;omega) (fw 510).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 512)
    (by change 512 + _ ≤ 1088;have := (fw 512).2;omega) (fw 512).1 noAccess) ?_
  exact .empty

theorem checkDelayBound (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 510 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 11 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((delayBoundLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if 16384 ≤ n.val then 1054 else 516) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 11 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (boundOpDecode10 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 16384
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 510 s 5 16384
  change At (a := a) l u 512 at p1
  have factor : HasWord u 5 16384 := word_set (validReg _ (by decide)) _
  have data : HasWord u 11 (BitVec.ofNat 64 n.val) := val.regKeep (by decide)
  have finish : HasWord u 24 last := next.regKeep (by decide)
  have stage : LoopAt l a u 512 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_branch e stage.pc (lhs := 11) (rhs := 5) (target := 1054)
    (by decide +kernel) (boundOpDecode11 u (e.controls _ stage.pc.frame).2.2) .ge 542 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) data factor rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 510) 510 s,
      observe (address l.actualEntry 512) 512 u] = delayBoundLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (delayBoundScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ge (BitVec.ofNat 64 n.val) 16384 =
      decide (16384 ≤ n.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,number_nat]
    rfl
  rw [cond] at branch run
  by_cases reject : 16384 ≤ n.val
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩

def cidLimitBoundLog (b : Buffers) : List Event :=
  [⟨address b.entry 534,fetchWidth (address b.entry 534) 534,[]⟩,
   ⟨address b.entry 536,fetchWidth (address b.entry 536) 536,[]⟩]

theorem cidLimitBoundScope (e : Loaded l a) : Scoped .linuxRV a.b (cidLimitBoundLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 534)
    (by change 534 + _ ≤ 1088;have := (fw 534).2;omega) (fw 534).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 536)
    (by change 536 + _ ≤ 1088;have := (fw 536).2;omega) (fw 536).1 noAccess) ?_
  exact .empty

theorem checkCidLimitBound (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 534 cur wire q) (next : HasWord s 24 last)
    (val : HasWord s 11 (BitVec.ofNat 64 n.val)) :
    ∃ t, Route engine .linuxRV a.b c ((cidLimitBoundLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if n.val < 2 then 1054 else 540) cur wire q ∧
      HasWord t 24 last ∧ HasWord t 11 (BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (boundOpDecode12 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 2
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 534 s 5 2
  change At (a := a) l u 536 at p1
  have factor : HasWord u 5 2 := word_set (validReg _ (by decide)) _
  have data : HasWord u 11 (BitVec.ofNat 64 n.val) := val.regKeep (by decide)
  have finish : HasWord u 24 last := next.regKeep (by decide)
  have stage : LoopAt l a u 536 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_bltu e stage.pc (lhs := 11) (rhs := 5) (target := 1054)
    (by decide +kernel) (boundOpDecode13 u (e.controls _ stage.pc.frame).2.2) 518 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) data factor rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 534) 534 s,
      observe (address l.actualEntry 536) 536 u] = cidLimitBoundLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (cidLimitBoundScope e)
  rw [number_nat,show (2 : Address).toNat = 2 by rfl] at branch run
  by_cases reject : n.val < 2
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump,data.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip,data.skip⟩

end Quic.TPRead.RISCV64
