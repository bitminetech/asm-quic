import Proofs.QuicTPReadRISCV64RoleSites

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

theorem MarkedAt.skip {d off next : Nat} {cur : Address} {q : Pending} {wire : Wire}
    {base : Address} (h : MarkedAt l a s d cur wire q key)
    (pc : At (a := a) l (skipStep base off s) next) :
    MarkedAt l a (skipStep base off s) next cur wire q key :=
  ⟨pc,h.sp.skip,h.conn.skip,h.cursor.skip,h.stop.skip,h.seen.skip,h.mem⟩

theorem MarkedAt.jump {d off next : Nat} {cur : Address} {q : Pending} {wire : Wire}
    {base dest : Address} (h : MarkedAt l a s d cur wire q key)
    (pc : At (a := a) l (jumpStep base off s dest) next) :
    MarkedAt l a (jumpStep base off s dest) next cur wire q key :=
  ⟨pc,h.sp.jump,h.conn.jump,h.cursor.jump,h.stop.jump,h.seen.jump,h.mem⟩


def originalRoleLog (b : Buffers) : List Event :=
  [⟨address b.entry 544,fetchWidth (address b.entry 544) 544,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 548,fetchWidth (address b.entry 548) 548,[]⟩]

theorem originalRoleScope (e : Loaded l a) : Scoped .linuxRV a.b (originalRoleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 544)
    (by change 544 + _ ≤ 1088;have := (fw 544).2;omega) (fw 544).1 (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads .linuxRV a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 548)
    (by change 548 + _ ≤ 1088;have := (fw 548).2;omega) (fw 548).1 noAccess) ?_
  exact .empty

theorem originalRoleCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 544 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine .linuxRV a.b c ((originalRoleLog a.b).map Observation.step) s t ∧
      MarkedAt l a t (if (context (view (bytes a a.initial) a.b.connection)).server = false then 552 else 1054) cur wire q key ∧
      Payload a t cur id n := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (roleOpDecode0 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.conn 16 rfl
    (a.b.connection+16) rfl
    ⟨by decide,g.connectionAligned (d := 16) (by decide) (by decide),
      .inl (g.connectionRead (d := 16) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (show (a.b.connection+16).toNat+8 ≤ 2^64 from g.connectionFit (d := 16) (by decide)) rfl,h.mem.roleWord g e.valid] at r0 p1
  let u := regStep l.actualEntry 544 s 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat)
  have val : HasWord u 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) := word_set (validReg _ (by decide)) _
  have stage : MarkedAt l a u 548 cur wire q key :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have next : Payload a u cur id n :=
    ⟨args.key.regKeep (by decide),args.len.regKeep (by decide),args.finish.regKeep (by decide)⟩
  have conn : reg s .x9 = a.b.connection := by
    have conn := h.conn
    change s.regs.get? .x9 = some a.b.connection at conn
    simp [reg,conn]
  have r := one_branch e stage.pc (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (roleOpDecode1 u (e.controls _ stage.pc.frame).2.2) .ne 506 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 544) 544 s,observe (address l.actualEntry 548) 548 u] =
      originalRoleLog a.b := by
    rw [← e.located.entry]
    change ([⟨address a.b.entry 544,fetchWidth (address a.b.entry 544) 544,[(.read,reg s .x9+16,8)]⟩,
      ⟨address a.b.entry 548,fetchWidth (address a.b.entry 548) 548,[]⟩] : List Event) = _
    rw [conn];rfl
  have path := r0.path.append r.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (originalRoleScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) 0 =
      decide (¬ ((context (view (bytes a a.initial) a.b.connection)).server = false)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,roleZero]
  rw [cond] at r run
  by_cases ok : (context (view (bytes a a.initial) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a a.initial) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at r run ⊢
    exact ⟨_,run,stage.skip r.2,⟨next.key.skip,next.len.skip,next.finish.skip⟩⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at r run ⊢
    exact ⟨_,run,stage.jump r.2,⟨next.key.jump,next.len.jump,next.finish.jump⟩⟩


def tokenRoleLog (b : Buffers) : List Event :=
  [⟨address b.entry 616,fetchWidth (address b.entry 616) 616,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 620,fetchWidth (address b.entry 620) 620,[]⟩]

theorem tokenRoleScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenRoleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 616)
    (by change 616 + _ ≤ 1088;have := (fw 616).2;omega) (fw 616).1 (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads .linuxRV a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 620)
    (by change 620 + _ ≤ 1088;have := (fw 620).2;omega) (fw 620).1 noAccess) ?_
  exact .empty

theorem tokenRoleCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 616 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine .linuxRV a.b c ((tokenRoleLog a.b).map Observation.step) s t ∧
      MarkedAt l a t (if (context (view (bytes a a.initial) a.b.connection)).server = false then 624 else 1054) cur wire q key ∧
      Payload a t cur id n := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (roleOpDecode2 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.conn 16 rfl
    (a.b.connection+16) rfl
    ⟨by decide,g.connectionAligned (d := 16) (by decide) (by decide),
      .inl (g.connectionRead (d := 16) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (show (a.b.connection+16).toNat+8 ≤ 2^64 from g.connectionFit (d := 16) (by decide)) rfl,h.mem.roleWord g e.valid] at r0 p1
  let u := regStep l.actualEntry 616 s 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat)
  have val : HasWord u 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) := word_set (validReg _ (by decide)) _
  have stage : MarkedAt l a u 620 cur wire q key :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have next : Payload a u cur id n :=
    ⟨args.key.regKeep (by decide),args.len.regKeep (by decide),args.finish.regKeep (by decide)⟩
  have conn : reg s .x9 = a.b.connection := by
    have conn := h.conn
    change s.regs.get? .x9 = some a.b.connection at conn
    simp [reg,conn]
  have r := one_branch e stage.pc (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (roleOpDecode3 u (e.controls _ stage.pc.frame).2.2) .ne 434 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 616) 616 s,observe (address l.actualEntry 620) 620 u] =
      tokenRoleLog a.b := by
    rw [← e.located.entry]
    change ([⟨address a.b.entry 616,fetchWidth (address a.b.entry 616) 616,[(.read,reg s .x9+16,8)]⟩,
      ⟨address a.b.entry 620,fetchWidth (address a.b.entry 620) 620,[]⟩] : List Event) = _
    rw [conn];rfl
  have path := r0.path.append r.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (tokenRoleScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) 0 =
      decide (¬ ((context (view (bytes a a.initial) a.b.connection)).server = false)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,roleZero]
  rw [cond] at r run
  by_cases ok : (context (view (bytes a a.initial) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a a.initial) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at r run ⊢
    exact ⟨_,run,stage.skip r.2,⟨next.key.skip,next.len.skip,next.finish.skip⟩⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at r run ⊢
    exact ⟨_,run,stage.jump r.2,⟨next.key.jump,next.len.jump,next.finish.jump⟩⟩


def retryRoleLog (b : Buffers) : List Event :=
  [⟨address b.entry 788,fetchWidth (address b.entry 788) 788,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 792,fetchWidth (address b.entry 792) 792,[]⟩]

theorem retryRoleScope (e : Loaded l a) : Scoped .linuxRV a.b (retryRoleLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 788)
    (by change 788 + _ ≤ 1088;have := (fw 788).2;omega) (fw 788).1 (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads .linuxRV a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 792)
    (by change 792 + _ ≤ 1088;have := (fw 792).2;omega) (fw 792).1 noAccess) ?_
  exact .empty

theorem retryRoleCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 788 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine .linuxRV a.b c ((retryRoleLog a.b).map Observation.step) s t ∧
      MarkedAt l a t (if (context (view (bytes a a.initial) a.b.connection)).server = false then 796 else 1054) cur wire q key ∧
      Payload a t cur id n := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (roleOpDecode4 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.conn 16 rfl
    (a.b.connection+16) rfl
    ⟨by decide,g.connectionAligned (d := 16) (by decide) (by decide),
      .inl (g.connectionRead (d := 16) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (show (a.b.connection+16).toNat+8 ≤ 2^64 from g.connectionFit (d := 16) (by decide)) rfl,h.mem.roleWord g e.valid] at r0 p1
  let u := regStep l.actualEntry 788 s 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat)
  have val : HasWord u 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) := word_set (validReg _ (by decide)) _
  have stage : MarkedAt l a u 792 cur wire q key :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have next : Payload a u cur id n :=
    ⟨args.key.regKeep (by decide),args.len.regKeep (by decide),args.finish.regKeep (by decide)⟩
  have conn : reg s .x9 = a.b.connection := by
    have conn := h.conn
    change s.regs.get? .x9 = some a.b.connection at conn
    simp [reg,conn]
  have r := one_branch e stage.pc (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (roleOpDecode5 u (e.controls _ stage.pc.frame).2.2) .ne 262 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 788) 788 s,observe (address l.actualEntry 792) 792 u] =
      retryRoleLog a.b := by
    rw [← e.located.entry]
    change ([⟨address a.b.entry 788,fetchWidth (address a.b.entry 788) 788,[(.read,reg s .x9+16,8)]⟩,
      ⟨address a.b.entry 792,fetchWidth (address a.b.entry 792) 792,[]⟩] : List Event) = _
    rw [conn];rfl
  have path := r0.path.append r.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (retryRoleScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) 0 =
      decide (¬ ((context (view (bytes a a.initial) a.b.connection)).server = false)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,roleZero]
  rw [cond] at r run
  by_cases ok : (context (view (bytes a a.initial) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a a.initial) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at r run ⊢
    exact ⟨_,run,stage.skip r.2,⟨next.key.skip,next.len.skip,next.finish.skip⟩⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at r run ⊢
    exact ⟨_,run,stage.jump r.2,⟨next.key.jump,next.len.jump,next.finish.jump⟩⟩

end Quic.TPRead.RISCV64
