import Proofs.QuicTPReadRISCV64GateSites
import Proofs.QuicTPReadGate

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
set_option maxHeartbeats 600000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

theorem MarkedAt.note (h : MarkedAt l a s i cur wire q key)
    (known : key ≤ 16) (fresh : key ∉ q.seen) (other : key ≠ 2) :
    LoopAt l a s i cur wire {q with seen := key :: q.seen} :=
  ⟨h.pc,h.sp,h.conn,h.cursor,h.stop,h.seen,
    h.mem.note known fresh other⟩

def migrationLog (b : Buffers) : List Event :=
  [⟨address b.entry 708,fetchWidth (address b.entry 708) 708,[]⟩]

theorem migrationScope (e : Loaded l a) : Scoped .linuxRV a.b (migrationLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 708)
    (by change 708 + _ ≤ 1088;have := (fw 708).2;omega) (fw 708).1 noAccess) ?_
  exact .empty

def migrationPassLog (b : Buffers) : List Event :=
  [⟨address b.entry 712,fetchWidth (address b.entry 712) 712,[]⟩]

theorem migrationPassScope (e : Loaded l a) : Scoped .linuxRV a.b (migrationPassLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 712)
    (by change 712 + _ ≤ 1088;have := (fw 712).2;omega) (fw 712).1 noAccess) ?_
  exact .empty

theorem migrationCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 708 cur wire q)
    (len : HasWord s 23 (BitVec.ofNat 64 n.val))
    (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((migrationLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if n.val = 0 then 712 else 1054) cur wire q ∧
      HasWord t 24 last := by
  have r := one_branch e h.pc (lhs := 23) (rhs := 0) (target := 1054)
    (by decide +kernel) (gateOpDecode0 s (e.controls _ h.pc.frame).2.2) .ne 346 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) len rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 708) 708 s] =
      migrationLog a.b := by
    rw [← e.located.entry]
    rfl
  have path := r.1.path
  rw [log] at path
  have run := Route.block (c := c) path (migrationScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 n.val) 0 =
      decide (¬ (n.val = 0)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,lengthZero]
  rw [cond] at r run
  by_cases ok : n.val = 0
  · have good : ¬ ¬ (n.val = 0) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at r run ⊢
    exact ⟨_,run,h.skip r.2,finish.skip⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at r run ⊢
    exact ⟨_,run,h.jump r.2,finish.jump⟩

theorem migrationPass (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 712 cur wire q) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((migrationPassLog a.b).map Observation.step) s t ∧
      LoopAt l a t 872 cur wire q ∧ HasWord t 24 last := by
  obtain ⟨r,pc⟩ := one_jal e h.pc (dest := 872) (by decide +kernel)
    (gateOpDecode1 s (e.controls _ h.pc.frame).2.1) 160 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 712) 712 s] = migrationPassLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at r
  exact ⟨_,.block r.path (migrationPassScope e),h.jump pc,finish.jump⟩

def preferredLog (b : Buffers) : List Event :=
  [⟨address b.entry 714,fetchWidth (address b.entry 714) 714,[(.read,b.connection+16,8)]⟩,
   ⟨address b.entry 718,fetchWidth (address b.entry 718) 718,[]⟩]

theorem preferredScope (e : Loaded l a) : Scoped .linuxRV a.b (preferredLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 714)
    (by change 714 + _ ≤ 1088;have := (fw 714).2;omega) (fw 714).1 (singleAccess
      (x := (.read,a.b.connection+16,8))
      (show reads .linuxRV a.b (a.b.connection+16) 8 from
        .inl (g.connectionRead (d := 16) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 718)
    (by change 718 + _ ≤ 1088;have := (fw 718).2;omega) (fw 718).1 noAccess) ?_
  exact .empty

def preferredPassLog (b : Buffers) : List Event :=
  [⟨address b.entry 722,fetchWidth (address b.entry 722) 722,[]⟩]

theorem preferredPassScope (e : Loaded l a) : Scoped .linuxRV a.b (preferredPassLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 722)
    (by change 722 + _ ≤ 1088;have := (fw 722).2;omega) (fw 722).1 noAccess) ?_
  exact .empty

theorem preferredCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 714 cur wire q)
    (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((preferredLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if (context (view (bytes a a.initial) a.b.connection)).server = false then 722 else 1054) cur wire q ∧
      HasWord t 24 last := by
  have g := e.geometry
  obtain ⟨r0,p1⟩ := one_load8 e h.pc (src := 9) (dst := 5) (by decide +kernel)
    (gateOpDecode2 s (e.controls _ h.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.conn 16 rfl
    (a.b.connection+16) rfl
    ⟨by decide,g.connectionAligned (d := 16) (by decide) (by decide),
      .inl (g.connectionRead (d := 16) (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [mappedWord (show (a.b.connection+16).toNat+8 ≤ 2^64 from g.connectionFit (d := 16) (by decide)) rfl,h.mem.roleWord g e.valid] at r0 p1
  let u := regStep l.actualEntry 714 s 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat)
  have val : HasWord u 5 (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) := word_set (validReg _ (by decide)) _
  have stage : LoopAt l a u 718 cur wire q :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),h.cursor.regKeep (by decide),
      h.stop.regKeep (by decide),h.seen.regKeep (by decide),h.mem⟩
  have next : HasWord u 24 last := finish.regKeep (by decide)
  have conn : reg s .x9 = a.b.connection := by
    have conn := h.conn
    change s.regs.get? .x9 = some a.b.connection at conn
    simp [reg,conn]
  have r := one_branch e stage.pc (lhs := 5) (rhs := 0) (target := 1054)
    (by decide +kernel) (gateOpDecode3 u (e.controls _ stage.pc.frame).2.2) .ne 336 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 714) 714 s,observe (address l.actualEntry 718) 718 u] =
      preferredLog a.b := by
    rw [← e.located.entry]
    change ([⟨address a.b.entry 714,fetchWidth (address a.b.entry 714) 714,[(.read,reg s .x9+16,8)]⟩,
      ⟨address a.b.entry 718,fetchWidth (address a.b.entry 718) 718,[]⟩] : List Event) = _
    rw [conn];rfl
  have path := r0.path.append r.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (preferredScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 (context (view (bytes a a.initial) a.b.connection)).server.toNat) 0 =
      decide (¬ ((context (view (bytes a a.initial) a.b.connection)).server = false)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,roleZero]
  rw [cond] at r run
  by_cases ok : (context (view (bytes a a.initial) a.b.connection)).server = false
  · have good : ¬ ¬ ((context (view (bytes a a.initial) a.b.connection)).server = false) := fun bad => bad ok
    simp only [decide_eq_true_eq,if_neg good,if_pos ok] at r run ⊢
    exact ⟨_,run,stage.skip r.2,next.skip⟩
  · simp only [decide_eq_true_eq,if_pos ok,if_neg ok] at r run ⊢
    exact ⟨_,run,stage.jump r.2,next.jump⟩

theorem preferredPass (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 722 cur wire q) (finish : HasWord s 24 last) :
    ∃ t, Route engine .linuxRV a.b c ((preferredPassLog a.b).map Observation.step) s t ∧
      LoopAt l a t 872 cur wire q ∧ HasWord t 24 last := by
  obtain ⟨r,pc⟩ := one_jal e h.pc (dest := 872) (by decide +kernel)
    (gateOpDecode4 s (e.controls _ h.pc.frame).2.1) 150 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 722) 722 s] = preferredPassLog a.b := by
    rw [← e.located.entry];rfl
  rw [log] at r
  exact ⟨_,.block r.path (preferredPassScope e),h.jump pc,finish.jump⟩

end Quic.TPRead.RISCV64
