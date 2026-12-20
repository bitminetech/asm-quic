import Proofs.QuicOnClientHelloARM64PrefixByte

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read)

open Arm64

variable {cur mask : Address} {xs : Wire}

def oneMethodLog (b : Buffers) : List Event :=
  [⟨b.entry+488,4,[]⟩,
   ⟨b.entry+492,4,[]⟩]

theorem oneMethodScope (e : Loaded l a) : Scoped os.profile a.b (oneMethodLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 488)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkOneMethod (e : Loaded l a) (c : Children Arm64.State) {n : Nat}
    (h : PrefixAt a s cur mask xs 488) (value : reg s 1 = BitVec.ofNat 64 n)
    (bound : n < 256) :
    ∃ t, Route engine os.profile a.b c ((oneMethodLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if n = 1 then 496 else 1980) := by
  have eq : BitVec.ofNat 64 n = 1#64 ↔ n = 1 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have r0 := at_inst488 (s := s) e h.exit.frame h.exit.live p0
  let u := inst488 s
  have p1 : u.pc = a.b.entry + 492 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst492 (s := u) e h.exit.frame h.exit.live p1
  have path : Path engine os.profile a.b (oneMethodLog a.b) s (inst492 u) := by
    exact r0.append r1
  have flag : ConditionHolds .NE u.pstate = decide (n ≠ 1) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 1) (~~~1#64) true).2 = _
    rw [cmpNE,value]
    simp only [Ne,eq]
  have run := Route.block (c := c) path (oneMethodScope e)
  rw [inst492,flag] at run
  by_cases same : n = 1
  · simp only [decide_eq_true_eq,if_pos same,if_neg (show ¬ n ≠ 1 from fun bad => bad same)] at run ⊢
    have target : u.pc + 4 = a.b.entry + 496 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩
  · simp only [decide_eq_true_eq,if_neg same,if_pos same] at run ⊢
    have target : u.pc + 1488 = a.b.entry + 1980 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,rfl,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩

def nullMethodLog (b : Buffers) : List Event :=
  [⟨b.entry+560,4,[]⟩]

theorem nullMethodScope (e : Loaded l a) : Scoped os.profile a.b (nullMethodLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 560)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkNullMethod (e : Loaded l a) (c : Children Arm64.State) {n : Nat}
    (h : PrefixAt a s cur mask xs 560) (value : reg s 1 = BitVec.ofNat 64 n)
    (bound : n < 256) :
    ∃ t, Route engine os.profile a.b c ((nullMethodLog a.b).map Observation.step) s t ∧
      PrefixAt a t cur mask xs (if n = 0 then 564 else 1980) := by
  have eq : BitVec.ofNat 64 n = (0 : Address) ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have path : Path engine os.profile a.b (nullMethodLog a.b) s (inst560 s) :=
    at_inst560 e h.exit.frame h.exit.live p0
  have run := Route.block (c := c) path (nullMethodScope e)
  rw [inst560,value] at run
  by_cases same : n = 0
  · rw [if_pos (eq.mpr same)] at run
    rw [if_pos same]
    have target : s.pc + 4 = a.b.entry + 564 := by
      rw [p0,BitVec.add_assoc];rfl
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,target,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩
  · rw [if_neg (mt eq.mp same)] at run
    rw [if_neg same]
    have target : s.pc + 1420 = a.b.entry + 1980 := by
      rw [p0,BitVec.add_assoc];rfl
    exact ⟨_,run,⟨h.exit.frame,h.exit.live,target,h.exit.sp,h.exit.ambient,h.exit.bank⟩,
      h.outside,h.tail,h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.next⟩

end Quic.OnClientHello.ARM64
